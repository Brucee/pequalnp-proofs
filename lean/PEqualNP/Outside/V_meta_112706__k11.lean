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

namespace PEqualNP.Outside.V_meta_112706__k11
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
def goal_63 : Nat := 0xfffffcc0eac00000fffffcc0eac00000fffffcc0eac00000fffffcc0eac00000
def roots_63 : List Nat := [xs256.getD 0 0, xs256.getD 1 0, xs256.getD 2 0, xs256.getD 3 0, xs256.getD 4 0, xs256.getD 5 0]

namespace S_full
def pairsG : List (Nat × Nat) := [(6, 22), (6, 38), (7, 23), (7, 39), (9, 25), (10, 42), (11, 27), (11, 43), (12, 44), (13, 29), (13, 45), (14, 30), (14, 46), (15, 31), (15, 47), (16, 48), (17, 25), (17, 49), (18, 22), (18, 50), (19, 23), (19, 27), (19, 51), (20, 22), (20, 52), (21, 23), (21, 29), (21, 53), (24, 25), (24, 56), (26, 27), (26, 30), (26, 58), (28, 29), (28, 30), (28, 60), (32, 48), (33, 49), (34, 38), (34, 42), (34, 50), (35, 39), (35, 43), (35, 51), (36, 38), (36, 44), (36, 52), (37, 39), (37, 45), (37, 53), (40, 42), (40, 44), (40, 56), (41, 43), (41, 45), (41, 57)]
def r1sG : List Nat := [6, 6, 7, 7, 9, 10, 11, 11, 12, 13, 13, 14, 14, 15, 15, 16, 17, 17, 18, 18, 19, 19, 19, 20, 20, 21, 21, 21, 24, 24, 26, 26, 26, 28, 28, 28, 32, 33, 34, 34, 34, 35, 35, 35, 36, 36, 36, 37, 37, 37, 40, 40, 40, 41, 41, 41]
def r2sG : List Nat := [22, 38, 23, 39, 25, 42, 27, 43, 44, 29, 45, 30, 46, 31, 47, 48, 25, 49, 22, 50, 23, 27, 51, 22, 52, 23, 29, 53, 25, 56, 27, 30, 58, 29, 30, 60, 48, 49, 38, 42, 50, 39, 43, 51, 38, 44, 52, 39, 45, 53, 42, 44, 56, 43, 45, 57]
def mpG : Nat := 0xffffffffffffff
def pool6G : List Nat := [40832944843302, 23248912521520, 16574869153302, 38594896539690, 16669239291946, 23266461756441, 30936902542896, 16605034322198, 16651942178860, 28763867196458, 16652060726822, 28652166191385, 16669207434796, 21049888024112, 30898685357078, 23210474680345, 23248911280688, 45256694049817, 28707999061526, 16574868762649, 16583491134998, 45239210744108, 28737981651242, 23266090953264, 30936903981360, 20955769090073]
def xsM : List Nat := roots_63.map (· &&& dom_63)
def goalM : Nat := goal_63 &&& dom_63
def NN : Nat → Nat
  | 4 => 4
  | 5 => 182
  | 6 => 1224
  | 7 => 908
  | 8 => 46
  | 9 => 1
  | _ => 0
def HT : Nat → Nat → Nat
  | 4, 0 => 0xb0ceb8e7a424fa084d0f56d9457bdfc6
  | 5, 0 => 0x5b19d3875a1f583457bccbeb57677a155698ee17560fa1e155bb799a55660296515079bc500198cf4f29cdb14cc87e694c3164a14c12d4b44bf479434bafa9704b5422084b34025d493b23e448ea7d8247b596e946de4ede469874c44600da6145d4897f4510eff440ec0ccb403d23f73e400e993d2583083c25c8fc3bce5838391ca51b3836241433201e1f2b6d92e42a8dacfd27d74021279293ac2779f1c426c140c0210111c11fcacef91f44884e1f139f521ea18cbb1d48d8931b90e7ca1b45e76e151482c81354ee95130029f4121574fb10d3b1df0fa6ab850ede14760cdabeaa0ba0e0a90947beb20524cb0403d88313030086590208b0e30188d3aa
  | 5, 1 => 0xb20f1cffb0b68054af500badae6817fcaca587cfab732be0ab2be4b1aab4a7e2a905a175a8b8948ba870de54a84ab352a6fef494a6514ce3a30f4dd3a21b6bbea15a59d59febbc709cd5c5479cc05be09c81411d988ef14a984afc1097ca81c494633c1a9260cc859259cf29901d43028e24d5058d8345358d278fcb8c73544088ce806886550b10859326f183ac1cfc81c3dadf7f6ddf227d8186c27bcffc4d7bc2b74379feac807659f05b75d887b8732132e47243be67700d18096cfe17f06c08180a6bb11aa467f1084064be07b664941f0b6320c17462531cc86212601d61230a2860732f0f5fd9e9c25f879ff65eb419c95e56b7345b7487275b2dede7
  | 5, 2 => 0xffeefa96febda2a1fcbe428af866ac3cf63127f8f4ed32f3f2f2f485f2f2dc26f16f2577ef030368ee91cb7aeb929d78eb6e3a17eb69a35be85e91e7e727e803e70c5cb3e58dae19e1528627ded13119dce52631dca03530db039208daa3d906da8dedc3da0f83d0d8af15d2d769ce4bd5600428d5504aded312b005d265c28bd20c924cd20986add00c28ffcfc369c7cee5f54acd96b729cbd4d80fcb8e1819caf05cc9caba406cc9e079a0c69a21bec5aed154c50eb80fc3158424c2b41934c24ee774c11f6beabf2b5611bf06c7edbede9b48ba16887b
  | 6, 0 => 0xdff27980de3c6b80dd920b80dbe9d660db7a00a0d8980780ce0e7820cb26ec30c9536490c4e1af20c3031440c2ff2a20bed97cd0be385490bb5193e0ad0faae0aaa7d3a0aa8196609dde17509db0d9209b87a77094735c20935e1c208e4bec508d010fd08aec0ce088fc13e087edc3e0861316d076544d30749591306fc084b06e7df0d06c5841506b19df906aa428206a0f18c05a0c981053de0eb04afbf78049c5600045dd3cc0431f85c03c7ca5803542181032c26c1032bb4cc02cf3d8b0282d72b027f0881026f8a05025e5084023a834601d1a7a201cfc98501b0da2c01920da20179c445015e878b00f0f7d200d2cec200c2f1ec009c4fc800276699
  | 6, 1 => 0x1b2e92191ac1a00b1ab0362319c2bfe61995accb19801457197916fb195d11de195ba19d18f7901a18a8ccb418a5700018339628181032c41801d73117a4fc3a17616bc01744290416f2b7131692fa0815c7d8c515ad4233156585c315231f5a14b67c2e146edd9c1440bb0014390a691426d7f9141710ed133c75d6130ad00412f4feb712cfa252127fcc1a125b452f12529928123d766411e323be11de3e80116d30441165b80e11647fb0114cacdb112cf0ca10b44504108d6dfb107d912510583fa8103aa9c110306e6210130d2d0fdb22650fab1f5c0f4cb4460f3e842d0f3882430f1d4f220eb3078d0eabf9e60e84ae110e62efad0e38b01a0e35ce70
  | 6, 2 => 0x28c9695b28c57cdb289366332875243727bc766a2761067a274262f9271c0af9270e321a26a38d712686b2d4264d853d262c23dc25db17e125bfb28025a9f5f825939c47254d64432512cf272468e73023e1773223dbefa123cb270a23844d1823836455237f58b422ed074d22a836c3220ed72c220256a921c625b8215bed4a215529a22135e31820f75b5a20f4f61620ee334f20b95de6209e212c2079e9312012dee11ffca32d1fee0e0c1fe8adaf1fcdac661f87832b1f4400ec1f1d5d6b1f1208151f01a0ae1eac8e6b1e3f4d4a1e2b10ba1e0adffc1dc13c901dbeb5c51d9b67cf1d793c9f1d5b138f1d5416331d3b8dad1c57ee821c4fd5821c404ed9
  | 6, 3 => 0x363250b435bd609135a90238358606a23571c985353ea5f834ecdbd43496431734477e9433bb875633a457e133968eda339273d83376f6ec3334e2be332e5508331d4d4f32631be5321213ce31edca9031c97665315a4b08313e190830fbee6230cf848730cbe07c30c4b53a30acd89e309c702a3073fd1f306914e6305a5ddd3058c0653020e8262fbb95322f3a0f482ec5bb312e672da42e63948d2e5ce8c32e1f77a52df5eb342dd4f1a82d6cede02d15b2c82cd8b91f2c6fcbe02c5227c92c1706cb2bc607db2ba593ef2b2d316e2b09fd0c2ae931522add4adb2a348fdd2a12a1d929e98c4a29b13d062986c81e29427218293ab390291d7b1629167dba
  | 6, 4 => 0x44a77b0d44809a33446fe93d4444bb374423555643a44fc642d3967142cb120c41d1413241d0b38c41b5c5f841670288411f39114114ea4140e4399240e41ea940af25044069bbff40174a3b3fa6ae2d3f8917d63f6dc2573f4d2ac13f2cff073eb96c723e2197f13e1787fc3e13f52c3dd295e03d0964093cfe4f663cf2d1dd3c9b23ae3c998df33c7d3ccb3c55f1333c144d0b3afe19303ae911df3ae7d0a73ae393553adf412f3ac7921739efcfc439d5d0ac399f79f53974e3e63958205139424d5238d81a4f38ca7f2e38b582173882791f386328d43823fe85381b167137e8665537e1877237866f11376616633758db66372947ae36a75b37366f997f
  | 6, 5 => 0x4fa8ae874f6cd6a04efc39e04ed88b344ea866674ea54b154ea3d3374e7080e64e51bb324e4335134e2f67324d793c804d6a632d4d54c2514d5425494d4ed8184d4e38404cfc41ec4ce105324cc978274cb8ee9f4c90df3d4c18075c4c0777b84bd9165b4bd252364b69f9e04b6036db4b213aa84aef72714ae52d904ade303449aa6efd4979c3194974297e49363034490effdd490a157348f4880a48e048ae48dc2ce348cbcb9048b026f1481a67fe481a46ba48055a2147abf32c47a3058e478537a34771761f476d4b82476781d14732a8f046f731e746d93eaa46c276fb469a77254684d0d54618114d45ecefed45d1d1814596361345492157452dd6fb
  | 6, 6 => 0x5a82c9205a2630c35a1edad059d783b55951222e5948ee2a59417320592ec8b7592e0344592bda1e58df13965890fe335878b73e5843f2b0581edb6c57e86c0c57e4acff57dc1a7b57d2d9175799dad3577015745721211356cf1f195698ee1756934c7f566162e9565d012155bb799a55b48776556673e855664940555fc800555ecc75550abdec54fc347854da633554d31b0054b5fefb548d40e6546fa0ed5448f617541fe29d5415a57f540ce6b353d9e845535b9afd5358e49b5346aa805300a5b052f4d13852f41fe152e5fe1d5290449e51d9883e51b3051d519647f4518c985251042cd050ef708950ae1bbf502fe964501ed3a74fbb12c84fb1818e
  | 6, 7 => 0x679aee0e67921ba3671e27a766dbc04c66c8d79066bd17f2668018586632b3ca65ccf43a6581a1616564cbee6552e9ed652362f06521132165116b2264cf1649648dba39645365ba644cb143642b4a5b6403955063c9a0c363a95cdc6361f6766343286f62d7517862ac4624629186a0627534ba626a2d94624a6bf46176eefd615ffae861313ef8612fbfda61104d2d60f1285560e511ce60d5445560cf8415604a91e86023d3335ff46bb55fce5da45fb4ab965f634dc05f23304a5f1a21be5ee1a3815ec9a9675eb2b33f5d9d2f0e5d69a1635d06d9565c8091a95c6f92b05c1c1f025bd6837c5bbfac375b8cab0a5b525dc55abdb0d15aae4c025a9fccc9
  | 6, 8 => 0x758349f874fb71a574cc0a5b749da26374650d0a73afb861737be103729b88eb7280a18a7259690b722597be7206a3bd71f8f1c771c0409971b0b9f0715b5fcd715539327154627170e8ab1970caec667094df4c70051b006fde726c6fbb97076f8047b06f7dafcd6f6bc4636f17747b6f0617e26e9c42ba6e67fb316e3bd3816e0726606db1567c6d63f7cd6cebab766cccf6586c6352d66c0cf96f6c08eb346c02236f6bbc49556b50fa1b6af0fed56ae61b7a6ab5ad066a937e0a6a60d4496a5b304c6a5b179069d97a0969cf5e9669877c04695fe4d26941336c690ea34068fc125968d60ea468c940dd6899b2cf6846f5ca6814245667b03e3e67ade17b
  | 6, 9 => 0x83cd53da83827b8883640519833ea177833ccb0882e5648582435bd381ebdfc581e036f781831c858115ff0681029ce380fb55b9808bda1d80640ec8802683fb7fdc51257f8d50a47f8677f87f432cc57ee97d907e685c9b7e2279a47e2239197e1400287df672ba7dc90b447d6a19e47d36d36a7d1381c27d001e1f7cea5cdb7c8c76107c696c817c21a4f87beb928d7bc2b7437bbcc2a87ba63b5b7b7a46e57b79e3af7ae098ff7a2ddffc7a1b73827a13881a79fd4a7279c6cb7879baccb2798902d4794f719978eaae9c788e6d497801950377d54c2a77c33c617730f7cf771adf5076ed538b7636d3ad75f1962675db4fb375d887b875d10a4a75b70d84
  | 6, 10 => 0x8f3ff0668ee7445a8ebfe1518e57380e8e5227c38e03bf888dd4abe98d5331338c66b7398c22ca0a8c1f30358bcca44d8bb440378b67f2148b2a03508b0d9f6e8af03ffe8ae92c2b8ad473e48a90f3578a77288b8a25b51b89e2b31789bdc50d89b7e9ab899ab1318965880f8921a23c8906f9f188d3531a88a54dd58847cad2882bd408878245b787613c02875f26c0875c9fc486feb18a86ee53f286d4ecc78661bed6864adbad863c4b93861b183485e4683685d58be585c92b7c85bfb1f985a6dfa285972e5d859703a0859326f18587a68e8566ac558521f79c851c617a84d4a58184bd147584a4658f847c4d188478f1b3846abfbb8459391a83d798bb
  | 6, 11 => 0x9c3e1d799bd032639ba7fa229b5d5b049b44c8329b3834b99afc5c499a7eb7879a6f9d909a17e6249a11fa2699e054549970388c9955506a9941429c993d5a91990f3f6698f828169854701598465a7d984507759838bfd697af4afb9769c8fa9758a7fa975330f59744d96996a3b84f969b27b3969ade5896855558962ced2c957a51329569885d95367d1f952f0602952d84f8949861fc94649efa945f04c8945ed84393a3241d938889679387f3139356fb8992f8097f92e3794a92c49f5a92c0287b923b4d4391d02bb991a67efe919d30bc9183b672916aa19a91544f289152ef90913376dd9093fc129067e28e90583bbe901d43028fc3eaba8f42f14c
  | 6, 12 => 0xa9f65c2ca9f38682a9b615bea99e78cfa93f0c6fa8ed3856a8b72938a80b6768a791a954a7876473a76625afa7402b2ea71550b8a6dedfa7a6d91a4fa6927e36a688a08aa6402e78a5eb7ddea5e78c65a5894032a5860be7a52d92a2a42185e1a413ad02a4105ff6a38efe62a34e9104a31aaa48a25d8f3aa258083ca252df2ba22959b6a21b6bbea210f606a1550e8fa1520cffa137312ea0e6f21aa05598a7a04e9b4ba04686a99fd456449fca1b3b9f9736709f90bdbe9f6083199f5d440c9f1ada149eb5cfe19eb2ed179e7a808a9e687bc49e3889469e2917319ddd01de9d1370a59d07c8ca9cd3274e9cc358cd9cbc28c69c79d4429c79a0d59c64f777
  | 6, 13 => 0xb74203acb72f1013b6d774ecb68892d0b6689921b617eccfb6108bb2b5fee40cb5dd9537b5a988f9b5a724e5b58fae63b587f407b5058be7b4ff49ecb4d3b8d7b4a9ac4fb4124c57b34f48c2b3487eb5b2e55436b2cad819b2c9f5a5b2ac420db2107fccb20295ffb1acf4cfb18b9d34b15ae7a8b10f5cc3b1072594b0c28d96b04949e8b043c4f8b01037e0afbff875afbdf924af51d5a9aeed0c4faecef14dae943e4fae7def00ae6817fcae5f5ab6ae4e668bae2ec3cbadf0db2aade3b66aadd15b64adcfa066ada1eb12ad5e3b4dad41bf5eacf202e9acc10a8aacb904a5ab905fe6ab6263abaaf3f215aacf6b57aaca9169aabbbd70aab6fb82aab09c49
  | 6, 14 => 0xc5938cacc592b5b5c56ca22bc54f379bc54edd83c4f8b4ddc4bce472c4573584c444b9b7c42541b4c3c5fb9fc386462ec2f26ad5c2d4eaadc26fd132c23c1fbfc20f981bc1f999d8c183ea12c14a5b8ec10baab8c0cd813ec094a830c07d2ccfc003e921bf49e520bf176b9dbea01cbabe4b7f02be251f1ebe1a6529be0a1de6bde87088bdd1f6bdbd336f56bd1e8435bcfc5e97bcb6816ebcb51456bca2df68bc82cd3abc4c2b63bbdb6806bbca9038bb1e73e5bb1d02e4bae1668cbaca3eaaba98ebccba4c0ef4ba3f65f1b99766f6b98710abb93bdf8eb8dffdc6b8d98466b8139d58b80a1764b7ed4b8fb7d870d8b7bd25bbb78887c6b784a116b77da3ba
  | 6, 15 => 0xd5becfc7d5ae0f84d5620d4dd53ff975d5218509d48eede0d459d9bfd3ca4879d3b30d2cd3988779d38a77c7d3011eefd2594467d2534c70d24421bfd2098f46d20986add1f6bef8d1d895e8d19883dbd189894dd1678902d15bca1bd123383dd069b8bfd04f4769d046bf35cfc5b973cf14380cceff9216cee5f54aceaf1e94ce918f96ce5abbf3cdfd96b0cdb7ea88cd6f5d7ccce1b1b3cc6f8e34cc5fb16fcc22c925cbd0e412cb6d6a53ca8ab1a8ca6bfb37ca30b0e2ca0f04f8c9dcccb0c8f46d55c8ce6585c861adecc7af3e81c78f3582c73f404fc7212507c6b1f2e9c6afe9e5c6ab6aa2c6a3b830c63b577dc631aee6c606effbc5e36a4fc5d3ec0d
  | 6, 16 => 0xe2ee1332e2ddd790e2732dc8e2527401e21c3aa4e210d099e1c42e7fe1933521e11ef245e1091038e1077c27e0c609b9e07e4a0ce03b15bde0063bfce0015e6edfb2d70adf0a453fdf076dcfdeba314fde9284cbde00f521ddb835e9dd9afd6fdd2e1100dca9a128dc95f0f3dc8c2deedc68c8a8dc3bf838dc078996dbd0fff0db8b834bdb6c606cdb58270ddb039208da80909dda5e0d86d9fc28ebd9e8e44cd9c9a431d8f6c28dd8af0c8ed8934495d88dc970d859518dd801cf71d7ecf578d7ca4310d7a547b1d7884408d775e161d750a20ed732f190d70da7f2d6e942bbd6c76f17d6ae20bad643a811d63f1363d634439fd62dfe99d6024427d5c70b38
  | 6, 17 => 0xf1365899f118a607f0f8aca0f0d3738cefeea7d8efde14fdef924ed6ef50bf6bef493bb6ef451470ef370ff6ef102f1cef102adceec703b6ee7f03c5ee679ff3ee1892baee086729edf6860bedf3e471edd0674eed559ca8ecf0a546ece3ed54ecd78c36ecaa8ee2ec696376ebf69771ebbdf64feba47f2aeb735b7feb6d7619eae300c0ea9b73f1ea53619aea18acbfe9f56816e9f4eed3e908ee1ce8f85e2ae788c630e731a210e6def4f1e6a3e1f4e68e737de689cb6ce643407be59f2db7e598f35be597b23ee572c578e55cd9d3e546899ce5444812e5233537e500ea70e4953cd9e47faa4ae431cb3ce3e13b34e3451700e3433d8ae3120e08e303f5b9
  | 6, 18 => 0xfebda2a1fe7c009ffe4c734cfe1b79eefe08e54afdff2131fdd331f3fdd2ea63fcf7cf8afcb17198fc9d3e49fc7258b5fc194883fbeef878fb872f22fb7326b3fb633f7efb57f77cfb42761cfad88e56fac1ce00fab7042cfaaa67a9fa741f6ffa407ab6f8f42195f8ce71c0f8c43d05f8c23d90f8aaeed9f8368496f821d21ff813c818f7a7a401f73066ddf72fdda0f720ee6af719df12f70d7b72f6cbef38f69be126f6846db8f6561caff60e5294f5bf0662f5b850b8f58341b2f55a79e4f52ffd90f50128d5f4e73e58f48d1ed8f486daccf40755ddf3521ca4f3336a6ff2ef1263f2d68532f2ba8bbaf26d34e9f21e0718f1d18543f19d343af16f0b5c
  | 6, 19 => 0xffe65423ffcd5bcdffbed04cffacf1c7ffa4f0bfff6cf4caff63f199ff62afe9
  | 7, 0 => 0x110e5d161109cf3b10ba07d310a735d6108d6dfb107e9cd91073d4a3106456270f1d4f220ee46b7e0ec8db060eaedc2b0e6bec110e239eb20df434990cfc97570cb26ec30cb0c0710c9536490c6db15d0c5108db0c1f0e000bbdcae60b8506bb0ab417a50a4423ee0a37662809559fcd092efea20916179c090f95ba089f33cb086460ee07fa652907ca88f7072cc77206fc084b06edc883068b8800065beee505fd5b980580a2f7053de0eb0516515404d5ab2904b5c5ac04971f27048961b6041f65f1040f9ee503b6595c032f5274027df79d024753ff0232bda80143c5010142391700fce9f100f0f7d200d2cec200bf5a2e00a9b6ee0028900600276699
  | 7, 1 => 0x241544ca23e17732233e2fb2228477082264100421bd913e216e0155216351582151742e20c46e7420bdcc172061d50f20426ff6203d2ca4203c839220349f49201eedab2012dee11fe5ed231fd30aa21fce3c3a1fcdac661face0891e3f4d4a1e268b4a1dc4750a1d96888e1d919b581d793c9f1ca116c71c4fd5821c4d369a1babc2941b75ba961b27ec1c1abf489a1ab8ea191a8c5d501a3cac251995accb18fbccf418723762182129ae16be2ba416a993be16a299131660a9ab14ba5037148099ea145da40e1426c87513bcccb013b45aae137a88fd1318f67212718a3412518a1a123d766411f189ee11cf33d111ce637311bc967a1162bb26114cacdb
  | 7, 2 => 0x320176c331fb38f831c9766531b123d5317830773155c7bc30da0ebd30cbe07c30ad98653073fd1f3058c065302f7f702ff722cb2f7ab1342e672da42e5ce8c32dd41b8d2da2f9af2d15b2c82cec9af42c7a8afd2be958a62b832bec2b60b1d12b5a38e42b3059cf2ae931522addca162ada44522ac462452aac4f872a9081922a70021029a703d029999734299687c8293ab3902939234628f9ea3a28d748e828b66c2d28a752cd2844556e280f9e2127f476ae27bd9fd727bc766a27a2dd1227935e962783a867271c0af926e9630d26c4925a269d98d625f1c52f2527789824fc49b024de895924b442f72484a3232458c7552452cdc42427675d241d4e53
  | 7, 3 => 0x43839dd5437ad2c44318d0d442d74538425f623e41f7bc0441d1bbf641b38e97416bc30e4131bcee4114ea4140cf7f4240a16cae405b27603fe5749c3faa0f863f904bf93f594dd23f3fdaf63f08f0b43e3740d13e325e973e1787fc3e0563833df6bcbe3dc3e2e03d96b8da3d4cb3413d37f9163c87552c3bca0a203bb48dc83b4b41b53b2f7a493b2b78583ae7d0a73aca590b39084ce838ed936338d81a4f38a530ae3882791f3800e7bd37f376e33728610b3726a6e3370213113686c9cc35ee7aef35a0434c35847f2a354283933499b06f33cfe40333c0338b33ab47e933968eda3380075e337bd49d332af0ac32dbd398328c7aad3237c454323545cd
  | 7, 4 => 0x55e5e1475597d1b05547b9d854ebfe0954d31b0053d9c15753c9293d532813f151f3fa1b51940cc75153fc53513ad29950ce331750c8629350b4682e509dca56507949fc505828d05040efe9500fc61b5004196a4fed32064f161cee4e0075444d94237d4cf333df4ce293504cb8ee9f4c7f67984c2c42b44c06b8254b238a544afeec724a3abaf44a13515249f6935349f314bd49d7509b49aa6efd49a63be64926913c490ff18948f3301948a738e648509f2348476cbe47cd49bb47b89e9c47a3058e479702754769b00847262b3a46e268c946aad186468a39f045ecefed45dd3277455ae285453eb0fa45315ed044f5657844a77b0d443626984421c376
  | 7, 5 => 0x672bcafc66dbc04c668268046645b3a565fdd91265ea6b2765d4c13e65cf800f65b1cc9d65440bea64de2bae648dba396424cfef6403955063e804d862ec02f962c48a1a6222d9da61e3275261ae9954613ba46160f571d2608d6d446059882c6058469f603a407f600317915fa7d13f5f8f9c1d5f634dc05ee98ae25ea5d7675e98b8775e3d3ec55e0f9ee25e099f4d5df407db5d1606c25cf912485c9d32895c909a9e5c89eaf45c64ad2c5c5f41475c5e339a5c49674a5bfab1675acdc93c5ac0007d5aa9db335a9fccc95a2630c359f055ac598009fc592ec8b758f343c758c48c98589acb7d584e7c465795b1c456e5014556b6aa0b56a42bcf566162e9
  | 7, 6 => 0x7ba446cd7b3afd9f7b301d977aee79cd7ae1cc027a3f5b7a7a3e34e07a1b738279a3ccf5793b92217925775678ed8fab78e5caf77838102878247a4177c869c377a4d5ec7733446677161f9976d6d9ae7634d98b7608388a75a50a60758f9198754f335c753e177d751d4ba074cc0a5b73cc3af873c9d6b47333f1ae7306f3a57220167d720dae277202970771c04099717442d67147ddb070caec66709395f4704d82d870300dc96fde726c6f5bd5f76f2c12466f1dcb1d6efccbdb6e86f1a16e67fb316d2c97716c1b06786bfca8066bd916aa6b528ff76b51130e6b3d70826a7a24be6a10869769d97a09698ccbd569312ed56899b2cf685cfb2868085fc3
  | 7, 7 => 0x8cd412cf8ca504ad8c2ce74c8c2983ba8b5ee6068b5e8acf8af4ea4189b7e9ab899b077d898ed1d7896d46be89404f1a88a54dd5884a1a7e87a82f6b871cce6686e89b8e868fea9e8663ed938654e00085a4aeb3859326f1856bdd2585678de28533794e851cbea0850f19b084b43a9184a986b684941f588438049883cd53da83b40fc983673d7382c568298285997581e3a36a81e036f781c9af7b812502fb8115ff0680a0c4e6804e352d800c08e37fc9e4ab7ed86a567ec4ae837e584d187e26d7447df672ba7df19bd27dcd5ae67d7db69f7d76abdf7d483bb77ce1ccf97cd795267c70acdb7c4e6ee57c45ad7e7c30160c7c12c6ab7bbdec157bbcc2a8
  | 7, 8 => 0x9e7a808a9e0905099e0448249dcdfd5f9dc9e95c9d60278a9cd679fa9cc9eb919cb62c479c172ec79be0d8e19afd85b69afc5c499acb4d9c9ab8b7ce9a8478e99a14481b99eeea2499e0545499a208f7997ef51b9955506a9949cbf999330d2b992c389698eb3ddb98c33da398c0fff498995e8e9847b04f983672d6978f8c23977d3d9c9716e5d696dc2e2596d76d9f96a2744c961f70ec95fd8101957a513295267c5e94f982ed94f7acee94f0857b94c9b8e9945f04c893dd017f93d864889387f3139306df01922d4f2d9224dfdb91a67efe918653129167163a907c9566904ea41b9014d366900c538b8f8d1c798e2d73338dc45a808d69d10f8d5e72bd
  | 7, 9 => 0xb32ec8b4b2c3e744b20d9da0b1ce9eb1b17e4e9cb151fdb6b0e3d783b0d55eebb01eb719b01037e0afa94676af969bdaaed4c7cdaec04cbbae9f33ceae7dab5fade3b66aadbee75dacfc9db3acfa5fb3abf8c158abd1ce00abadfb45ab083cc7aaca9169aab824efaab6fb82aaa2ac27aa5c6920a98c50e3a9578f43a9399454a9219e7ba9050f13a835d4b7a7e72ad3a77d2f0ea6efb4ada5e78c65a5bbe715a547fd17a52eefeda4ce7f55a49b422ba4656b12a45ad57fa33b3f73a2c412e4a28dee75a264a4c8a2421a9da228bd1ea223f2b0a1e0e7dda1537116a13c7f5ea138e8c2a0ca0feca05598a7a04e9b4b9fa82ea49f58456f9f47bbb29ee13536
  | 7, 10 => 0xc54f379bc54ce7a6c54bd80dc5475b0fc4edefccc4cc410ec4421c25c40e18f6c3f5a761c3c4d2fec39557abc32c5e84c3210f03c300d66fc2605d6dc25502c8c216fef1c200fca8c1e72d5ec18aba8dc11f18b5c0913df2c0804dacc0689cc3c021465fc003e921bf8b44f0be855e35be713df6bdc03678bdb3e450bd8d1813bd27e8bbbd1e4c92bd158983bca54e74bc97c672bc770586bc434c84bc2d8309bc1b571dbbe6bb7ebbd0007fbb8024b6bb1d02e4baf3eb10ba963ebeba4012e6b9fe2550b9cdc7a0b9586fefb8bf053ab7f033fdb7760c77b74b3e38b74203acb6c4d658b676c421b665dce9b5183c56b511a1d5b43a8cbdb4368c92b3f83c3e
  | 7, 11 => 0xd9a4faf1d9a2ad71d93dbef1d8e0665fd8d80e0bd8d24cefd8b486f5d8af0c8ed70322bed62ae13dd6046ff9d5ca0780d5c7ae39d5bfeeb8d5bea044d541c232d5067746d4a036c4d3c8b82fd37a265ed3460116d29d4c98d1fce127d1f6bef8d1f178f1d1c02167d14559c6d04f4769cfcea77fcfab6502cf14380ccec24d60ce5e7691ce5abbf3ce22c4f4ce1679b9cdffe65ccd974070cd10d5fecc576b08cc42b533cc35c40ccba5222acb54035dcb157577cafd6bbdcaf3b50fcaae8294ca472c2aca3c7572ca33a57dca063748c927175ac9202378c85a12cdc8261d77c74e1866c74069bcc73f404fc730abb0c71353fdc5dfd410c5c1d921c5622e4d
  | 7, 12 => 0xe98d26d8e97bcb6ae920290ee909a3aee8f85e2ae8e3d4aae8937318e86fb3aee6a496e0e6a3e1f4e64adac5e5e68811e5c8a6d5e5bf0f32e56514f8e4bbaa12e4716d0fe3b8f07de3638e9fe3451700e334c597e30e0f1fe27d7739e26bf825e1c42e7fe1933521e16a1d4de15485dbe1470e65e1077c27e0cf511de08f6067e0655558e04f2be7e0015e6edeee27ecdeba314fde776508de5fb41fde5f78ecde00f521ddfaecbadde2ecacddba8595ddb835e9ddb3e078dd53a166dcccb1b4dcc7593ddcad4c27dcaa4c93dc657821dc3bf838dc2d1153dc07c560dbfb497ddbacb6aadbab524fdb8b834bdb399693dab80af6da86b7b4da1fed82d9c9a431
  | 7, 13 => 0xfbb216adfb75c936fb579f69fa9f5b04fa63ce06fa42ca62fa0265aef9bc3353f978b0ddf91bc0fbf8e49492f8d00aecf8c7eac5f85def00f7d55f41f799c4cdf78bea83f76d0a1af6a2d07af672b767f62e76c6f5013eedf50128d5f4e98e04f4b826c9f48b452bf2efe03bf2bf0bd8f2b3260af2aa8548f2a2b254f283dbbcf226975ef2184e9af1ca359af1365899f101ad9ef0e60ae7f0cdc61bf050fcfcf002dfd9efee9e34efea776eef860791ef0811efeecf8610ee4d150fee2bd2d8ee0a67adedb739eced80b709ed750da2ed66da21ed559ca8ec8750edebfb57f7ebf69771ebcf3f33eaf7c09eeae4bbcbeaddbe6fea3a2400ea18acbfe9bd5441
  | 7, 14 => 0xfffb26d5ffbd0a64ff9b4bc7ff7b92f2ff63f199fea9ff6bfe6ceccffd53b015fcf7cf8afcee17a1fc3620f5fbdf5e92
  | 8, 0 => 0xfa9f5b04f226975eec8750ede8f85e2ae5bf0f32e334c597ddba8595d3c8b82fc730abb0c4cc410eb01037e0adbee75dabd1ce00aab824efaab6fb82a93994549f47bbb294c9b8e99387f3138b5ee6068af4ea4183cd53da804e352d75a50a60648dba3960f571d25fa7d13f5c9d32895597d1b054ebfe09455ae285437ad2c4416bc30e3e1787fc33cfe403317830772ff722cb2b3059cf28b66c2d20c46e741c4fd582108d6dfb106456270cb26ec3089f33cb00f0f7d2
  | 9, 0 => 0x9387f313
  | _, _ => 0
def dictB : Nat → Nat → Nat
  | 0, 0 => 0x5555ffff0000000055555555000000005555000000000000550055000000000033333333000000000f0f0f0f0000000000ff00ff000000000000ffff
  | 0, 1 => 0xff00ff0000000000f0f0f0f000000000cccccccc00000000aaaaaaaa00000000aaaa000000000000aa00aa000000000055ffffff0000000055ff55ff
  | 0, 2 => 0x333333333333000033330000333300000f0f0f0f0f0f00000f0f00000f0f000000ff00ff00ff000000ff000000ff00000000ffffffff00000000ffff0000
  | 0, 3 => 0xf0f00000f0f00000cccccccccccc0000cccc0000cccc0000aaaaaaaaaaaa0000aaaa0000aaaa000055555555555500005555000055550000555500000000
  | 0, 4 => 0xffffffffffff0000ffffffff00000000ffff5555ffff0000ffff0000ffff0000ffff000000000000ff00ff00ff000000ff000000ff000000f0f0f0f0f0f0
  | 0, 5 => 0xaa00aaaaaaaaaa00aa00aa00aa00aa005555550055555500550055555555550055005500550055003f003f003f003f0033003300330033000f000f000f000f
  | 0, 6 => 0xff00ff00ffffff00ff00ff00ff00ff00ff00ff00ff000000ff00ff00aa00aa00ff00ff0000000000ff000000ff000000f000f000f000f000cc00cc00cc00cc
  | 0, 7 => 0x505050505050505030303030303030300ffffff00ffffff00ffff0000ffff0000ff00ffffffffff00ff00ffff00ff0000ff00ff55ffffff00ff00ff55ff55ff
  | 0, 8 => 0xf0f00000f0f00000f0c0f0c0f0c0f0c0f000f000f000f000c0c0c0c0c0c0c0c0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a05055555050555550505050555555555
  | 0, 9 => 0xf0f0f0fffffffff0f0f0f0ff0f0f0f00f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f00000f0f0f0f0c0c0c0c0f0f0f0f00000000
  | 0, 10 => 0x1111111155555555111111111111111111111111000000000fff0fff0fff0fff0ff00ff00ff00ff00f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0ff0f00f0ff0f0
  | 0, 11 => 0x3330333033303330330033003300330030303030303030302a2a2a2a2a2a2a2a22222222aaaaaaaa222222222222222215151515151515151111555511115555
  | 0, 12 => 0x33333333cccccccc333333333f3f3f3f333333333333ffff33333333333333333333333333330000333333333030303033333333000000003333000033330000
  | 0, 13 => 0x3f003f003f003f003c3c3c3c3c3c3c3c33ff33ff33ff33ff33cc33cc33cc33cc333f333f333f333f3333ffff3333ffff3333cccc3333cccc33333333ffffffff
  | 0, 14 => 0x55445544554455445500ff005500ff00550055005500550055000000550000005454545454545454505050505050505044444444444444443f3f3f3f3f3f3f3f
  | 0, 15 => 0x55555555505050505555555544444444555555550000000055555500555555005555505055555050555544445555444455550000555500005550555055505550
  | 1, 0 => 0x55555555aaaaaaaa5555555577777777555555555f5f5f5f5555555555ff55ff555555555555ffff555555555555555555555555555500005555555555005500
  | 1, 1 => 0x5577557755775577555f555f555f555f5555ffff5555ffff5555aaaa5555aaaa555577775555777755555f5f55555f5f555555ff555555ff55555555ffffffff
  | 1, 2 => 0x5f5f5f5f5f5f5f5f5a5a5a5a5a5a5a5a55ffffff55ffffff55ff55ff55ff55ff55ff550055ff550055ff00ff55ff00ff55ff000055ff000055aa55aa55aa55aa
  | 1, 3 => 0x88888888aaaaaaaa8888888888888888888888880000000088880000888800008800880088008800808080808080808077777777777777776666666666666666
  | 1, 4 => 0xa8a8a8a8a8a8a8a8a5a5a5a5a5a5a5a5a0a0a0a0aaaaaaaaa0a0a0a0a0a0a0a0a0a0a0a000000000a0a00000a0a00000a000a000a000a0009999999999999999
  | 1, 5 => 0xaa00aaaaaa00aaaaaa00aa00aaaaaaaaaa00aa00aa00aa00aa00aa00aa000000aa00aa0000000000aa00a000aa00a000aa008800aa008800aa000000aa000000
  | 1, 6 => 0xaa880000aa880000aa80aa80aa80aa80aa55aa55aa55aa55aa22aa22aa22aa22aa0aaa0aaa0aaa0aaa00ffffaa00ffffaa00ff00aa00ff00aa00ff00aa00aa00
  | 1, 7 => 0xaaa0aaa0aa00aa00aaa0aa00aaa0aa00aaa0a0a0aaa0a0a0aaa00000aaa00000aa88aa88aa88aa88aa88aa88aa00aa00aa88aa00aa88aa00aa888888aa888888
  | 1, 8 => 0xaaaa0a0aaaaa0a0aaaaa00aaaaaa00aaaaaa0000aaaaaaaaaaaa0000aaaa0000aaaa0000aa000000aaaa000000000000aaa8aaa8aaa8aaa8aaa0aaa0aaa0aaa0
  | 1, 9 => 0xaaaaa0a0aaaa0000aaaaa000aaaaa000aaaa8888aaaa8888aaaa8888aaaa0000aaaa8800aaaa8800aaaa8080aaaa8080aaaa5555aaaa5555aaaa2222aaaa2222
  | 1, 10 => 0xaaaaaaaa00000000aaaaaaa0aaaaaaa0aaaaaa88aaaaaa88aaaaaa00aaaaaa00aaaaaa00aaaa0000aaaaaa00aa00aa00aaaaa8a8aaaaa8a8aaaaa0a0aaaaa0a0
  | 1, 11 => 0xaaaaaaaaaaaa0000aaaaaaaaaaa0aaa0aaaaaaaaaa88aa88aaaaaaaaaa00aa00aaaaaaaaaa000000aaaaaaaaa0a0a0a0aaaaaaaa88888888aaaaaaaa55555555
  | 1, 12 => 0xaaaaaaffaaaaaaffaaaaaaaaffffffffaaaaaaaaaaffaaffaaaaaaaaaaaaffffaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa00aaaaaaaaaaaaa0a0aaaaaaaaaaaa8888
  | 1, 13 => 0xaaafaaafaaafaaafaaaaffffaaaaffffaaaaffffaaaaaaaaaaaaffaaaaaaffaaaaaafafaaaaafafaaaaaeeeeaaaaeeeeaaaabbbbaaaabbbbaaaaafafaaaaafaf
  | 1, 14 => 0xaaffaaffaaffaaffaaffaaffaaaaaaaaaaffaaaaaaffaaaaaaff00ffaaff00ffaaff0000aaff0000aafaaafaaafaaafaaaeeaaeeaaeeaaeeaabbaabbaabbaabb
  | 1, 15 => 0xc0c0c0c000000000c0c00000c0c00000c000c000c000c000bbbbbbbbbbbbbbbbbbbbbbbbaaaaaaaaafafafafafafafafafafafafaaaaaaaaaaffffffaaffffff
  | 2, 0 => 0xcc00cc0000000000cc000000cc000000c8c8c8c8c8c8c8c8c3c3c3c3c3c3c3c3c0ffc0ffc0ffc0ffc0c0f0f0c0c0f0f0c0c0ccccc0c0ccccc0c0c0c0c0c0c0c0
  | 2, 1 => 0xccc8ccc8ccc8ccc8ccc0ccc0ccc0ccc0ccc0ccc0c8c0c8c0ccc0ccc0c0c0c0c0cc88cc88cc88cc88cc33cc33cc33cc33cc00cc00cc00cc00cc00cc0088008800
  | 2, 2 => 0xcccccccc00000000ccccccc0ccccccc0cccccc00cccccc00ccccc0c0ccccc0c0cccc8888cccc8888cccc3333cccc3333cccc0000cccc0000cccc000000000000
  | 2, 3 => 0xcccccccccccc0000ccccccccccc0ccc0cccccccccc00cc00ccccccccc8c8c8c8ccccccccc0c0c0c0ccccccccc0c00000cccccccc88888888cccccccc33333333
  | 2, 4 => 0xccccffffccccffffccccccccffffffffcccccccccfcfcfcfccccccccccccffffcccccccccccccccccccccccccccccc00ccccccccccccc0c0cccccccccccc8888
  | 2, 5 => 0xdddddddd55555555dddd5555dddd5555dd55dd55dd55dd55d5d5d5d5d5d5d5d5cfcfcfcfcfcfcfcfcfcfcccccfcfccccccffccffccffccffcccfcccfcccfcccf
  | 2, 6 => 0xeaeac0c0eaeac0c0eaeaaaaaeaeaaaaaeaea0000eaea0000eac0eac0eac0eac0eaaaeaaaeaaaeaaaea00ea00ea00ea00e0e0e0e0e0e0e0e0dddddddddddddddd
  | 2, 7 => 0xeeaaeeaaeeaaeeaaeeaaeeaaaaaaaaaaee00ee00ee00ee00ee00ee00aa00aa00ecececececececececcceccceccceccceaeaeaeaeaeaeaeaeaeaeaeaaaaaaaaa
  | 2, 8 => 0xeeeeccccaaaa0000eeeeaaaaeeeeaaaaeeeeaaaaaaaaaaaaeeee0000eeee0000eeee0000aaaa0000eecceecceecceecceecceeccaa00aa00eecccccceecccccc
  | 2, 9 => 0xf0000000f0000000eeeeeeeeeeeeeeeeeeeeeeeeeaeaeaeaeeeeeeeecccccccceeeeeeeeaaaaaaaaeeeeeeee00000000eeeecccceeeecccceeeecccccccccccc
  | 2, 10 => 0xf0c0f0c0f0c0f0c0f0c0f0c0e0c0e0c0f0c0f0c0c0c0c0c0f0a0f0a0f0a0f0a0f00ff00ff00ff00ff000f000f000f000f000f000a000a000f000f00000000000
  | 2, 11 => 0xf0f0f0c0f0f0f0c0f0f0f000f0f0f000f0f0c0c0f0f0c0c0f0f0a0a0f0f0a0a0f0f00f0ff0f00f0ff0f00000f0f00000f0f0000000000000f0e0f0e0f0e0f0e0
  | 2, 12 => 0xf0f0f0f0f000f000f0f0f0f0e0e0e0e0f0f0f0f0c0c0c0c0f0f0f0f0c0c00000f0f0f0f0a0a0a0a0f0f0f0f0a000a000f0f0f0f00f0f0f0ff0f0f0f000000000
  | 2, 13 => 0xf0f0f0f0f3f3f3f3f0f0f0f0f0f0fffff0f0f0f0f0f0f0f0f0f0f0f0f0f0f000f0f0f0f0f0f0c0c0f0f0f0f0f0f0a0a0f0f0f0f0f0f00000f0f0f0f0f0c0f0c0
  | 2, 14 => 0xf5f55555f5f55555f555f555f555f555f3f3f3f3f3f3f3f3f3f3f0f0f3f3f0f0f0fff0fff0fff0fff0f3f0f3f0f3f0f3f0f0fffff0f0fffff0f0f0f0ffffffff
  | 2, 15 => 0xfaaafaaafaaafaaafaaafaaaaaaaaaaafa00fa00fa00fa00fa00fa00aa00aa00f8f8f8f8f8f8f8f8f8f0f8f0f8f0f8f0f5f5f5f5f5f5f5f5f5f5f5f555555555
  | 3, 0 => 0xfafaf0f0aaaa0000fafaaaaafafaaaaafafaaaaaaaaaaaaafafa0000fafa0000fafa0000aaaa0000faf0faf0faf0faf0faf0faf0aa00aa00faf0f0f0faf0f0f0
  | 3, 1 => 0xfc00fc00fc00fc00fafafafafafafafafafafafaf0f0f0f0fafafafaeaeaeaeafafafafaaaaaaaaafafafafa00000000fafaf0f0fafaf0f0fafaf0f0f0f0f0f0
  | 3, 2 => 0xfcfcccccccccccccfcfc0000fcfc0000fcf0fcf0fcf0fcf0fcf0fcf0f8f0f8f0fcf0fcf0f0f0f0f0fcccfcccfcccfcccfcccfcccecccecccfcccfccccccccccc
  | 3, 3 => 0xfe00fe00aa00aa00fcfcfcfcfcfcfcfcfcfcfcfcf0f0f0f0fcfcfcfcccccccccfcfcfcfc00000000fcfcf0f0fcfcf0f0fcfcf0f0f0f0f0f0fcfcccccfcfccccc
  | 3, 4 => 0xff00aa00aa00aa00ff0000ffff0000ffff000000ff000000ff000000aa000000ff00000000000000fefefefefefefefefefefefeaaaaaaaafe00fe00fe00fe00
  | 3, 5 => 0xff00ff00aa000000ff00ff0055005500ff00ff0000ff00ffff00ff0000000000ff00fc00ff00fc00ff00f000ff00f000ff00cc00ff00cc00ff00aa00ff00aa00
  | 3, 6 => 0xff00ff00f000f000ff00ff00ee00ee00ff00ff00ea00ea00ff00ff00cc00cc00ff00ff00aa00ff00ff00ff00aa00aa00ff00ff00aa00a000ff00ff00aa008800
  | 3, 7 => 0xff00ff00ff55ff55ff00ff00ff00ffffff00ff00ff00ff00ff00ff00ff00f000ff00ff00ff00cc00ff00ff00ff00aa00ff00ff00ff000000ff00ff00fa00fa00
  | 3, 8 => 0xff55ff55ff55ff55ff55ff5555555555ff55ff00ff55ff00ff555555ff555555ff33ff33ff33ff33ff0fff0fff0fff0fff00ffffff00ffffff00ff00ffffffff
  | 3, 9 => 0xffaaff00aaaa0000ffaaaaaaffaaaaaaffaaaaaaaaaaaaaaffaa0000ffaa0000ffaa0000aaaa0000ffa0ffa0ffa0ffa0ff88ff88ff88ff88ff80ff80ff80ff80
  | 3, 10 => 0xffc0ffc0aa80aa80ffc0ff00ffc0ff00ffaaffaaffaaffaaffaaffaaff00ff00ffaaffaaaaaaaaaaffaaffaa00000000ffaaff00ffaaff00ffaaff00ff00ff00
  | 3, 11 => 0xffccff00ff00ff00ffccccccffccccccffcccccceeccccccffccccccccccccccffcc0000ffcc0000ffc0ffc0ffc0ffc0ffc0ffc0ff00ff00ffc0ffc0eac0eac0
  | 3, 12 => 0xffeeffeeaaaaaaaaffccffccffccffccffccffccff00ff00ffccffcceecceeccffccffccccccccccffccffccaa88aa88ffccffcc00000000ffccff00ffccff00
  | 3, 13 => 0xfff0fff000000000fff0ff00fff0ff00fff0ff00ff00ff00fff0f0f0fff0f0f0fff0f0f0faf0f0f0fff0f0f0f0f0f0f0fff00000fff00000ffeeffeeffeeffee
  | 3, 14 => 0xfffcfffcfffcfffcfffafffafffafffafffafffaaaaaaaaafff0fff0fff0fff0fff0fff0ff00ff00fff0fff0faf0faf0fff0fff0f0f0f0f0fff0fff0aaa0aaa0
  | 3, 15 => 0xffff0000eeee0000ffff0000eaea0000ffff0000cccc0000ffff0000aaaa0000ffff0000aa000000ffff000055550000ffff00000000ffffffff000000000000
  | 4, 0 => 0xffff00ff00ff00ffffff0000ffffffffffff0000ffff0000ffff0000fff00000ffff0000ffcc0000ffff0000ff000000ffff0000fafa0000ffff0000f0f00000
  | 4, 1 => 0xffff555555555555ffff555500000000ffff5500ffff5500ffff3333ffff3333ffff333333333333ffff0f0fffff0f0fffff0f0f0f0f0f0fffff00ffffff00ff
  | 4, 2 => 0xffffaa00aa00aa00ffffa0a0ffffa0a0ffff8888ffff8888ffff55ffffff55ffffff5555ffffffffffff5555ffff5555ffff5555ffff0000ffff5555aaaa0000
  | 4, 3 => 0xffffc0c0ffffc0c0ffffc0c0ffff0000ffffc0c0c0c0c0c0ffffaaaaffffaaaaffffaaaaffff0000ffffaaaaaaaaaaaaffffaaaa00000000ffffaa00ffffaa00
  | 4, 4 => 0xffffeeeeaaaaaaaaffffccccffffccccffffccccffff0000ffffccccccccccccffffccccaaaa8888ffffcccc00000000ffffcc00ffffcc00ffffcc00ffff0000
  | 4, 5 => 0xfffff0f0f0f0f0f0fffff0f0aaaaa0a0fffff0f0aa00a000fffff0f000000000fffff000fffff000fffff000ffff0000fffff00000000000ffffeeeeffffeeee
  | 4, 6 => 0xffffff0000000000fffffcfcfffffcfcfffffcfc00000000fffffc00fffffc00fffffafafffffafafffffafaaaaaaaaafffff0f0fffff0f0fffff0f0ffff0000
  | 4, 7 => 0xffffffaaffffffaaffffffaaaaaaaaaaffffff00ffffff00ffffff00ffffaa00ffffff00ffff0000ffffff00ff00ff00ffffff00aaaaaa00ffffff00aa00aa00
  | 4, 8 => 0xffffffff0f0f0f0fffffffff00ff00ffffffffff0000ffffffffffff00000000fffffff0fffffff0fffffff000000000ffffffccffffffccffffffcc00000000
  | 4, 9 => 0xffffffffa0a0a0a0ffffffff88888888ffffffff55ff55ffffffffff5555ffffffffffff55555555ffffffff55550000ffffffff55005500ffffffff33333333
  | 4, 10 => 0xffffffffaaaaaa00ffffffffaaaaa0a0ffffffffaaaa8888ffffffffaaaa0000ffffffffaaa0aaa0ffffffffaa88aa88ffffffffaa00aa00ffffffffaa000000
  | 4, 11 => 0xffffffffccccccccffffffffcccc0000ffffffffcc00cc00ffffffffc0c0c0c0ffffffffc0c00000ffffffffaaffaaffffffffffaaaaffffffffffffaaaaaaaa
  | 4, 12 => 0xffffffffff000000fffffffffcfcfcfcfffffffffafafafafffffffff0f0f0f0fffffffff0f00000fffffffff000f000ffffffffeeeeeeeeffffffffeaeaeaea
  | 4, 13 => 0xfffffffffffff0f0ffffffffffffccccffffffffffffaaaaffffffffffff0000fffffffffff0fff0ffffffffffccffccffffffffffaaffaaffffffffff00ff00
  | 4, 14 => 0xffffffffffffff00
  | _, _ => 0
def stateB : Nat → Nat → Nat → Nat
  | 4, 0, 0 => 0x9120563d34491205791944912057c9914912057619e4
  | 5, 0, 0 => 0x2446c92312c24500268815af5b523500244815bd60140500244805b25b5235002447f1bd5a523500251815b95b523500244815dd6c96d5002448156d48c395002447f1bd5b520500244815b255d235002516b16d48c24500244815bd48ca65942056f56d48c82600244815bd48c965002056b56d48ce35002448e2055b5235
  | 5, 0, 1 => 0x946056b16d48c946002448158f400ad500244815b25b50e5002508156d48c3650025f815b25b5175002448156d38c6c5002506f56d48c245912056bd6d48c826002448156d2c4645002446f56d48cc9500244815bd5b4985002448155348ce3500244815bd5b4a05002448b9bd569235002056b16d48c085002447f1bd5b51f5
  | 5, 0, 2 => 0x250815b25b5235002446bd6d48c24500244815f2545235002448152338c535912055b5232b47c6002056c96d190115002447fdb25b5235002055b5232c41150026c7edbd5b523500244815e45b5085002448156d48c92500244815b15b5235002446f56d48c8c500235815bd400e35002056f56d48c09500250815bd5b5405
  | 5, 0, 3 => 0x2445b5232c821500244815b25b51c5002445b52338c3c5942056f56d48c94600244815b25b4645002445b5232c0245002448156d48cb1591210815bd5b5236002446996d48ce3500244815d85b5235002446f56d38c695002448156d190385912056c96d48c7d600244815eb6c923500244815ab400e3500250815bd601235
  | 5, 0, 4 => 0x2055b5230e011500244815da6793959120d8156d48cad60024481552438c05002446cd6d48c24500222815bd594e35002446f55b48ce35002548ea055b523500251815ac5b46450026c7e1b25b5235002056f56d38c67500250815b95b52350024481557424bb5001bd5b52338c265002518de055b5235002447fdbd5b5195
  | 5, 0, 5 => 0x2448159f5b523500244815b55b523500244815b25b5235001f86e56948ce350024488dbd5b511500250815bd5b4645912056f56d48c8760024481552438ad5002448156d48c385912056f56d48cb56002056f56d48c875002056c96d48c11500244815b21904b500244815232c44b50026c8be246f4e35912055b5232c4196
  | 5, 0, 6 => 0x244815bd5e9425002445b4b1190245912056c96d48c196002508f5a55b523500254815d05b52350022c815bd46ce35002448152312c38500250815af5b523500244815b25a9235002056c92312c11500244815b259523500251815ac5b523500244815b25b50d500244815b2559235001f86e56d47ce35002518ee055b5235
  | 5, 0, 7 => 0x244899b25b5115002055b52338c3a5002056f56d460e3500250815bd5b523500251815ac48c4b5001f96f56d48ce35912055b5232c48260024481557424ad5002448156d428e35002448f1a45b523500244805bd58d23500244815bd410e3500267815b25b523500250815d15b523500244815af5b464500244815b248c4b5
  | 5, 0, 8 => 0x244815b25a5235002447f9bd5b523500250815bd48c4b500244815b267900591231815af5b523600244815b25b5205002508f6055b523500244815bd38c6e5002056f56d48cd8500244815bd6093a5002056bd6d48c11591212815b25b52360016d48cb1090115912056f56d48cc96002518156d48c3b5002445b523248245
  | 5, 0, 9 => 0x912056c96d48c826002447f1bd5a923500244815b265123500244815bd67934500244892056c96d5002446f52338c505912348156d48cad600244815b25b51f5912056c96d48c2b600244815b26456d5002448be056c923500244815af5b5235912056c96d48c886002446c96d190245002445b5232c424500244815b25b51b5
  | 5, 0, 10 => 0x2056f52338c4e5002448156d48c90500264815b2581235001b25b52309011500244815af48c4b500244815b05b52350024448cb112c24500244815b35b5235912055b5232b4936002446f56d448e35002448c5b2569235946056b16d48c826002448156d48cb5500250815ac5b5235002448156d48cb059122d815bd5b5236
  | 5, 0, 11 => 0x244815b2599235002446c96d48c245002056f56148ce3500244815d75b523500268815cf5b5235002445b5230e0245
  | 6, 0, 0 => 0x2056f56d48ccd045800912056c96d58d23600244815b25b5234458009922c815bd48ce36912056f56d48cdc211c00962056f56d35c646002447996d424e3091800912056f56d48cbf6002056f56d48ca8045800912056c96d38c64600244871bd5b4c4191800912056f56d48cc46002055b52338c36045800815c05b5232b4116002448156d48ce32c5a58912056f56d48c827
  | 6, 0, 1 => 0x2448156d48d0338d800912057f1b25b523600244815bd5612338d800962056f58a5b523600244815bd48cdf12d800912056f56d48c8b600244815bd5b523301a589122b815bd5b5237002448f6055b4ad19180097e056f56d52d176912056f56d48ce31ddc0094644815b25b5236912056f56d48cf7209c0091224815bd38c4b60024488e056f56d48d800912056f56d234646
  | 6, 0, 2 => 0x912056f56d48ce3105c009123d6956d48cad600244815bd2b46412d800815bd55d2338c11600244815bd5b54348d8009b23a7e16d48ce3600244815d15b5232a1800912057edbd5b523600244815bd5b5233d5800912056f56d48c0b600244815bd6416d38d800912056f52312c0c600244815bd5b5233cd800912056f56d48cf1600244815da5b5233118009a2056b16d48ce36
  | 6, 0, 3 => 0x244815bd5b523165800912056f56648ce36002448156d48cf70b9800815bd48cc412c11600244815bd59523311800911bd6392329024600244815bd5b54548d800911bd5b52338c246002056f56d48cad04580095a44815bd5b523600258912316f55a48d800912056f56545ce360024486a056f56d191800912057d15248cc4600257912056f56d48d800911bd5b523250246
  | 6, 0, 4 => 0x2057556d48cad045a448156d48cad20875700244815f454923301800815bd5b5231d411694644815bd5b523251e448b2056f56d48cc4700244815bd5b5233c18009123d8096d48ce3600244815bd5b549271800912056f56d20864600244815e655d0938d800912055b523250366002056f5b25b523045800912057a9bd48ce36002448f56d48ce30f5a44815bd5b52e48ce37
  | 6, 0, 5 => 0x24c912056f56d48d800912056c96d48cd76002445b5232b436091800912056f56d48ce9600244849bd5b5231e5800912056f56d48ccd600244815bd5b5233b18009b644815b25b523600244815e65b5092b58009a254815bd5b5236002448158e48ca40d9800912056f56d48ca86912056f56d48ce3219c00912056f56d4d9236002448156d48ce30d9800912057016d48cad6
  | 6, 0, 6 => 0x2056f58b5b523045a4483e056f56d48ce3700244815bd5b4d019180099258815bd5812360026c869f86f56d48d800912056e56d38c64600244815bd5b52a38d800912056e96d48ce3600244829bd48ce311d800912056f56d48c386912056f56d48ce3205c00912057456d48cad6002586f56d48c240458009624b815bd5b5236002446f56d404e3091800911da5b52338c246
  | 6, 0, 7 => 0x2055b5233dc36045800912056c96d54923600244815bd5b4dc191800912057296d48cad600244815bd55d2338d8006f52338c4b090116002446f56548ce3091800912056f56d48cd1600268815d36b16d48d8009b1f86f56d48c82600258912056c96d19180092e056f56d48c7d6912056f56d48cc4065c00912378156d48cad6002588156d48c36045800911f45492338c246
  | 6, 0, 8 => 0x24474dbd5b5230918009121e6f56d48ce360023a8156d48ce3045800912056f5b25b523600268962056b16d48d800911fc6f56d56923600244815bd5d12338d800912056b16d2b464600244815bd5b5233a1800912056f5233104b60020548ce312c36045800912055952338c36600244815b26396d48d800912056f56d48cbc600244815bd5b5232b5800912057156d48c826
  | 6, 0, 9 => 0x260912056f56d48d800911bd5b5232c82460024486dbd5b523311800912016f56d48ce3600244815bd5b54038d800815b25b52338c1160021c6f56d48cc4045800912056f58948ca4600244815d55b5232b5800912056f16d48ce3600244815da55d2338d800911bd5b52323479600244815bd5b5231d58009b1f86e56d48ce3600244815bd5b5232a9800912056f592400e36
  | 6, 0, 10 => 0x244815bd5b5231ed800912056f56d48cf6600258912056f56648d800912056f57c5b523600258911bd5b5230918008f6055b5232b411695244815bd5b523209c009a2056b12338c4b600244815f86c96d48d800942056f5a55b523600244815d35b5230d9800912057696d48cad6002056f56d48c8d04580091205755b25b523600244815bd48cc012d800912056f56b48ce36
  | 6, 0, 11 => 0x251815bd6b16d48da44815bd5b52338c2d7002448f6055b5232a1800912056f56d3f05a600258912055b5230d9800912056f5a75b523600244815f4549232b5800912056f58b5b5236002446f56d48cf7091800912055b52338c38600244815bd5b5231e1800815bd5b5233980c600244815bd5b523379800912056c99e5b5236912056f56d48cbb209c00912056f5875b5236
  | 6, 0, 12 => 0x244815bd5b52315d800912057596d48ce3600244815bd2086412d80086a056f56d48c1169122c815bd5b5232b5c00912055b5233dc36600244815bd5b4fb19180092e44815bd5b4646002448da056f50038d800815bd5c12338c0e600244815bd5b523321800912056f56947ce3600244815bd48ce3149800911bd48ce312c246002056f5232b44b045800912056f56548cad6
  | 6, 0, 13 => 0x244871bd5b523311800912055b52325075600244861bd5b523311a44815bd5a52338c82700244815bd48ccd12d8009123a8156d48ce36002448156d48ce30dd800815bd5b523208116912056f59e400e3209c0096e056f56d48ce3600244815bd48ca812d800912266f56d444c46002448152338c4b0d9a44815bd5b52338c857002448f5a55b52320980096244815ba5b5236
  | 6, 0, 14 => 0x2448be24815bd38da44815bd5b52338c80700244815c35b4e3179800912056f52a38c4b600244815bd5b523235800815bd5b50e38c11600259911bd5b523091a44815bd5b51b38c82700244815bd6012338d800962056f56d48cd7600258912056f55748d800912056e56d48cac600244815bd5b523319800912056c96d48ce3600244815bd5b54b191800912056f56948cdf6
  | 6, 0, 15 => 0x2056f56d48cd00458009a2055b52338c3b600244859bd5b5233118009123d815b25b52369122f815bd48ce3209c0091209815bd48ce36002056e56d48ce3045800912056f56d48c746002445b52320836091800912057d5bd5b52360024d912056f56d48d8009123d8156d48cad6912056f56d48cad065c0091226815b25b523600244815e65b509209800912056f56d38c656
  | 6, 1, 0 => 0x244815d25b5232b5800912056f5232b44b69121a815bd5b523069e44815bd5b51f38c8270025f815bd5b51738d800912055b5232b433600258912016f56d48d800912055cd2338c31600258815b25b52304580094644815bd5b4646002448c6006f52338d80099244815b25b5236002448ea055b523349800819bd5b52338c10600244815bd5b54838da44815bd5b5232200c7
  | 6, 1, 1 => 0x244815d548cad12d800912056f56d53899691212815bd5b523311c00912056f5231d44b691224815bd5b4e3209c00946056b16d48ce3600244815cd6f56d48d8009121a815bd5b523600244815da5b50938d800912057f1bd5b464600244815bd6c92312d800815bd5b52337011600244815bd5b51f37d800912056f56d3b864600269912056c96d48d80091217815bd5b5236
  | 6, 1, 2 => 0x244895bd5b51138d800962446f52312c24600244861bd5b5232a1800912056f5785b5236912056f56d48cdf209c009b1f86f56d38c646001f86f56d48ce3001a44815bd5dd6d48ce3700244899bd5b511335800912056f56d38c17600244815bd5b523209800912056f56d48cb9600258912055b5230e1800912265b51138c366002056b16d48cad045a4483a056f56d48ce37
  | 6, 1, 3 => 0x244815b95b52338da446f56d48cc420879700244815da5b523209800962448152312c366002448156d48ce30d1800912056f58b48c4b600244815d36c96d48d800912056f58848cc460026c946056f56d48d800912056f56d35064600244815ac5b5232a1a44815bd5b5232080c7002056f56d45ce300d800912056f56d438e3600244815bd5b5391918009120574d6d48cad6
  | 6, 1, 4 => 0x254911bd5b5230918009120548cf712c36600244815da5b50e38d800992056f56046ce3600244815bd5a523311800912056c96d53923600244815bd5b523229800912046f56d48ce3600244815bd5b4e3189800912056f56d48cc3600244815bd67900311800912056f56d48cd0600244815bd5b479191800962448ea055b52360025f815bd5951738d800912056f56d48cca6
  | 6, 1, 5 => 0x244815bd5b523371800911bd5b5232ec2460024b815bd5b523045800912056f56d48c8e6002448ee055b5232b5800912057d15248c82600244815bd5b51b311800912055b5233dcad6002446f56d49ce3075800912266f56d444ad6002447f1bd5b523445800912056f58f400e360024b815bd5b52301980094a44815bd5b523600244815e76f56d48d80096244815b25b5236
  | 6, 1, 6 => 0x244815bd5b52334d800912056c92338c4b600244871bd48cc412d800902056f56d48ce3600244815ac5b5232b5800912056f56d490e36912056f56d48ce3211c00912057d152438e3600244815b26916d48d8009120573dbd5b5236912056f56d48cc4221c00952448156d48c366002446f56d310640918009123a8152338c4b6002056f5232084b045800912056f56548c826
  | 6, 1, 7 => 0x2056f56d52d23045800912056f56d48cdd6002448156d310640d98009116d48cee2c424600244815b26b16d48d800912056816d48ce3600244815bd5b5232d9a44815bd5b5233102b700244815bd48c8d12d800912056f56448ce36912056f56d4b12338dc00912056f523408e36002448be056f523311800912055b5232ec36600258815bd48cd712d800912056f56d278566
  | 6, 1, 8 => 0x244872056c96d48d800912057156d48c796002446f56948ce30918009123d6956d38c64600244815bd5b53a38d800911bd6790038c24600244815b25b52345d800912056f57a48cad600244815bd5b523171800912036f56d48ce36912056f56d48ce3161c00912056f56d47cc4600244815bd5b52538d8009123d815232b44b600244815bd5b5233bd80097e58815bd5b5176
  | 6, 1, 9 => 0x2448156d48cf40d980097e056f51738c4b600244815da5b5232d9800912056f56d5089b6002056f56d38c64045800911bd5b51b38c246002447fdbd5b52338d800952056f56d48cd76002056f56d5389e045a44815bd5b52338c8370025f815bd5b4e31a180091224815bd5b4c46002446f56d444e3059800912056f5815b523600244815bd5b52301d800912056f55f48ce36
  | 6, 1, 10 => 0x2446f56d48c24019a4484a056f56d48cad79120571d6d48ce31d5e44815bd5b52338c7c70024486a056f52312d800946056f56d48c116002448156948ce30d980000244815b25b464500244815bd5b4e3199a44815bd5b52331082700244815bd55d232ed800002448156d48cb15002448159e400e30d98006f56d48c240440c696244815bd5b523159c009123f8156d48cad6
  | 6, 1, 11 => 0x244815bd5b5233c9a44815bd5b52338c7d7002057f1bd5b523045800912056f56d48cfb600244815bd5b5231dd800942056f56d48ce36002055b5230d81103180092e44815bd5b523600258815d26f56d48d8009122f6f52338c246002056f56d48cee045800912055b51b38c366912056b16d581232b5c0096244815bd5b50e60026d911fc6f56d48d800912056fd6d48ce36
  | 6, 1, 12 => 0x2056f56d48ca50458009116d48cee0d8246946448c6056f56d48dc00912056f50e38c4b600244815bd5b54748d8009122f8152338c36600244815bd5b523339800911bd5b51f38c24600265912056f56348d80096244815b95b5236002448156d48c36019800912056f56d53919600258912055b5230d18009116d38c640d8246912056f56d48cc0209c00912056f5232084b6
  | 6, 1, 13 => 0x264815bd48ce313d8009121c6f56d48c8d600244815b948ce312d800815bd5b523350116002448f6055b523371a44815c46f56d48ce37962448c2056f56d48dc00912056f56d48c916002448156d47ce30d9800815bd5b53948c11600244815bd678e31c1800912246f56d38c24600244815e65b4e31b5800912056f56d52d236002448f5a55b523351800912056f56d48c046
  | 6, 1, 14 => 0x244815bd5b4e3191800912056f56d46cad600244815bd5b52333d80096244815b248c4b600244815bd5b54e279a448156d48cad25075700244892055b4e30d98009123e815bd5b5236002446f56d48cdf091800912056f52b38c44600244815bd5b494191800912056f56948cad600244815bd48cd012d800912316f55a48cc4600244815bd60923291800912056f59e400ad6
  | 6, 1, 15 => 0x244815bd5b52138d800911bd5b5232c4246002448156d48cdf0d980094644815bd5b5236912056f56d48cad221e44815bd5b5232a0827002446f56d2b464091800912056f5233704b6912056f56d48cc0239c00911bd5692338c14600244815bd638a4191a44815bd5b52338c73700254815f86f56d48d800911bd5b5230900c6002056f56d48c79045800815bd5b52335c066
  | 6, 2, 0 => 0x244815bd5a12338d800912055b4ad19036600244815fc6f56d48da44815bd5b5232b42b79624b815bd5b523209c00912056f56d48c81600244815ac48cad12d800912056f56d48c7a6002448156d48c36031800912057416d48ce36002448be056f5232b5800912056f56d48cee6002056f56d48cc5045800912056f56d470e360026c912056c96d48da44815bd5b523334827
  | 6, 2, 1 => 0x244815bd5b5233b5800911bd5b5233ac246002448156d48cad085800912055b5232c424600264815bd581233118009120f815bd5b523600244815bd5b51f2b5800912055b52338c35600258815bd5b464045800962447fdbd5b523600244815bd5b52310180098644815b25b523600244815da5b4e3191800912056f5af5b523600244899bd5b5112098006f56d48cc4090116
  | 6, 2, 2 => 0x96244815bd5b5231f5c00912056f56538c64600244815bd5b523305800912056f56d48cd4600258866056f56d48da4484e056f56d48ce3700244815bd5b53948d800912056f56d2d064600244815f4548e3191800912057c1bd5b523600244892056f56d2b580096244815bf5b5236912056f55748ce3209c00912056f56d48ca560026c7e1bd5b52338d8008156d48cc40d8116
  | 6, 2, 3 => 0x912057556d48cad209c00912056f56d48cf9600244815bd5b5231e5800911bd5b5232bc24600268815ac5b523311a44815bd6c96d48c8270024489e056f56d48da51912056f56d58123700244815bd5b52325580091205799b25b52360023d6956d48ce3045800912315692338c36600253912056f56d48da44815bd5b5232b482700244815c55b52338d800815bd38c6412c116
  | 6, 2, 4 => 0x244815e05b5232b5a44852056f56d48cad7002057996d424e3045800991bd5812338c24600244815bd5b523315a44836056f56d48ce3700244815bd5b52336d800815bd5812338c02600244815bd5b52331d8009120574dbd5b464600244815da5b53948d800912056ed6d48ce3600244815bd5b52332d800002056c96d48c1150025a912056f56d48d80092e44815bd48c4b6
  | 6, 2, 5 => 0x912056f58b5b523209c00992055812338c36600244815bd5b5233e1800912056f54b48c4b600000912055b5230e140096244815bd5b464600244815b25b523019800912055b5232b43b600244815b25b5234218009123a8be0548ce36002446f56d48cc4065800911bd5b52331024600244815ac5b5233718005b52338c36090116002445b52338cb1091800815ac5b52338c016
  | 6, 2, 6 => 0x912056f56d48cee065c00912056f56d48cac600261912056f56d46580096244815bd5b51c600244815bd5b4f7191800911bd5b523300246002519123d8156d48d800912056f56d48cb869123a8156d48d0038dc00912055b523310366002448c5bd569232b580091231815b25b523600244899bd5b4e31a9a057e1bd66d6d48ce3700244815b25b523045800912056bd6d48ce36
  | 6, 2, 7 => 0x2056f56d48ce3045800912056f56d48c76600251912056f52312d800912056f59e40082600244815bd6092328580091e056f52338c486002448156d48cc00d9800815bd5b523250116002448f5a55b52338d8009123a892055b4e3600244815bd38c6412d800911bd5b5233b81b6002448e6056f56d48d800912056f54e2784b600244815f26c96d48d8009a1ac5b52338c246
  | 6, 2, 8 => 0x244815bd6156d48d800912056f56d4f92360026c961f86f56d48d80000244815b25b523500244815bd65d6d38d800912055b5233cc36600244815bd48cee12d800912056f55548ce3600244815bd5b5233a98009b1bd5b52338c276002056f58e48ca4045a44815bd5b52d48ce3700244815b65b52338d800912055b5233c436600244815bd5a523209a448ea055b52338c827
  | 6, 2, 9 => 0x264815bd581232b5800912056f56d48c806002448be1a815bd48d800912056f52338c4a600244815bd400e30f9800912056f55748cc46002468156d48ce30cd800912056c96d48d09600244815fc6f52312d800912056f56d5089e6962056f56d48cd7209c00912056f56d46c826912056c96d48ce3209c00912055b5233d43669121c6f56d48cc4209c006f56d48cad090116
  | 6, 2, 10 => 0x26c7e1bd48ce312d800912056e56948ce3600244815b75b5232b58009122f815bd48c826002446f56d48ca8091800815da5b52338c11600244815d95b52338d800912056d16d48cad6002445b52338c360918008156d48cad0d811600244815ee5b5232b5800912056f56d48ce569123d8156d48cad209c0091231815bd46ce3600244815e65b50938d800911bd5b482190246
  | 6, 2, 11 => 0x912056f56d48ce3155c009122a6f56d48ce36002057d15248ce3045800912056f56d500c46002448156d48ca80d98009122486a056f56d600244815bd5b51f209800912056f5233504b600244815bd4e52312d800912055b48219036600244815fa6f56d48d800912267f5bd5b4e3600244815bd5490e38d800911bd5b52333424600244815bd66d0038d800911bd5b5233b0246
  | 6, 2, 12 => 0x2446f55748ce3091800912056f58e48c976002448156d48ce3089800912056f56d48c94600244815bd5b549279800912056f5233e44b6912056f56d48ce3069c00912056f5231e44b600244815b25b56048d80091224815bd5b4826002056f56548ce3045800912056f57248ce369121a815bd5b523209c0000251815ac5b523500268815ac5b5232b5800912055b523334366
  | 6, 2, 13 => 0x2446f56d48cad091800912057556d48c946912056f56d4e523165c00912057996d438e3600244815bd5f96d48d80091205771bd5b4e3600244815b95b51f38d800912056f58e48ca46002448c5bd48ce3145800912056f52331c4b600244815f448ce3151800912056f56d48ce36002448158f5b5232b5800992056f58b58123600244815c248ce3115800912056f56d505236
  | 6, 2, 14 => 0x2589123d6956d48d800911bd5b5231d424691211815bd5b52338dc008d6056f56d48ce3600258912056f46412d800912056f52338c156002448156d48ce31bd800911bd6c96d48c246002448eda55b52338d800912056c96d48d19600251912056b16d48d800911bd48cc412c246002448155748ce30d980097e22815bd5b4e36912056f56d438e3209c00815d36f56d48c116
  | 6, 2, 15 => 0x244831bd5b4e31818009123a8156d48cc4600258912056d96d48da44815bd5b52334082700244815b25b5230d9800912056e56d48cdf600258815bd5b5230458009120548cc412c36600244815bd5b54d48da44815b95b52338c82700244815bd5b50138d800912057696d48ce3600244815bd5b5230bd800912055b5232b436600244871fc6f56d48d800911d55b5232b4246
  | 6, 3, 0 => 0x912056f56d48cdc209c00912056f56d48cb4600244815bd5b5402a1800912057d15248ce36002448f5a548ce312d800912056f58048cc46002056f56d48cf7045800912056c96d48cc4696244815b25b523209c00912056f56d48cbe6002448156d48c750d9800912056c96d48c24600244815bd5811b38d80091205789bd5b523600244815bd5b523349800912056f56d48ce06
  | 6, 3, 1 => 0x912056b16d48cad209c0000244815b248c4b500244815be5b52338d800912056f56d2ec64600244815bd5b523095800912056f56d48c846002589116d48c36091800815bd48ce312c11600244815bd5952338d800911bd62d6d48c24600258912057996d425800912056c96d48c9e6002056f56d48c11029800912316f55a48c82600254912056f56d1918009120577d6d48ce36
  | 6, 3, 2 => 0x244815bd6316d48d8009112338c4b0d82460025f815bd5b5173118009120574dbd5b52360025c815bd5b51738d800912056e16d48ce3600244815e6424e312d8009120562d6d48c366002445b5233dc36091800912056f56d520c4600244815c85b52338d800912056f56d4b123600244815bf5b523019800912056f55748cad600244815bd5a92338d800912055b5233d8366
  | 6, 3, 3 => 0x2586f56d48cd7091800992056f56048c82600244815bd5b5402b5800911b25b52338c24600244815bd5b52320d8009123d8156d48c94600244815bd48ce3131800912056f56d48cb26002448e96d48ce30918006f56d48c82090116002448c5bd56923341800912056f59948ce3600244815ab5b52338d800962056f56d48c0c600244815bd5b53848d800912056f56d48cb76
  | 6, 3, 4 => 0x2588156d48cd70d9800912055b5232b4126002448156d48cc60d98009121c5b523310366002056f56d190110318009120571d6d48c756002448f56d48cad091800912056f56d48c7c6002447f5bd5b5233118008156d48c820d8116002446f56d48c8d091800912056f56938c646912056f56d48ce3065c00912055b50938c29600258912056f56d48da44815bd5b52337c837
  | 6, 3, 5 => 0x2266f56d444e3045800912056f56d478e3600244815bd48ce312d800912056f56d19006600254815bd5b523309800912056f56d48c0a600244815bd6916d48d800912055b52323436600244815bd601232a1800912056f56d438c4600000942056f56d48d400912056f58948ca2694644815bd5b56248dc00912056f5232504b60026c911fc6f56d48d800912056f56d48cf76
  | 6, 3, 6 => 0x26c7e1bd5a52338d8009121a6f56d48c24600244815bd6316548d800912306f55a48ce36002456f56d48ce308d800912056f56d438c06002446f56d3b864091800912056f58e58d23600244815b95b523311800911bd48cad12c2460025f6f56d45ce30918009a2056b16d48c82600244815b25b5230e180096244815da5b5236002448be056f4e3191800815bd5b5232b8116
  | 6, 3, 7 => 0x2446f56d48c820918009123a8156d48cad600244815b25b523191a51912056f56d48d00700244815da48ce312da44815bd5b52338c187002448f2056c96d48d80092644815bd5b523600244815232b44b0d980096244815f454923600242815bd5b52338d80094244815bd5b52360025f8156d45ce30d9800912056f59e4e5006002448ba056f56d48da44815bd5b54b48c827
  | 6, 3, 8 => 0x244815bd55d0938da44815bd5b5232a0947002446f56d438e3091800912056f58048cad600258912056f56a48d800912056c96d48cad6912056f56d48ce3165c00912056f56d38c1e600259912056f56d48d800912056f56d430e360024486a055b5230d9800912078156d48ce3600254912056bd6d48d800912056f52338c4d600258815bd48c4b04580096244815bd595236
  | 6, 3, 9 => 0x244815bd5b5232e9800911b95b52338c246912126f56d48ce31e5c009a2056b16d48cdc600244815bd5b464031800912056f56d4dd23600258912056e16d48d800912056f56d48cd6600244815bd5b5232f5a51912056f56d48c82700255912056f56d48d800912056f56d4c923600244815bd5b4df191800912055b5232083660026c8bdf86f52338d800912055b5232b4756
  | 6, 3, 10 => 0x244815ac5b523251a58912056f56d48c1970026c891f86f56d38d80097e056f56d45cad600244815bd5b5230b1800962446c96d48c246002056f56d48cbb045800912056f56d48cae600244899bd5b51138da44815fc6f56d48c827002446f56d48cd0091800952056f56d48c116002057016d48ce303d8009b1f86f56d47ce36002448156d438e30d9a44815bd5b5233b8827
  | 6, 3, 11 => 0x244815bd5b523071800912055b52338c2a600244815e65b5092eda44815bd5b5232b4947912056f56d4e523209c009b1f86f56d48cdf600244815bd6393148d800912056f56d48ce26002448155248ce30a1800912056f55748c82600251815ac5b5232b5a4b815bd5b52338c7d7002448156d48cd00d9800911bd5b52337024600244815d36f52312d800815bd5b4c4190116
  | 6, 3, 12 => 0x2056f59e400e3045800912056f57a48ce36002448156d4a4e30c1800912056f56d48ce16912056f56d48cc41f5c0096244815bd48c4b6912057156d48ce3209c00942056f56d48cc46002448156d48cdc0d980099644815b25b5236002446f523408e3091a44815bd5b523350827952448c6056f56d48dc00912316f55a38c646002446b16d48cad09180097e44815b25b5236
  | 6, 3, 13 => 0x244815b25b55148d80095244815bd5b5236001bd5b4e319024045800962056c96d48cd7600244815b95b5232b5800912056f52338c46694644815bd6096d48dc00912056f5233e842600267962056f56d48d800815bd5b51b38c116002446f57148ce307da44815bd5b52338c7e700244815bd48cf712d800912056f56d38c5f6002056f56948ce3045800912056f56d438ad6
  | 6, 3, 14 => 0x912056bd6d48d400912056f56d310646002055b4e319036045a44815bd5b52338c7f70024a912056f56d48da44815bd5b52338c78700244815bd5b523355800912055b5232b42b600264815bd580e3191800912056f56d48cbb60022f815bd48ce30458009a244815b25b523691212815bd5b52338dc00815bd5b523044066000009116d48cb10916448ea056796d48ce37
  | 6, 3, 15 => 0x244815c66f56d48d800912055b5233b8b1600244815bd6212338d800912056c96d48d00600244815bd5b52310d800912056f56d480e3600244815bd6710038d800911bd48c8212c246002448ca056f56d48d800912056f59348ce36002056f56d47ce3045800912056f56c48ce360024b911bd5b5230918009a2378156d48ce3600244815bd5b5232258006f56d48cee090116
  | 6, 4, 0 => 0x244815b25b55a48d8009120548c8212c366002448156d48cf20d9800912056f57948c7269123d6956d48ce3209c0096244899bd5b511600250815bd5b5232a1800892056f56d38c1160025e815bd5b51738d800912056f5835b523600244815bd5b4c0191800912057416d48cc460024b912055b5230d9800912056f56d48c5b600244822055b5232b58009123a86a055b5236
  | 6, 4, 1 => 0x244815bd5b51b38d80098e056f56048ce3600244815bd5b53a2b5800912056c96d48c82600244815bd5b52838d800815bd5b52337c11600244815bd5b5232cd800912057d15748ce3600244815bd5a52338d8009123a8156d48c82600244815bd6790038da44876056f56d48ce37002446f56d52d23091800912056f56d48cf4600268815ac5b4e3191800911c15b52338c216
  | 6, 4, 2 => 0x258815bd5b54a48d800912056f57538c5d600244815da6790038d800912056f56d48c06600244815f46c96d48da44815bd5b52338c887002446f56d38c64091800815bd5b4ad190116002446f56d5389e091800912056f56d38c6b69123d8156d48cad251c00912266f51138c4b6002448156d52d230d9800815bd5b5230440c600244815bd6750038d8009b1f86f56d48cc46
  | 6, 4, 3 => 0x912056f56d48cad1f5c00911bd5b5233b8c4600244815bd5b54d46d800912056f56d2a064600244815bd48ca40fd800942056f56d48cad6002446f56d48cee091800912055b4e319036600244815bd5b54e415800912055b54e278366912056f56d48ce30adc00912156f56d48cc4600244815bd5b4e318da056f56d48ce335c7d700251911bd5b5230918009122f815bd48ce36
  | 6, 4, 4 => 0x2056f56d498e3035800912056f56f48ce3600244815bd5b52323d80099e056b16d48ce36002316f55a48ce3045a448d2056f56d48ce3791229815bd5b52338dc0091205791b25b523600244815bd5b53448d800912057695248ce3600244815b25b523291800946448156d48c36600244815bd5b51f38d800912056f56d3346460025f815bd5b517209800911fc6f56d48c246
  | 6, 4, 5 => 0x254912056f52312d800912056f55738c64600244815af5b523311800912056f56d48cdf6002446f56d48cd4091800912056f56d4d5236002446f56d4e523091a44815bd5b52338c82700244815c95b5232b5800911bd5b5233b424600244815fc5b5230d980091224815bd5b4e36002445b5232b424085800912056f56d48c1a69624484a056f56d48dc00912055b5233b8366
  | 6, 4, 6 => 0x2056f56d48c9f045800962056f56d48c886002446f56d48c7909180091226815bd594e36002448156d48cd40d9800912056f56d2b464600251815bd5b52335d800912055b53948c36600244815bd48cbb12d800912056c96d48c4b600251815bd5b5232ad800912056f56d48c0c600258912056f56d481800912056f56d43882600244815d45b5232b58009b1f85b52338c366
  | 6, 4, 7 => 0x2056f56d48cc4045800912057556d2b464600258912056f56948d800912056f56d1d464600244815bd5b5301c580096244815bd67900600244815bd5b53348da44815da5b52338c827002448f5a55b523311800912056f5b25b464600244815b95b523209800911bd5b52331079600244815bd5b523331800912056f57438c64600244815bd3106412d800912056f56d48cb16
  | 6, 4, 8 => 0x96244815bd5b523221c00912316f55a48ce3600258911bd5b464091800912085b52338c32600244815bd5b5233ad800912056f56d48c08600244815bd5b51638d800912056f5ae5b523600244815ed5b52338d80096a448156d48c36600258912056f56d46d800912056f56d468e3695244815bd6256d48dc00912055b5231e436600244815bd5b52339d800912056f56d4bd236
  | 6, 4, 9 => 0x244815bd46ce312d800912006f56d48cc46002589122f815bd48d8009b1f86f56d48cad6002445b523310360918009120b815bd5b4e3600244815bd48ce3125800912056f56e48ce3600244815cb6f56d48d800912056f5232cc4b600244815bd48ce3081800912057996d424c46912056f56548ce3209e44815ac5b5232b4947002056f56d48cc0045800912206f56d48ce36
  | 6, 4, 10 => 0x912056f56d48cf70ade44815d36f56d48c82700244815bd48c4b019800972056f56048ce3600244815bd5b523391800912056f56d32064600244815b26956d48d80096244815bd5b51f6002446f4e31904b091800815bd5b5230440b600248815bd5b4e3185800815bd48c4b0440c600258912055b4640d9800912056f56d48c05696244815bd5b5230adc00912056f58b5b4646
  | 6, 4, 11 => 0x911b25b523091644872126f56d48ce37002446f5233b84b0918009120538c6412c36600244815bd5b52238d800911bd5b5233a824600244815bd5b52327d80096244892056f56d6001bd5b52338c24045800912056f56d48ca9600244815bd6856d48d800912056f56d43ce36002446956d48ce3049800912055b4f7190366912056f5765b52338dc00912056f56d48caf6
  | 6, 4, 12 => 0x244815bd5b53c48d800912056f51f38c4b6002448156d48ce304d800912056f595400e36002448f5a55b5232a18009123a8156d38c64600264815bd5812338d800815bd5b482190116
  | 7, 0, 0 => 0x2446f56d48ce30901170024b912056f56d48ce3700258912057d1bd5b5237912056f56d48ce327882800244815f86f56d38c64700244815bd5692338c4b700244815bd5b523424c4700244815bd5b52338c4f7912056f56d48ce331082800244815d56f56d38c64700000912056f56d48cc46000008156d48ce30d811600244815bd5b55448ce37002056f56d48d1138c117912056f56d48ce320824800258912056f56d48c827
  | 7, 0, 1 => 0x2448c6055b52338c367002448156d48ce30d811700244815bd5b52338c48700244815bd6b16d48c827000009a2056b16d48ce3600244815bd5b53048c82700264912056f56048ce3700244815e66f55748ce3700244815bd5b52338c5a700244815bd48ce32084b700000912056f56d48cc0600244815bd5b5232b49b700244815bd6796d38c64700244815bd5b5232087d700244815f16f56d48ce37002448c5bd5b52338c247
  | 7, 0, 2 => 0x911bd5b52338c24600244815bd5b56048cc4700000815bd5b5232b41160026c815f86f56d48ce3700244832056f56d38c64700244815bd5b52338c4770025d912056f56d48ce3700244872056f56d48c82700244815bd48cfa38c4b700244815bd5b54b48ce3700244815bd5b52345c82700258912056f56d48ca47002448156d48ce30d82e700244815e66f56d48cad700244815f46f52338c4b700244815bd6956d48ce37
  | 7, 0, 3 => 0x244815ce6f56d48ce37002056f56d48ce335c117002446f56d48ce30901d700205701bd5b52338c11700000912055b52338c36600244815bd6a56d48ce3700244815bd5b56348ce3700244815bd5b523444e3700000912056f56d20864600244815bd5b54e38c9e79120571dbd5b52338c82800244815bd48ce32904b7002056f56d48ce30440e700268912056b16d48ce37002446f56d48d0938c24700244815bd5b55d48ce37
  | 7, 0, 4 => 0x2448f6056f56d38c64700244815bd48ce312c447002448c6056f56d48cad700244815bd5b5232b411700244815bd5b53f48ce3700244815bd5b5233b8e3700244815bd5b52338ca170024489a056f56d38c64700244815bd5b52338c28700000912056f56d48ccd600244815bd5b52338ca77002448156d48d0938c36700258912056f56d48c4b700251912056f56d48ce3700244856056f56d48ce3700000912056f56d48ca86
  | 7, 0, 5 => 0x244815bd5b52338cd47002056f58e5b52338c11700244815bd5b5233109e700244815bd5b53948ce3700244815bd68d6d48ce37002448f5bd6956d48ce37912056f56d48ce320864800000912056f55748ce36002056f56d5492338c117002446f56d5812338c24700244815bd5b52331024700244815bd5b54648ce3700244815bd5b523440e3700244815bd5b52331036700264912056f56d38c64700244815fc6f56d48ce37
  | 7, 0, 6 => 0x912056f56d48ce320875800000912057556d48cad6002448f6056956d48ce370026d912056f56d48ce3700258912056f5a55b523700000912056f56d48c75600244815bd5b52338c79700000912056f5b25b523600244815bd5b52338c0e700244815bd5b52338c54700244815bd5e56d48ce3700244815bd5b523424ad700000912056f5233104b6912056f56d48ce32b482800000912056f56d48cad6002448156d5812338c367
  | 7, 0, 7 => 0x2056f59e5b52338c11700000962446f56d48c24600244815bd6796d400e3700244815bd5b53148ce37002446f56d48ce30d8247002057e1bd5b52338c1170025f91226815bd5b4e3700263912056f56d48ce3700244815e66f56d424e3700244815bd5b52338cd77002448f6056f56d48cd4700244815c06f56d48ce3700244899bd5b523444e3700244815bd5b52338cab700205755bd5b52338c1170026c912056f56d48c827
  | 7, 0, 8 => 0x258912056f56d48d1170024490e056f56d48ce3700000912056f58b5b5236002446f56d48ce32782470026c912056e56d48ce3700258912056f56d38c64700244815bd5b54e38c64700244815bd6952338c4b7002446f56d48ce331024700244815c16f56d48ce3700244815bd6256d48cc4791212815bd5b52338c82800244815bd5b56948ce3700244815bd48ce312c48700244815ec6f56d48ce3700244815d16f56d48ce37
  | 7, 0, 9 => 0x244815bd5d56d48ce3700244815ca6f56d48ce3700245912056f56d48ce3700244815bd5b523310a8700000911bd48ce312c24697e44815bd5b52338c82800244815bd6596d48ce37002448156d48ce331036700244815bd5b55248ce3700244815bd48ce312c47700244816006f56d48ce3700244815bd5b56048cad7002448de056f56d48ce37002448156d48ce30d824700000962448156d48c36600258912056f56d58d237
  | 7, 0, 10 => 0x244815bd54923400e3700244815bd6b16d38c647000009120548ce312c36600244815bd48d1138c4b700244815bd6896d48ce3700258912057f1bd5b523700244815bd5b54b48d17700244815bd5b53b48ce3700244815bd5b52338c9c700244815bd6396d48ce3700000912055b5233dc36600244815e66f56d48c82700244815bd5b523414e37002448156d48ce327836700244815c36f56d48ce37002448be056f56d48ce37
  | 7, 0, 11 => 0x244815bd5b5232b436700244872056f56d38c64700000912056f56d48c8d600226815bd5b52338c11700244815f86f56d48ce3700244815bd5b56748ce370024489a056f56d400e3700000962056f56d48cd7600244815bd5b51738c64700000912056c96d48ce36000009121c6f56d48cc4600244815bd5b52342ce3700244815d56f56d48ce3700244815bd6716d48ce37000009123a8156d48ce3600000815bd5b523208116
  | 7, 0, 12 => 0x2448c6056f56d48c82700264815bd5b52338c11700244815bd5b52320811700244815bd5b53d48ce3700244815bd5b523310ad700244815bd6796d48ce370023d815bd5b52338c11700244815bd5b52344ce37000009123d8156d48cad600244815bd5b5232b424700244815c26f56d48ce379a244815bd5b52338c82800244815bd62d6d58123700244815da6f56d48ce3700244815bd5b52338c71700244815bd5b523310647
  | 7, 0, 13 => 0x244832056f56d48ce37912056f56d5692338c828002446f56d48ce3090237000009121a815bd5b523600244815bd5b52341ce3700244815ac6956d48ce3700244815bd67923400e3700000912056f5232b44b6912056f56d48d0038c8280000097e056f56d45ce3600244815e16f56d48ce3700258912056f56d48cd7700244815bd6756d48ce3700244815f46f55248ce370026d96244815bd5b523700244815bd5b5232b49e7
  | 7, 0, 14 => 0x2448c5bd5b55a48ce3700244815bd5b52342482700244815bd6392338ca4700244815bd6a16d48ce3700244815bd5b52338c56700248912056f56d38c64700000912056f56d48c8260024f912056f56d48ce37002446f56d48ce3190247002448c6056f56d48cd07002448156d48ce30d831700244815bd48ce335c4b7912057e1bd5b56048ce3800244815bd5b52338c94700244815bd5b52346ce370026f912056f56d48ce37
  | 7, 0, 15 => 0x244815bd5b52347ce37002448f6056f56d48ce3700244815bd5b52748ce3700244815bd5b52338c72700258912056f58e5b5237912057d1bd5b52338c828002448156d48ce319036700244815bd6396d5392370024489a056f56d48ce370025f912056f56d48cc4700000912056f56d438e360025c912056f56d48ce3700244815f47996d48ce37002446f56d48ce32b424700258912056f56d5492370025f912056f56d45ce37
  | 7, 1, 0 => 0x96244815b25b5236912056f56d48ce329082800269912056f56d48ce370025891205755bd5b523700244892056f56d48ce370026c912056f56d38c64700244815bd5b52338c00700000912056f56d48cd0600258815bd5b52338c11700264912056f56d48ce3700244815bd5492338c4b7002056f56d5392338c11700244815bd5b5232b4a8700000912056e56d48ce36002448156d48ce32b436700244815bd6a96d48ce37
  | 7, 1, 1 => 0x258912056f59e5b523700244815bd5b52338c9a700244815bd5b5233108d700244815bd5b52338c1b700264815bd5b56048ce3700244815bd5b56048c82700000912056f56d48cdc6002448c2056f56d48ce3700244815d26f56d48ce3700244815bd5ed6d48ce3700244815e86f56d48ce3700258912057e1bd5b523700244815bd6196d48ce3700244815bd5b52338c33700244815bd5b52338c27700244815bd6392338c4b7
  | 7, 1, 2 => 0x244815bd5b52338c01700244815bd6792338c4b700244815e36f56d48ce37912056f56d48ce32084b800244815c26f52338c4b7002056f56d48d1738c11700244815bd5b517400e3700244815f86f52338c4b700244815bd5b5232b46470025f911bd5b52338c247002056f5ac5b52338c11700000912056b16d48cad600244815d56f52338c4b700244815de6f56d48ce3700266912056f56d48ce3700268912056f56d48cc47
  | 7, 1, 3 => 0x2448156d48ce30d832700258912056f56d48ce3700244815bd5b52320824700244815bd5b54e48ce3700000815bd5b4e319011600244815bd5b52338ca3700244815bd5b52320836700244815bd5b55a48cc47002056f56d48ce30440d70024486e056f56d48ce3700244815e66f56d38c6470021c815bd5b52338c1170025f912055b52338c36700244815d36f56d48ce3700244815bd5b55c48ce3700244815bd5b523400c47
  | 7, 1, 4 => 0x268912055b52338c367002589123d815bd5b523700000912056f5232084b600244815bd5b52338c7d700244815f46f56d48cc4792e44815bd5b52338c8280000092e44815bd5b5236002448ee056f56d48ce3700244815bd5b5233dce370025891226815bd5b523700244815bd5b52327882700244815bd5b4e319061700268911bd5b52338c24700244815bd5b523454e3700244815bd5b52338c1f700244815bd5b523310827
  | 7, 1, 5 => 0x26996244815bd5b523700244815f46f56d48cc07912056f5a55b52338c8280024489a056f56d444e370024489a056f52338c4b700244815bd5b523474e3700270912056f56d48ce3700244815bd6b16d48ce370025f912056f56d48cad70026496244815bd5b5237002448c6056f56d38c647002446f56d48d0038c24700244815bd5b53048ce370024487e056f56d48ce3700244815bd5b4e319011700244815bd6556d48ce37
  | 7, 1, 6 => 0x2448156d5692338c367002446f56d48ce320824700264912056f52338c4b700244815bd5b52338c0d700244815bd6116d48ce3700244872056f56d48ce3700244866056f56d48ce3700247912056f56d48ce3700244862056f56d48ce37002448156d48d0038c367002448f6056f52338c4b700244815bd5b52345ce3700244815bd5b523310a4700000912056f56d52d236002446f56d5692338c24700244815bd5b52338c307
  | 7, 1, 7 => 0x244815bd5b52338c4270000094644815bd5b523600268912056f56d48cad70024485a056f56d48ce37002448156d48ce32083670026c815bd5b52338c117912056f56d48d1138c82800244815bd5b50938c647002447d1bd5b52338c247002448fe056f56d48ce3700244815bd5b4e31905e700000912056f56d38c64600244815bd5b55748ce3700000912056f56d5389e600244815c76f56d48c82700244822055b52338c367
  | 7, 1, 8 => 0x9b1f86f56d48ce3600248912056f56d48ce3700258912056f56d53923700244815bd5b523400ad700244815bd5b52338c6d700244815735b52338c367002446f56d48ce3290247912056f56d48ce335c88800244815bd5b52338c707002446f5715b52338c24700000912057f1bd5b523600244815f45b52338c367002448a2056f56d48ce3700000912056f56d48cee6912056f5ac5b56048ce3800244815bd5b5233104b7
  | 7, 1, 9 => 0x258912056f52338c4b70025e912056f56d48ce3700246912056f56d48ce3700244815bd5b5232b482700244815bd5392338c4b700244815bd5b52338c9d700000912056f56d48cd4600205799bd5b52338c11700244815bd5b56038c647912056f56d48ce32b494800000912056f56d4e523600244815bd5b523208647002448156d48ce3290367002056f56d4992338c11700244815d36f5ac5b523700244815bd5b55a48cad7
  | 7, 1, 10 => 0x2448156d48ce312c36700244815bd5b54248ce3700244815bd5b5233f4e3700258912056f56d48d177912056f56d48ce335c82800244815bd6956d48cc470026c912056f56d48ce370026c911f86f56d48ce3700244815f46f56d48cad700244815bd5b523208757912056f56d48ce320879800000912056f56d48c79600258912056f5ac5b5237002446f56d48ce312c247002448156d4a52338c367912056f5795b52338c828
  | 7, 1, 11 => 0x231815bd5b52338c11700244815bd5b52338c68700244815bd5b52338cbb700244815bd5b5232b4a4700244815f36f56d48ce3700244815bd5b4e319036700244815bd6496d48ce3700000911bd5b5233102460024484a056f56d48c82700254912056f56d48ce3700244815bd6b12338c4b700244815bd5b52338c3f700261912056f56d48ce379121c815bd5b52338c198002589121c815bd5b523700244815bd5b523418e37
  | 7, 1, 12 => 0x912056f56d5492338c82800000912055b523310366002448be057e1bd48ce3700244815bd5b523444c4700244872056f52338c4b791205755bd5b52338c2b800244815bd5b52338c21700247912056f52338c4b700244815bd5b4e331064700244815bd6356d48ce3700244815bd5b52338c9b700244815bd5b517444e3700244815bd48d1738c4b700244815bd5b52338cc2700244815bd5b4e31902470000096244815bd5b4646
  | 7, 1, 13 => 0x244815bd48ce312c42700244815bd5b5232b44b7912056f59e5b52338c3e800244815bd5b54948ce3700244815bd6096d48cad7000009123d6956d48ce36002446f5a55b52338c247912057e1bd5b523400e3800000912056f4e31904b6912056f58e5b52338c82800244815e66f56d48ce3700244815bd5b52338ca2700244815bd5b5233b824700244815bd5b52648ce3700244815bd5b4e32786470025f912056f56d48c827
  | 7, 1, 14 => 0x912057e1bd5b52338c82800244815bd5b52338c61700244815bd6956d48ca8700244815bd5b52338c99700244815a55b52338c3670000000244815b25b523500206815bd5b52338c11791205755bd5b52338c828002448da056f56d48ce3700244815bd5b52338c517002056f56d48d0938c1170024482a056f56d48ce3700244815ef6f56d48ce3700244892057e1bd5b4e3700244815bd5b509400e3700000815bd5b52338c116
  | 7, 1, 15 => 0x26c96244815bd5b5237002446f56d48cee38c24700244815bd5b55048ce3700244815bd5b52338c2e7002448c6056f56d48ce3700244815bd5b52338c3b700244815bd5b52338c117000009116d48ce30d824600244815bd5b52338c067002446f56d48d1138c24700244815e06f56d48ce37912056f59e5b52338c82800000912057996d424e3600268912056f56d48c827912056f56d48ce3208718002056f56d48ce30440c7
  | 7, 2, 0 => 0x912056f56d48ce36002448c6056f55a48ce370026c912056f52338c4b700244815bd5b4fc38c64700000912056f56d48c94600244815d16f56d48cc4700244815bd6956d48cad7002448c6056f523400e3700244815bd5b55a48c8270026196244815bd5b523700244815bd5b55948ce37002056f56d5812338c11700244815bd5b52335cc4700244815bd5b523400827002448156d48d1138c36700264912056f56d46ce37
  | 7, 2, 1 => 0x25891205799bd5b523700244815f46f56d48c82791226815bd5b52338c82800244815bd5b52338c0c700244815f76f56d48ce3700244815bd5b55248cc4700244816026f56d48ce3700000911bd5b5232b42460024481a056f56d48ce3700244815bd5b52338cdf700244815bd5b52338c3d700244886056f56d48ce3700244815bd5b523424e3700000912056f58e48ca4600268912056f56d48cdc700244815bd5b52338c5e7
  | 7, 2, 2 => 0x244815f46f56d438e37002446f56d48ce335c24700000912057696d48ce3600244815bd6d16d48ce37002056f56d48ce30d811700000912055b5232b436600244815ee6f56d48ce3700244815bd5b5233fce3700244815bd5b523444ad79123d815bd5b52338c82800244815bd5b5233109c70025f815bd5b52345ce3700244815bd6396d48cc47912056f56d48ce320872800244815bd5b4e32b464700244815bd5b52338c1d7
  | 7, 2, 3 => 0x912057d15248ce3600244705bd5b52338c247002056f56d48ce327811700244906056f56d48ce37002448156d48ce335c36700244815d56f56d48cc4700244815e66f52338c4b7002448ce056f56d48ce3700244815bd5b523290827002056f56d48ce331011700244815bd5b5232b4a17002056f56d48ce309011700000962056f56d48c11699244815bd5b52338c82800244815bd6dd6d48ce3700251912056f56d48cad7
  | 7, 2, 4 => 0x25891231815bd5b523700244815bd5b52338c297002448b2056f56d48ce3700244815db6f56d48ce3700258912056f56d48c117002446f56d5492338c24700244815bd5b523438e370024482a056f52338c4b700244815bd6796d48cc4700258912056f56d48c06700000815bd48ce312c11600000912056f56548ce3600268815bd6b16d48ce3700244815e56f56d48ce3700244815bd5b56048ce3700244815f86f56d48cc47
  | 7, 2, 5 => 0x244755bd5b52338c24700244815bd5b5232b4ab7002448158e5b52338c367002448c6056f52338c4b700244815bd48ce312c11700244815bd5815a48ce37000009120574dbd5b5236002448156d5492338c36700244815bd5b523464e3700244815bd5b5232084b70025f912056f56d38c64700244815bd5fd6d48ce3700244815bd58123400e37002446f58e5b52338c24700244815bd63d6d48ce3700245911bd5b52338c247
  | 7, 2, 6 => 0x912056f56d48cf7600244815bd5b52338c9e700244815d55b52338c367002446f59e5b52338c24700258912056f56d48d09700244815bd5b52338cc4700244815f66f56d48ce3796244815bd5b52338c82800244815bd5b52338c19700244815bd5b52338c2470000096244815bd5b5236002447e1bd5b52338c247912056f56d5392338c82800244815bd5b52335cad700244815bd5b52b48ce3700244815bd5b52338c367
  | 7, 2, 7 => 0x244815bd6956d48c82700264912056f56d48cc47912056f5ac5b52338c828912056f56d4c12338c82800244815bd5b55248cad700244815bd48d0938c4b7002448f6056f56d48cc47002448159e5b52338c36700244815bd5b52338cc0700000912056f52338c4b600244815cc6f56d48ce37912056f56d48ce32087d80024489a056f56d48cc4700268912056f56d38c6470024b912056f56d48c82700244815f85b52338c367
  | 7, 2, 8 => 0x244815bd5b4e320864700244815bd5b54c48ce3700244815c76f56d48ce3700244815d56f56d48cad700244815bd5b54f48ce37002056f56d48ce32b411700244815bd6256d48ce3700000911bd5b52320824600244815bd5b55a38c64700258912056f56d5812379121c815bd5b52338c828912056f56d48d1738c828002056f56d48ce319011700244815bd5b50038c64700262912056f56d48ce3700244815bd6396d48cad7
  | 7, 2, 9 => 0x244815bd5b52338c02700244815bd5b52338ccd700244815e66f56d48cbb7002448f5bd5b52338c24700244815bd6796d48cad700258912056f56d48d197002446f56d49d2338c24700244815bd5b52338ca8700267912056f56d48ce370026c912056f56948ce3700244815bd5812338c4b700244815bd6616d48ce3700000912055b52320836600244815bd5b52344482700244899bd5b52338c24700244815f86f56d48cad7
  | 7, 2, 10 => 0x244896056f56d48ce3700244815bd5b52338c23700258912056f56d48c247002056f56d48ce30440f700244815bd5b5233f0e3700244815bd5b52338c317002448f6055b52338c36700258912056f56d48c3670024489a056f56d48ccd700000912266f56d444e3600244815bd5b53948d00700264911bd5b52338c2470024489a055b52338c3670024488a056f56d48ce3700244815bd5b52338c12700244815f46f56d38c647
  | 7, 2, 11 => 0x244815bd5b5232b4947002448156d48ce30d8337002056f56d48ce638c1170026a912056f56d48ce3700258912056f56d48c9e700244815bd5b52338c64700244815bd5b54e48c9e70025f815bd5b52338c11700244815bd5b4e31905d700244815bd5b4e319060700244815bd5b5233dc36700244815bd5b4e3290647002446f56d48ce30901b700258912056f56d48cc4700264912055b52338c36700244815bd5b54e48cc47
  | 7, 2, 12 => 0x244815bd48ce32784b700244815bd5b5232087970024489a056f56d48cad700244815bd6b16d48cc4700244815bd5f56d48ce3700244815bd6c96d48ce3700244815bd48ce33104b700244815bd5e56d48c8270024e912056f56d48ce3700244815bd48ce312c2470000096244815bd48c4b600244815bd5b52338cad7002448ea056f56d48ce3700244815bd4ad2338c4b700244815bd48ce312c3670026c912056f56d47ce37
  | 7, 2, 13 => 0x244872056f56d48cc470000095244815bd5b523600264912056f56d48cad7002446f56d5392338c24700268815bd5b52338c11700244815bd5b52338c6a700244815bd5b52345cc47002448ea057e16d48ce37002448f6056f56d48cad70026c912056f56d48cdf700244815bd5b4e31904b700244815bd5b52335c8279b244815bd5b52338c828002056f56d48ce304410700244815d55b52338cad700244815bd5b52338c757
  | 7, 2, 14 => 0x244815bd5b523398e3700265912056f56d48ce370025f912056f56d48ce37002056f56d48d0038c11700244815bd5b55248c82700258912055b52338c36700244815bd62d6d48ce3700000912056f56d310646002448156d5392338c367912057e1bd6796d48ce3800244815bd5b52338c0f700000912056f56d48cbb6002446f56d48ce30901f700244815bd5b54a48ce370024484a056f56d48ce3700258911bd5b52338c247
  | 7, 2, 15 => 0x244815bd6956d38c64700244815ac5b52338c367002056f56d48ce320811700244815bd5b52338c3270024486a057e1bd5b5237002446f56d48d1738c24700244815bd5b52338cd9700000912056f59e400e3600244815bd5b4e31905a700244815bd5b52338c457002056f56d5692338c117002448156d48cf738c367002446f5ac5b52338c24700244815bd6396d48c82791205799bd5b52338c82800244815bd5b52338c167
  | 7, 3, 0 => 0x244815bd5b523208717002448156d48d1738c36700244815bd5b52338c8d700244815bd5b52338c03700000815bd5b5230440c600244815fd6f56d48ce3700244815f86f56d48c82700258912056f56d48c64700258815bd5b52338cd77002448156d48ce30d830700000912056f56d46ce3600244871bd5b52338cc4700244815bd5b52338c10700244815d56f56d48c82700244871bd5b52338c24700000912056f56948ce36
  | 7, 3, 1 => 0x912056f56d48ce320811800258912056f5b25b5237000009122f815bd48ce3600244815bd6396d48ca4700000912056f56d48c066002448f6055b52338cad700258912056f56d48cad700244815bd6796d48c82700244815bd5b52338c88700244872055b52338c36700244815bd5b54448ce3700268912056f56d48ce3700000911bd5b4e319024600244815bd5b54e48cad700244815bd6e56d48ce37002057d1bd5b52338c117
  | 7, 3, 2 => 0x244815bd6696d48ce3700244815bd48ce32b44b700244815bd5b5230440c700000912056f56d47ce3600244815bd5b523400e370026c912056f56d48cc4700244815bd5b52338c3e7002056f56d48ce329011700000911bd5b5233b824600000912055b4e319036600244815bd5b51138c64700244815bd48ce31904b7002056f5705b52338c11700244815bd5b52338c2b791231815bd5b52338c8280025f912056f56548ce37
  | 7, 3, 3 => 0x244815da5b523400e3700244815bd5b523310c2700244862056f56d48cad700244815f45b55248ce3700244815bd5b52338c82700244815e65b523424e3700244815bd5b5233f8e3700244815bd5b52345cad700254912056f56d48cc470000091224815bd5b4e3600244815bd66d6d48ce3700244822056f56d48ce370024486a056f56d48ce3700244815bd5b55a48ce3700244815bd6b16d48cad700244815bd5b55e48ce37
  | 7, 3, 4 => 0x2448f6056f56d48c82700244815e66f56d48cc47002448ae056f56d48ce3700244815bd5b523310a2700244815bd5b52320872700000912056f56d2b464600244815f46f56d48ce370024489a056f56d48c82700000912056f56d48c0c60026596244815bd5b52370025f96244815bd5b5237002056f56d48ce312c11700244815bd5b56548ce37912056f56d48d0938c82800000912056f56d48cdf600244872056f56d48cad7
  | 7, 3, 5 => 0x244815bd5b52338ca470026b912056f56d48ce3700244815bd5b4e335c64700000815bd5b52331011600244815bd5c16d48ce3700244815bd5c56d48ce3700244815bd5b52338cd070025f912056f52338c4b700244815bd5b52338c97700244815bd5b54948cc4700264912056f56d48c82700244815bd5b523450e3700246912055b52338c3670026c911bd5b52338c24700244815bd5cd6d48ce3700244815bd5b5233e8e37
  | 7, 3, 6 => 0x26e912056f56d48ce3700244815c96f56d48ce3700244815bd6296d48ce37002446f56d48ce309021700244815bd5b52948ce37002689123d8156d48ce3700000912316f55a48ce360026896244815bd5b5237912056f56d5812338c82800244815bd5b52338cdc700244815bd5b52338c5d700244815bd5b52338c60700244815bd48ce312c4570026c912055b52338c3670026491231815bd48ce3700258912056c96d48ce37
  | 7, 3, 7 => 0x244815c36f56d38c64700244815bd5d56d38c64700244815d46f56d48ce3700244815bd5b52338c4b700258912056f56d48d00700268912056f52338c4b700244815e96f56d48ce3700244815bd5b55238c64700244799bd5b52338c24700244815bd6096d48ce37002056f5a55b52338c11700244815bd5b52338cda7002448c6056f56d48cc4700244815bd5b52331011700244815bd5b52338c44700244815ac5b52338cad7
  | 7, 3, 8 => 0x244815bd5b54248cad700244815bd48d0038c4b7912056f56d5392338c56800244815bd5b54e48c82700000992056f56048ce36912056f56d48ce32083680026c912056f56d48cad700244815e65b52338c367000006f56d48ce309011600258912056f56d56923700244815bd6396d38c64700244815bd5b52338c147
  | 8, 0, 0 => 0x99244815bd5b52338de448f6056f56d48ce3791226815bd5b52338dc00912056f56d48c826912056f59e5b52338de44815f86f56d48ce3791205755bd5b52338de44815bd6396d48ce37912056f56d5492338de44815bd5b52338cd7700244815bd5b5232b5800912055b52338c366912056f56d48d1138dc00911bd5b52338c246912056f5a55b52338dc00912056f56d48cc46
  | 8, 0, 1 => 0x258912056f56d48da44815bd5b52338c367912056f56d5812338de44815bd5b523424e3700244815bd5b52338da448c6056f56d48ce37912056f56d48ce3045c00815bd5b52338c11691205799bd5b52338de6c912056f56d48ce3700244815bd5b4e3191a44872056f56d48ce37912056f56d48d1738de44815bd6b16d48ce3796244815bd5b52338de44815bd5b54e48ce37
  | 8, 0, 2 => 0x912056f56d48ce312de44815bd5b52338ca47912057d1bd5b52338de44815bd5b52338c827912056f56d5692338de44815bd5b523400e379a244815bd5b52338de5f912056f56d48ce37912056f56d48ce32b5e44815bd5b52338c64700244815bd48ce312da44815bd5b52338c9e7912056f56d48ce3311e44815bd5b52338c247
  | 9, 0, 0 => 0x912056f56d48ce36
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
  | 0, 0 => 0xff18cffff00000ff18c992300000ff18c800000000ff000192000000e3f838710000001f07f80f00000000fff800f00000000007fff
  | 0, 1 => 0xff0007ff000000e0f807f0f000001c07c78ef0000000e7366dc0000000e730000000000000066d000000fffffffff00000fffff992f
  | 0, 2 => 0xfff03e3f838710fff03000000710fc0ff1f07f80f0fc0ff0000000f003fff00fff800f03fff00000000f00000fffffffff00000fffff8000
  | 0, 3 => 0x3f00000007f0f000fc1c07c78ef000fc0000078efe38e200e7366dce38e20000066dc1c71dff18c99231c71d0000019231c71d000000000
  | 0, 4 => 0xffffffffffffffffffffffff8000fffffff18cfffffffff000007ffffffff000000000fc000ff0007ff0fc000000007ff003f00e0f807f0f
  | 0, 5 => 0x38e200e7366dc038e200e73000c1c71d0018c99230071dff18c99230071d0018c800303fff00fff800003f0300f838000000ff0007f8000
  | 0, 6 => 0x3fff00fffffff03fff00fff800f03fff00fff800003fff00e73000c03fff0000000000000000fff800003f0000f80000f000fc0007c000f
  | 0, 7 => 0x1c01d1f00c8020fc003030038010fffff00ffffffffc00000ffffff003ffffffffffff03fffff0007ff003ffffffffffff03ffffffff992f
  | 0, 8 => 0x1f07f8000fc0fc1f07c00f0fc0001f00000f0000fc1c07c00e0e00e200e7366dce00e20007300d01c71d1f00c99231c01dff18c9923
  | 0, 9 => 0xfc0ffffffffffffc0ffe0f807f0ffc0fffffff87f0fc0ff1f07ffffffc0ff1f07f80f0fc0ff1f07f8000fc0ff1c07c00e0fc0ff000000000
  | 0, 10 => 0x1c701ff18c99231c701e318081001c701000000000fffff1ffff80fffff001ff8000fffffff1ffff80f0fffff1f07fffff03f001f07fff0f
  | 0, 11 => 0xfff00e3f800710fc000e3000071003f00e0f800700e38e200e7306d0e380200e7366dce380200e0306101c71dff18c81201c71de31809923
  | 0, 12 => 0xfff031c07c78effff03fffff87f0fff03e3f83fffffff03e3f838710fff03e3f838000fff03e0f800700fff0300000000000000e3f838000
  | 0, 13 => 0xfc000ff00007f003ffcfcffc07e0fffffe3fff871ffc0fce307c071ffffffe3fff8710fffffe3f83ffff000fce3f83f8effff03fffffffff
  | 0, 14 => 0x1c01cff00c1923fc000ff0007ff01c000ff000192000000ff00000000071cfc18c192300700e018019030001c1c00c1823ffffffffff87f0
  | 0, 15 => 0x1c71de018019031c71d1c00c18231c71d0000000001c000ff18c992000700ff18c99030001cff18c982300000ff18c80001c700ff1801923
  | 1, 0 => 0x1c71d00e7366dc1c71dfff8f9f331c71dff1ff99f31c71dfffff992f1c71dff18cffff1c71dff18c99231c71dff18c80001c71dff0001920
  | 1, 1 => 0x1ff1ffff8f99231c7ffff1ff9923fffffff18cffffe38e2ff18ce6dcfff1fff18c9f33fc7ffff18c99f31ffffff18c992f1c71dfffffffff
  | 1, 2 => 0xfc7ffff1ff99f3e07e2e01f319d3ffffffffffffff1fffffffff992f1c000fffff992003ffffffff800f00000fffff80001f8e2ffe73192c
  | 1, 3 => 0xe000e7366dc000e00007060cc000e000000000000000000700000000000000060c00000000000600cfff1ffff8f9f33e381e1ce0f1e33
  | 1, 4 => 0x38e000e7066cc1f81d1fe0ce62c0380000e7366dc0380000e00660c038000000000000000000e000000000000000066001c7e1e31f0e1cc
  | 1, 5 => 0xe38e20000066dce000000e7366dce00000000066d0e0000000000000e000000000000000000000006600000000000060c000000000000000
  | 1, 6 => 0x700000e00000000066dce071d0018ce6d3e380200e0366d0e00e20007366d0fffff000007ffffc000000007ff0fc0000000066d0
  | 1, 7 => 0xe38000000066d0e000000e0066d00380000e00660c0000000e000000e00e00007066dce00e00000066d0e00000007066d0000e00007060cc
  | 1, 8 => 0xe00e200e7300d0038e200e73000c0000000e7366dc0000000e7300000000000000000000000000000000e38e000e7066dce380000e0066dc
  | 1, 9 => 0x380000e7300000000000e736600000e000e7360cc000e000e7300000000000e7360c00000000e73600c1c71d00e731923e380200e730610
  | 1, 10 => 0xe38e2000000000e380000e7366dce00e000e7366dce000000e7366d0e000000e730000e00000000066d0038e000e7366cc0380000e73660c
  | 1, 11 => 0xe38e200e730000e38e200e0066dce38e20007066dce38e20000066d0e38e2000000000e38e200e00660ce38e20007060cce38e2ff18c9923
  | 1, 12 => 0xe3fff00e7366dfe38e2fffffffffe38e200fffe6dfe38e200e737fffe38e200e7366dce38e200e7366d0e38e200e73660ce38e200e7360cc
  | 1, 13 => 0xe38ff00e7fe6dcfffff00e737ffffffff00e7366dcff8e200e737ffce3fe200e737fdfe38fe00e737efffffe300e7367dcff8ff00e7366fc
  | 1, 14 => 0xe3fff00fffe6dfe3fff00e7366dce38e200fffe6dc03fff00fff800f0000000fff8000e3fe200ff366dfe38fe00e7f66dfe3fe300ff3e6dc
  | 1, 15 => 0x7800fffe3e3ff3e7dcfffe300e7366dcff8ff1fe7fe6fcff8ff00e7366dcfffff00fffffff
  | 2, 0 => 0x1c0000000000e00007078cffc00303003f81f03fff00ffff80f03f00000007f0f000fc0000078ef0000000000780f
  | 2, 1 => 0xe01c07078ef000001c00078ef000000000078cf0000000000780f000e01c07078ec03f031cf83f8e0000001c00078e0000000000060c0
  | 2, 2 => 0xfc000000000000001c07c78ef000001c07c78e0000001c07c780f000e01c07c60ccfff031c07c0710000001c07c000000000000000000
  | 2, 3 => 0xfc1c07c0000000fc1c00078ef000fc1c00078e0000fc0007078cf000fc00000780f000fc000000000000fc0007060cc000fce3f838710
  | 2, 4 => 0xfffff1c07c7fff000fcfffffffff000fc1f07ff8ff000fc1c07c7fff000fc1c07c78ef000fc1c07c78e0000fc1c07c780f000fc1c07c60cc
  | 2, 5 => 0x1c7fdff18c99231c71dff1fc99231c71dff18cf9e31c71dff18cf92ffc0ff1f07ff8ff000fc1f07ff8ef03fff1cffff8ef000ff1c07ff8ef
  | 2, 6 => 0xe73780fe38e200e7366dc0000000e730000e0000000007edfe38e200e737edce0000000007ed00380000e007e0f1c7fdff1fcf9ef
  | 2, 7 => 0xe38e21ce737efce38e200e7366dce00001c0007ef0e00000000066d0038fc1ce7c7eef000fc1c07c7eefe38e200e737edfe38e200e7366dc
  | 2, 8 => 0xfc00e730000e38e21ce7f66dce38e200e7366dc000001ce7f00000000000e730000e00fc1c07c7effe00fc0000066d0000fc1c07c78ef
  | 2, 9 => 0xe00000000e38fe1ce7f7effe38fe00e737edfe38fe1c07c78efe38fe00e7366dce38fe000000000000fc1ce7f78ef000fc1c07c78ef
  | 2, 10 => 0xe00007f0f00000000007e0f0000000000780f03800e0e007f0c000ffe007fff0000000e00007f000000000000660000000000000000
  | 2, 11 => 0xe0f807f0f00000e0f807f0000000e0f80780f03800e0f80660cfc0ffe0f8000f000000e0f8000000000000000000003800e0e007f0f
  | 2, 12 => 0x3f00e00007f0003f0000e007e0f03f0000000780f03f0000000000003f0000e00660c03f0000000660003f001f07f80f003f00000000000
  | 2, 13 => 0x3f00e3f83ff1f03f00e0f807fff03f00e0f807f0f03f00e0f807f0003f00e0f80780f03f00e0f80660c03f00e0f80000003f00e00007f0f
  | 2, 14 => 0x1c71dfff8c99231c71dff18cff23fff03e3f83ff1f03f00e3f83ff0f03fffe0fffff0f03f03e0f83ff0ffffffe0f807fff03f00fffffffff
  | 2, 15 => 0xe38e2e0e737fdce38e200e7366dce0000e00007fd0e00000000066d003fe0e0ff07fcf03f00e0f807fcf1ff1dfff8cff2f1ff1dff18c9923
  | 3, 0 => 0x3f0000e730000e38e2e0ff366dce38e200e7366dc00000e0ff300000000000e730000e3f00e0f807fdfe3f000000066d003f00e0f807f0f
  | 3, 1 => 0xfc0007fe0e3fe2e0ff37fdfe3fe2e0f807f0fe3fe200e737edfe3fe200e7366dce3fe200000000003f00e0ff37f0f03f00e0f807f0f
  | 3, 2 => 0xfc1c07c78ef00000fcffc000003f00fcf807fef03f00e0f807fcf03f00e0f807f0f000fcfc07c7fef000fc1c07c7eef000fc1c07c78ef
  | 3, 3 => 0xe00000000066d003ffcfcffc7fef03ffce0f807f0f03ffc1c07c78ef03ffc00000000003f00fcffc7f0f03f00e0f807f0f000fcfcffc78ef
  | 3, 4 => 0xe00000000066d003fffff000000f00000ff00000000000000000000000000000000000e3ffefcfff7fffe3ffe00e7366dce0000fc0007ff0
  | 3, 5 => 0xfc000000000000fc000ff0001920fc00000fff800ffc00000000000000000ff0007fe000000ff0007f0000000ff00078e0e0000ff00066d0
  | 3, 6 => 0xfc000e00007f00fc0001c0007ef0fc000000007ed0fc0001c00078e0fc000000007ff0fc0000000066d0fc000000006600fc0000000060c0
  | 3, 7 => 0xfc000ff18cfff3fc000ff0007ffffc000ff0007ff0fc000ff0007f00fc000ff00078e0fc000ff00066d0fc000ff0000000fc000e00007fd0
  | 3, 8 => 0xfc71dff18cfff3fc71dff18c9923fc000ff18cfff01c71dff18c9923fff03fff83fff0fc0ffff07ffff0fffffff0007ffffc000fffffffff
  | 3, 9 => 0xfc00000e730000e38e2ffe7366dce38e200e7366dc00000ffe7300000000000e730000ff800ffe007ffcfc0e0ff0707ffcfc000ff0007ffc
  | 3, 10 => 0xfc0000000066dcfc000ff0007ff0ff8e2ffe737ffcff8e2ff0007ff0ff8e200e7366dcff8e2000000000fc000ffe737ff0fc000ff0007ff0
  | 3, 11 => 0xfc000ff0007ff0000fcff07c78ef000fc1c07c78ef000fc1c07c78ef00000ff07c0000fc000ff0007ffffc000ff0007ff0fc000000007edf
  | 3, 12 => 0xff8fe00e7366dcfc0fcff07c7ffffc0fcff0007ff0fc0fc1c07c7efffc0fc1c07c78effc0fc0007066dcfc0fc000000000fc000ff07c7ff0
  | 3, 13 => 0xfff00000000000fc000fff807ff0fc000ff0007ff003f00fff807f0f03f00e0f807f0f03f00e0f807f0f00000fff800000ff8feffe7f7fff
  | 3, 14 => 0xffffcffffc7ffffffe2ffff37ffffffe200e7366dcfff00fff807ffffff00ff0007ff0fff00e0f807fdffff00e0f807f0ffff0000e0066dc
  | 3, 15 => 0x1ce7f00000000000e730000000001c07c00000000000e7300000000000000000000000ff18c800000000000007fff00000000000000
  | 4, 0 => 0x3fff00fff800f00000fffffffff00000fffff800000000fff80000000000ff07c000000000ff000000000000e0ff3000000000e0f800000
  | 4, 1 => 0x1c71dff18c99231c71d0000000001c000fffff9920fff03fffff8710fff03e3f838710fc0fffffff80f0fc0ff1f07f80f003ffffffff800f
  | 4, 2 => 0xe00000000066d003800fffffe60c000e0fffffe0cc1fffffffff992f1c71dfffffffff1c71dfffff99231c71dfffff80001c71d00e730000
  | 4, 3 => 0xffffff80f00000fffff80000000000000780fe38e2fffffe6dce38e2fffff8000e38e200e7366dce38e2000000000e0000fffffe6d0
  | 4, 4 => 0xe38fe00e7366dc000fcffffff8ef000fcfffff8000000fc1c07c78ef000fc00e7360cc000fc00000000000000ffffff8e000000fffff8000
  | 4, 5 => 0x3f00e0f807f0f03f0000e73660c03f0000000660003f0000000000000000fffffff0000000fffff800000000000000000e38feffffffeff
  | 4, 6 => 0xfc00000000000003ffcfffffffef03ffc00000000000000fffffffe0e3fe2fffffffdfe3fe200e7366dc03f00fffffff0f03f00fffff8000
  | 4, 7 => 0xff8e2ffffffffcff8e200e7366dcfc000ffffffff0fc000fffffe6d0fc000fffff8000fc000ff0007ff0fc00000e7366d0fc0000000066d0
  | 4, 8 => 0xfffff1f07f80f0fffff00fff800ffffff000007ffffffff000000000fff00ffffffffffff00000000000fc0fcffffffffffc0fc000000000
  | 4, 9 => 0xfffff00e00660cfffff0007060ccffffffffff992ffffffff18cfffffffffff18c9923fffffff18c8000fffffff0001920fffffe3f838710
  | 4, 10 => 0xfffff00e7366d0fffff00e73660cfffff00e7360ccfffff00e730000fffff00e0066dcfffff0007066dcfffff0000066d0fffff000000000
  | 4, 11 => 0xfffff1c07c78effffff1c07c0000fffff1c00078e0fffff00000780ffffff000000000fffff00fffe6dffffff00e737ffffffff00e7366dc
  | 4, 12 => 0xfffffff0000000ffffffcffc7feffffffe0ff37fdffffffe0f807f0ffffffe0f800000fffffe00007f00fffff1ce7f7efffffff00e737edf
  | 4, 13 => 0xffffffffffff0ffffffffffff8efffffffffffe6dcffffffffff8000ffffffff807ffffffffff07c7ffffffffffe737ffcfffffff0007ff0
  | 4, 14 => 0xfffffffffffff0
  | _, _ => 0
def dictP2B : Nat → Nat → Nat
  | 0, 0 => 0x48084080100000480840801000004808408010000048000080000000214010210000000502100500000000294000500000000000000
  | 0, 1 => 0x6d4212a5000000686942a05000004c2b428450000025631225400000256312254000002542122500000048294080500000482940805
  | 0, 2 => 0x4920021401071049200000000500240480502100f0240480000000a00092400294000f0092400000000a000006d6b52a55000006d6b52a55
  | 0, 3 => 0x49b2400000550a2496c4c2b478ef2496c0000050aa618602563166dc618600000044880c30c4808419230c30c0000011220c30c000001122
  | 0, 4 => 0x6db6c6d6b57fff6db6c6d6b57fff6db6c480845dab6db6c0000055aa6db6c0000055aa6d2486d4217ff06d2480000055a049b24686947f0f
  | 0, 5 => 0x28a225e73225c028a200a52000c0c71d0018c9123005154818c8803005150018c8003024930094a800002403009028000000930004a8000
  | 0, 6 => 0x2db700bde800f02db700bde800f02db700bde800f02db700b5a800e02db70094a800a0249300bde800502d2400b94000f009b4002dc000f
  | 0, 7 => 0x14019120088020900030300380106ffff00bded5af6f6db00bded5a502db76dfffaa5f02db76dd6baa5a02db748bde880f02db748bde880f
  | 0, 8 => 0x900931706b8050b40d81706900f0b40481702100f0240d81406800e0a00c22567322d4a00c20506300d01c31d120089122140195a08c8821
  | 0, 9 => 0xb40db7f6ffaaf5b40db7a6deaaa5b40db3746b82f0b40db1706b80f0b40db1706b80f0b40db1706b80f0b40db1606a80e0b40db1204a80a0
  | 0, 10 => 0x18601ca18489011860182100810018601821008100b6dff17bff80ffb6d6c17bb500ffb64db1796b80f0fdbff1706bd5fad9bb71706bd55a
  | 0, 11 => 0xdb600a3d010710d9200a340107104b600a0d000700e30c225c6306d0c300225e332654c300221c0306101c6199210881201c70d821009122
  | 0, 12 => 0xdb603cebb6ad45db603a7d238750db603a3d038710db603a3d038710db603a3d038710db603a2d028700db60382902850092403a3d038210
  | 0, 13 => 0xfd248b742107f06f6d8b4d6807e0dbfb7a3fdf871fd9bb4a36dd071fdb693a3d4b8710fff6fa3d03d7bab6d6fa3d03d2badb603effb7af55
  | 0, 14 => 0x1c31cda08c19237d248da0005da01c208da000192010000da00008000c71cd818c192308704c818419030411c5808c1823ff6dbb7d6b87f0
  | 0, 15 => 0x1c71dda18c99231c71dda18c99231c71d9210891221c619da18c992118715da18c99031451dda18c982310411da18c88011c70cda1841923
  | 1, 0 => 0x1c71db7739b3761c71dfb58d9b331c71ddf1ad99731c71dda39c99271c71dda18c99231c71dda18c99231c71dda18c99231c71dda1089922
  | 1, 1 => 0x1e71fda98e99231c79fda1ce99237df7dda18cddab71c71da18ccc895d71dda18c9d233c75dda18c99a31cf3dda18c992b1c71dff7bdbb77
  | 1, 2 => 0xbc7dfdf1ef99f3a87c6cd1e719d37ffffdabdeddaf1efbfdabde992f1e69bdabde992512db7dabde880f12493dabde88051eaaadaa52192c
  | 1, 3 => 0x208e02567162dc208e00427060cc208e000040408800080042702044200400402060c00082000210600cdf71ffbd8f9f33c711e79c8f1e33
  | 1, 4 => 0x638e024e7066cc5783932e18e62c4382025e31665c4382020e10660c438200080044080200020e1022044100020400660038ee186370e1cc
  | 1, 5 => 0xe18602542166d8e10402563166d4e10402542166d0e10402542166d0e1040000004480c1000254216650a00402542162d080000254212250
  | 1, 6 => 0x80080256712254e18602563166dce1555255ade6d3e304225c2366d0e10c22546366d0edb6c2542177faed2482542177f0ed2482542177f0
  | 1, 7 => 0xe386025c2166d8e304025e3166d4c382025e31665c8200025e312254e18e02567166dce18e02546166d8e10c02567166d4a08e02567162dc
  | 1, 8 => 0xa20c225e7322d4828a225e73225c8208225e7322548208225e7322548208225c63225082082008420000e38e025e7166dce386025e3166dc
  | 1, 9 => 0xc38a225e73665cc308225e736654a28e225e7362dca28e225e7362dca20c225e7362d4828a225e73625c8e38e25e733376c308225e732654
  | 1, 10 => 0xe38e2008424488e38e225e7366dce38e225e7366dce30c225e7366d4e30c225e7366d4e30c225c6366d0e38e225e7366dcc38a225e73665c
  | 1, 11 => 0xe38e225e7366dce38e225e7366dce38e225e7366dce38e225c6366d8e38e225c6366d8e38e220e52668ce38e204a7264cce38e2488c64c89
  | 1, 12 => 0xe39e625e7366dee38e26def76edde38e225ef766dde38e225e7366dce38e225e7366dce38e225e7366dce38e225e7366dce38e225e7366dc
  | 1, 13 => 0xe38f325e7be6dcefbee25e7377feefbee25e7377feefaea25e7377fcebbe625e7377dee79ee25e7376feebae225e7367dce78ea25e7366fc
  | 1, 14 => 0xe3df725fffe6dfe3df725f7be6dee3cf325fffe6dd82db725fffa25f8249325fffa255e3de625ff766dfe39f625eff66dfe3ce325f73e6dc
  | 1, 15 => 0x92400000500a0000048294280500000480007800fbee3a7f73e7dcfbee3a7f73e7dcf78fb37e7be6fcf78fb37e7be6fceffff25ffff7ff
  | 2, 0 => 0x240481000050a0000005c0202840209e44c2f478cf909274b297f81f02db748bdef80f49b24482947d0f2496c4829478af0092448294780f
  | 2, 1 => 0x249ec5c2f478ef2496c5c2b478ef2496c5c2b478ef2496c5829478af248e85c27078ec2644b5c922f8e0240485c02078e0240481402070e0
  | 2, 2 => 0x249fc1004850aa249fc5c2fc78ef240d85c2fc78e5009b45c2fc784f208f05c2fc68cd492905c2fc2d45000905c2fc284500090100480000
  | 2, 3 => 0x249fc5c2fc78ef249fc5c2fc78ef249fc5c06878ea249fc5c2fc78ef249fc582dc78af249fc582dc78af249fc1427870ee249fc3144952ba
  | 2, 4 => 0x6dbfc5c2fc7def249fc7d6fd7aff249fc5d2fd78ff249fc5c2fc78ef249fc5c2fc78ef249fc5c2fc78ef249fc5c2fc78ef249fc5c2fc78ef
  | 2, 5 => 0x3cffdda1ccd9ab1c79dde3fcb9673c75dde1acf9e31cf3dda39cf92fb49ff5f2fff8ffb49ff5f2fff8ff26dff5cbfef8ef249ff5c2fef8ef
  | 2, 6 => 0x829a66def77a5fe38e26def76edd820826def72a55e19646d6b57edfe38e26de737edce10406d4217ed04392468e947e0f3cffdde3fcf9ef
  | 2, 7 => 0xe78ea7de737efce78ea35e7376fce50487d4217ef0e50483542176f0679fc7cefc7eef659fc7c6fc7eefe39e66def77edfe39e625e7376de
  | 2, 8 => 0xa69fe35e7b72fee38f27deff6edde38f235e7b66dc820927deff2a558209235e7b2254e59fc7d6fd7effe59fc3546976faa49fc7d6fd7aff
  | 2, 9 => 0xe84002a00e79fe7deff7effe79fe7deff7effe79fe5cafe7cefe79fe35e7b76fee79fe1084a54aaa69fe7deff7affa69fe5cafe78ef
  | 2, 10 => 0x49b24e86947f0f49b24e86947f0f49b24c82947d0f4ba20e8e107f0c49293e844aff0049200e84007f0049200a0400770049200800005500
  | 2, 11 => 0x4bf24e8f947f0f4b600e8f947f0502d24e8f947a0f43c20e8f946e0d26448e8f942aa502400e8f942a05024008090000004bb24e8e947f0f
  | 2, 12 => 0x4bf24e8d007f0a4bf24e8f947f0f4bf24c8b947d0f4bf24c8b947d0f4bf24a0f10770e4bf24a0d00770a4bf2485921555a4bf2480900550a
  | 2, 13 => 0x4bf24e9f957f1f4bf24e8f947f0f4bf24e8f947f0f4bf24e8f947f0f4bf24e8f947f0f4bf24e8f947f0f4bf24e8f947f0f4bf24e8f947f0f
  | 2, 14 => 0x1e71dfaf9cbb275d71dfa58cff23dbf27ebf97ff1fdbf27ebf97ff1f4bfb7e8fdeff0f4bf27e8f96ff0f6ff6ce8f947faf4bf24edfb57f5f
  | 2, 15 => 0xebae2ede737fdcebae2a5e7377dce9240ed4217fd0e9240a542177d06bfe4ecff47fcf6bf64ecfb47fcf5ff3dfaf9cff2f5ff3dda98cdd2b
  | 3, 0 => 0xcbfa6a5f73775ee3ce2edff76edde3ce2a5f7366dc82482edff72a5582482a5f732254ebf64edfb57fdfebf64a5d2177dacbf24edfb57f5f
  | 3, 1 => 0x6d248fc4207fe0ebfe6edff77fdfebfe6e8fd67f8febfe6edff77fdfebfe6a5f7377deebfe680942558acbfa6edff77f5fcbfa6e8fd67f0f
  | 3, 2 => 0x26dfcdcbfc78ef02490fcffc2a456ff6cfcfb47fef6ff6cfcfb47fef6ff6cf8f947faf6dbfcfc6fc7fef6dbfcfc6fc7fef6dbfcdc2fc7def
  | 3, 3 => 0xed248b542177f06fffcfcffc7fef6fffcf8fdc7faf6fffcdcbfc7def6fffc9094855aa4bfb4fcffc7f4f4bfb4f8fdc7f0f26dfcfcffc7aef
  | 3, 4 => 0xf1040b742166d090924ff4212a5a90000ff4212a5090000b7421225090000920000000efffefdfff7fffefffeb5f7b77feed248fd4217ff0
  | 3, 5 => 0xfd248b742177f0fd248da0005da0fd2489229455a5fd2489200055a0fd248ff4217ff0d9200ff4217f50b4048ff4217af0f1040ff4216ed0
  | 3, 6 => 0xfd248fa4007fa0fd248ff4217ff0fd248ff4217ff0fd248de0207de0fd248b742177f0fd248b742177f0fd248b742177f0fd248b742177f0
  | 3, 7 => 0xfd248ff4a57ff1fd248ff4217ff0fd248ff4217ff0fd248ff4217ff0fd248ff4217ff0fd248ff4217ff0fd248ff4217ff0fd248ff4217ff0
  | 3, 8 => 0xfd75dff5adfff3fd75dda18cdda3fd659ff5adfff19c71dff5adbb73ff64bffd23fff0fd2dbff46bfff0fdb6cff4217ffafd248ff6b57ff5
  | 3, 9 => 0xff2cab7e7377f4f38e2ffe736edcf38e2b7e7366dc92082ffe732a5492082b7e732254ffa68ffe317ffcfdae8ff6717ffcfda68ff6317ffc
  | 3, 10 => 0xfdb6cb763177fefd248ff6b57ff5ffaeaffe737ffcffaeaffc637ff8ffaeab7e7377fcffaea9284255a8ff2caffe737ff4ff2caffc637ff0
  | 3, 11 => 0xfd2d8ff4697ff0b49fcff6fd7affb49fcff6fd7affb49fcde2fc78ef90090ff6fd2a55fdb6cff6b57ffffdb6cff4217ffafdb6cff6b57fff
  | 3, 12 => 0xffbfeb7e7b77fefdbfcff6fd7ffffdbfcff4697ffafdbfcff6fd7ffffdbfcde2fc7deffdbfcb767977fefdbfc9204855aafd2d8ff6fd7ff5
  | 3, 13 => 0xfff6c9290055aaff648fffb57ff5ff648ffd217ff0dbf24fffb57f5fdbf24fffb57f5fdbf24faf947f0f92400fffb52a55ffbfeffeff7fff
  | 3, 14 => 0xffffcffffd7ffffffeeffff77ffffffeeb7f7377fefff6cfffb57ffffff6cffd217ffafff6cfffb57ffffff6cfaf947faffff6cb7f3177fe
  | 3, 15 => 0x92493fffffaa5592493fffffaa5592493debfea84592493b7f7ba25492493b7d6ba25092493da9ce8801924939294a8000924939294a8000
  | 4, 0 => 0x92db792bde800f92493fffffaa5592493fffffaa5592493fffffaa5592493fffffaa5592493ffd6baa5092493fffffaa5592493fafdeaa05
  | 4, 1 => 0x9e79fda9ce99239e79f9294a91229e69bfffffbb75db693fffffaf55db693b3d4b8710b64dbfffffaaf5b64db9796b80f092db7fffffaa5f
  | 4, 2 => 0xf34d3b7d6be6d0d3cb3fffffee5db2cf3fffffeadd9efbffffffbb7f9e79ffffffbb779e79ffffffbb779e79ffffffbb779e79fb7f7bb376
  | 4, 3 => 0x92db7ffffffa5f92db7ffffffa5f92db7dabdef80ff3cf3fffffeeddf3cf3fffffeeddf3cf3b7f7be6dcf3cf39294ac488f34d3fffffeed5
  | 4, 4 => 0xf7dffb7f7bf6feb6dffffffffaffb6dffffffffaffb6dffdebfef8efb6dffb7f7bf2feb6dff9294ad0aab64dbffffffaf5b64dbffffffaf5
  | 4, 5 => 0xdbfb7fafdeff0fdbfb7b7f7bf75edbfb7b7d6bf75adbfb79294ad50adb693fffffff55db693fffffff55db6939294ad500f7dffffffffeff
  | 4, 6 => 0xff6db9294ad5a0fffffffffffffffffff9294ad5aaff6dbffffffff5fbff7fffffffdffbff7b7f7bf7dedbfb7fffffff5fdbfb7fffffff5f
  | 4, 7 => 0xffefbffffffffdffefbb7f7bf7fcff6dbffffffff5ff6dbffffffff5ff6dbffffffff5ff6dbffd6bfff0ff6dbb7f7bf7f4ff6dbb7d6bf7f0
  | 4, 8 => 0xfffff9796bd5fafffff92bded5affffff9294ad5aafffff9294ad5aafffffffffffffffffff9294ad5aafffffffffffffffffff9294ad5aa
  | 4, 9 => 0xfffffb2f5af7aefffff96b7af5eefffffdabdeddaffffffda9ceddabfffffda9ceddabfffffda9ceddabfffffda94addaafffffb3d4bd7ba
  | 4, 10 => 0xfffffb7f7bf7fefffffb7f7bf7fefffffb7f7bf7fefffffb7f7bf7fefffffb7f7bf7fefffffb7f7bf7fefffffb7d6bf7fafffffb7d6bf7fa
  | 4, 11 => 0xfffffdebfefdeffffffdebfefdeffffffde96afdeafffffdabdefdaffffffdabdefdaffffffb7ffff7fffffffb7f7bf7fefffffb7f7bf7fe
  | 4, 12 => 0xfffffffd6bfffaffffffeffeffefffffffffffffffffffffafdeffafffffffafdeffafffffffad4affaaffffffffffffffffffffffffffff
  | 4, 13 => 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7bfffefffffffd6bfffa
  | 4, 14 => 0xffffffffffffff
  | _, _ => 0
def p1At (i : Nat) : Nat := fld (dictP1B (i / 128) (i / 8 % 16)) 56 (i % 8)
def p2At (i : Nat) : Nat := fld (dictP2B (i / 128) (i / 8 % 16)) 56 (i % 8)
def wireDAt (i : Nat) : Nat × Nat × Nat :=
  if i < 625 then (wireAt i, p1At i, p2At i) else (0, 0, 0)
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
private theorem wcheck_624 : ∀ i, 624 ≤ i → i < 625 → wireDOK i = true := span_ok (by decide +kernel : span wireDOK 1 624 = true)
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
private theorem wjoin_576_625 : ∀ i, 576 ≤ i → i < 625 → wireDOK i = true := range_split wjoin_576_624 wcheck_624
private theorem wjoin_0_192 : ∀ i, 0 ≤ i → i < 192 → wireDOK i = true := range_split wjoin_0_96 wjoin_96_192
private theorem wjoin_192_384 : ∀ i, 192 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_192_288 wjoin_288_384
private theorem wjoin_384_576 : ∀ i, 384 ≤ i → i < 576 → wireDOK i = true := range_split wjoin_384_480 wjoin_480_576
private theorem wjoin_0_384 : ∀ i, 0 ≤ i → i < 384 → wireDOK i = true := range_split wjoin_0_192 wjoin_192_384
private theorem wjoin_384_625 : ∀ i, 384 ≤ i → i < 625 → wireDOK i = true := range_split wjoin_384_576 wjoin_576_625
private theorem wjoin_0_625 : ∀ i, 0 ≤ i → i < 625 → wireDOK i = true := range_split wjoin_0_384 wjoin_384_625
theorem projBit_zero (rs : List Nat) : projBit rs 0 = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [projBit, List.foldr_cons, Nat.zero_testBit, Bool.false_eq_true, ite_false] at ih ⊢; rw [ih]; rfl
theorem wireDAt_eq (i : Nat) :
    wireDAt i = (let w := if i < 625 then wireAt i else 0; (w, projBit r1sG w, projBit r2sG w)) := by
  unfold wireDAt
  split
  · next hi =>
    have h := wjoin_0_625 i (Nat.zero_le i) (by omega)
    simp only [wireDOK, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.1, h.2]
  · simp [projBit_zero]
def wireSAt (i : Nat) : Nat := if i < 625 then wireAt i else 0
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
private theorem z4_c0 : span (Z 4) 4 0 = true := by decide +kernel
private theorem z4_b0 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := span_ok z4_c0
private theorem z4 : ∀ i, 0 ≤ i → i < 4 → Z 4 i = true := z4_b0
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
private theorem z5_c5 : span (Z 5) 22 160 = true := by decide +kernel
private theorem z5_b5 : ∀ i, 160 ≤ i → i < 182 → Z 5 i = true := span_ok z5_c5
private theorem z5_m0_0 : ∀ i, 0 ≤ i → i < 64 → Z 5 i = true := range_split z5_b0 z5_b1
private theorem z5_m0_1 : ∀ i, 64 ≤ i → i < 128 → Z 5 i = true := range_split z5_b2 z5_b3
private theorem z5_m0_2 : ∀ i, 128 ≤ i → i < 182 → Z 5 i = true := range_split z5_b4 z5_b5
private theorem z5_m1_0 : ∀ i, 0 ≤ i → i < 128 → Z 5 i = true := range_split z5_m0_0 z5_m0_1
private theorem z5_m2_0 : ∀ i, 0 ≤ i → i < 182 → Z 5 i = true := range_split z5_m1_0 z5_m0_2
private theorem z5 : ∀ i, 0 ≤ i → i < 182 → Z 5 i = true := z5_m2_0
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
private theorem z6_c38 : span (Z 6) 8 1216 = true := by decide +kernel
private theorem z6_b38 : ∀ i, 1216 ≤ i → i < 1224 → Z 6 i = true := span_ok z6_c38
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
private theorem z6_m1_9 : ∀ i, 1152 ≤ i → i < 1224 → Z 6 i = true := range_split z6_m0_18 z6_b38
private theorem z6_m2_0 : ∀ i, 0 ≤ i → i < 256 → Z 6 i = true := range_split z6_m1_0 z6_m1_1
private theorem z6_m2_1 : ∀ i, 256 ≤ i → i < 512 → Z 6 i = true := range_split z6_m1_2 z6_m1_3
private theorem z6_m2_2 : ∀ i, 512 ≤ i → i < 768 → Z 6 i = true := range_split z6_m1_4 z6_m1_5
private theorem z6_m2_3 : ∀ i, 768 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m1_6 z6_m1_7
private theorem z6_m2_4 : ∀ i, 1024 ≤ i → i < 1224 → Z 6 i = true := range_split z6_m1_8 z6_m1_9
private theorem z6_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 6 i = true := range_split z6_m2_0 z6_m2_1
private theorem z6_m3_1 : ∀ i, 512 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m2_2 z6_m2_3
private theorem z6_m4_0 : ∀ i, 0 ≤ i → i < 1024 → Z 6 i = true := range_split z6_m3_0 z6_m3_1
private theorem z6_m5_0 : ∀ i, 0 ≤ i → i < 1224 → Z 6 i = true := range_split z6_m4_0 z6_m2_4
private theorem z6 : ∀ i, 0 ≤ i → i < 1224 → Z 6 i = true := z6_m5_0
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
private theorem z7_c28 : span (Z 7) 12 896 = true := by decide +kernel
private theorem z7_b28 : ∀ i, 896 ≤ i → i < 908 → Z 7 i = true := span_ok z7_c28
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
private theorem z7_m2_3 : ∀ i, 768 ≤ i → i < 908 → Z 7 i = true := range_split z7_m1_6 z7_b28
private theorem z7_m3_0 : ∀ i, 0 ≤ i → i < 512 → Z 7 i = true := range_split z7_m2_0 z7_m2_1
private theorem z7_m3_1 : ∀ i, 512 ≤ i → i < 908 → Z 7 i = true := range_split z7_m2_2 z7_m2_3
private theorem z7_m4_0 : ∀ i, 0 ≤ i → i < 908 → Z 7 i = true := range_split z7_m3_0 z7_m3_1
private theorem z7 : ∀ i, 0 ≤ i → i < 908 → Z 7 i = true := z7_m4_0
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

theorem hT6 : ∀ r : Fin 64, goal_63.testBit r.val = (18446740504235212800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex (pt6 r.val)) := by decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446740504235212800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t :=
  lower_to_circuit6 (fun x : Fin 6 → Bool => (18446740504235212800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) goal_63 10 hT6 (by unfold IsConst; decide) low_full

end Six

namespace Seven
open PEqualNP.MetaComplexity PEqualNP.CircuitLowerBounds
def seven : Circuit := ⟨[⟨.or, [1, 2]⟩, ⟨.and, [3, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [8, 10]⟩, ⟨.and, [5, 11]⟩, ⟨.and, [0, 3]⟩, ⟨.or, [9, 13]⟩, ⟨.and, [4, 14]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [6, 16]⟩], 17⟩
set_option maxHeartbeats 0 in
theorem upper : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282301075758857651006484486343884800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 :=
  ⟨seven, by simp [seven, FanInTwo], by decide, by decide +kernel⟩
def σ : Fin 7 → Fin 7 := ![0, 1, 2, 3, 4, 5, 6]
def renamed (x : Fin 7 → Bool) := (fun x : Fin 7 → Bool => (340282301075758857651006484486343884800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (x ∘ σ)
theorem lower (t : ℕ) (h : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282301075758857651006484486343884800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let u := t - 1
  have hu : HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282301075758857651006484486343884800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) := by
    obtain ⟨c, hf, hs, he⟩ := h
    exact ⟨c, hf, by dsimp [u]; omega, he⟩
  have hp := PEqualNP.Outside.V_meta_112706__k11.GateElim.PermInputs.relabel_size σ (fun x : Fin 7 → Bool => (340282301075758857651006484486343884800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) (u+1) hu
  have dep : ∃ x : Fin 7 → Bool, renamed (Function.update x (Fin.last 6) (!x (Fin.last 6))) ≠ renamed x :=
    ⟨fun i => (22 : ℕ).testBit i.val, by decide +kernel⟩
  have nc : ∃ y y' : Fin 6 → Bool, renamed (Fin.snoc y true) ≠ renamed (Fin.snoc y' true) :=
    ⟨fun i => (22 : ℕ).testBit i.val, fun i => (0 : ℕ).testBit i.val, by decide +kernel⟩
  have hr := PEqualNP.Outside.V_meta_112706__k11.GateElim.gate_elim 6 renamed true u dep nc hp
  have heq : (fun y : Fin 6 → Bool => renamed (Fin.snoc y true)) = (fun x : Fin 6 → Bool => (18446740504235212800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) := by
    funext y
    exact (by decide +kernel : ∀ z : Fin 6 → Bool, renamed (Fin.snoc z true) = (fun x : Fin 6 → Bool => (18446740504235212800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) z) y
  rw [heq] at hr
  have hh := PEqualNP.Outside.V_meta_112706__k11.Six.lower u hr
  dsimp [u] at hh
  omega
end Seven
end PEqualNP.Outside.V_meta_112706__k11

theorem PEqualNP.Outside.V_meta_112706__k11 :
  PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282301075758857651006484486343884800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282301075758857651006484486343884800 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_112706__k11.Seven.upper, PEqualNP.Outside.V_meta_112706__k11.Seven.lower⟩
