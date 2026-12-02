import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_7246 : (¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 13 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2646334678 : Nat) + (133012803 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)))) := by
  intro hc
  dsimp only at hc
  obtain ⟨cover, hcard, h⟩ := hc
  have key : ∀ (n : Nat) (P : Fin n → Fin 6 → Bool) (Q : Fin n → Fin n → Fin 6 → Bool),
      (∀ j, Nat.testBit ((2646334678 : Nat) + (133012803 : Nat) * 4294967296) (∑ i : Fin 6, if P j i then 2 ^ (i : Nat) else 0) = true) →
      (∀ j k, j ≠ k → Nat.testBit ((2646334678 : Nat) + (133012803 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = false ∧
        ∀ i, P j i = P k i → Q j k i = P j i) →
      n ≤ cover.card := by
    intro n P Q hP hQ
    have hin : ∀ j, ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if P j i then 1 else 0) :=
      fun j => (h (P j)).1 (hP j)
    choose f hf hfx using hin
    have hinj : Function.Injective f := by
      intro j k hjk
      by_contra hne
      obtain ⟨hQf, hQa⟩ := hQ j k hne
      have hT : Nat.testBit ((2646334678 : Nat) + (133012803 : Nat) * 4294967296) (∑ i : Fin 6, if Q j k i then 2 ^ (i : Nat) else 0) = true := by
        refine (h (Q j k)).2 ⟨f j, hf j, fun i => ?_⟩
        have e1 := hfx j i
        have e2 := hfx k i
        rw [← hjk] at e2
        by_cases hpq : P j i = P k i
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · right
            rw [hQa i hpq]
            exact e1
        · rcases e1 with e1 | e1
          · exact Or.inl e1
          · rcases e2 with e2 | e2
            · exact Or.inl e2
            · exfalso
              rw [e1] at e2
              revert hpq e2
              generalize P j i = a
              generalize P k i = b
              cases a <;> cases b <;> decide
      rw [hQf] at hT
      exact Bool.false_ne_true hT
    have hg : Function.Injective (fun j => (⟨f j, hf j⟩ : cover)) :=
      fun j k e => hinj (congrArg Subtype.val e)
    have hle := Fintype.card_le_of_injective _ hg
    simpa [Fintype.card_coe, Fintype.card_fin] using hle
  have hn := key 14 (fun j i => Nat.testBit (([42, 24, 27, 17, 50, 7, 4, 53, 47, 2, 44, 38, 32, 57] : List Nat).getD j.val 0) i)
    (fun j k i => Nat.testBit (([0, 8, 59, 59, 34, 46, 46, 63, 46, 34, 46, 46, 34, 59, 8, 0, 25, 25, 18, 30, 8, 61, 63, 18, 60, 62, 8, 25, 59, 25, 0, 25, 59, 3, 30, 63, 63, 18, 63, 63, 59, 59, 59, 25, 25, 0, 49, 5, 5, 49, 63, 18, 61, 52, 49, 49, 34, 18, 59, 49, 0, 39, 52, 52, 63, 34, 62, 34, 34, 59, 46, 30, 3, 5, 39, 0, 5, 39, 39, 3, 46, 39, 39, 63, 46, 8, 30, 5, 52, 5, 0, 52, 46, 0, 36, 36, 36, 61, 63, 61, 63, 49, 52, 39, 52, 0, 63, 52, 61, 52, 52, 61, 46, 63, 63, 63, 63, 39, 46, 63, 0, 46, 46, 46, 46, 63, 34, 18, 18, 18, 34, 3, 0, 52, 46, 0, 46, 34, 34, 59, 46, 60, 63, 61, 62, 46, 36, 61, 46, 46, 0, 46, 36, 61, 46, 62, 63, 52, 34, 39, 36, 52, 46, 34, 46, 0, 36, 63, 34, 8, 59, 49, 34, 39, 36, 52, 46, 34, 36, 36, 0, 49, 59, 25, 59, 49, 59, 63, 61, 61, 63, 59, 61, 63, 49, 0] : List Nat).getD (j.val * 14 + k.val) 0) i)
    (by decide +kernel) (by decide +kernel)
  omega
