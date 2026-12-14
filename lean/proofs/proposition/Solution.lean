import Target

private def wilfCounterexample : AddSubmonoid ℕ where
  carrier := {n | n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    change a = 0 ∨ a = 3 ∨ a = 4 ∨ 6 ≤ a at ha
    change b = 0 ∨ b = 3 ∨ b = 4 ∨ 6 ≤ b at hb
    change a + b = 0 ∨ a + b = 3 ∨ a + b = 4 ∨ 6 ≤ a + b
    omega

private theorem wilfConductor :
    IsLeast {d : ℕ | ∀ n : ℕ, d ≤ n → n ∈ wilfCounterexample} 6 := by
  constructor
  · intro n hn
    change n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n
    omega
  · intro d hd
    change ∀ n : ℕ, d ≤ n → n ∈ wilfCounterexample at hd
    by_contra h
    have h5 := hd 5 (by omega)
    change (5 : ℕ) = 0 ∨ 5 = 3 ∨ 5 = 4 ∨ 6 ≤ 5 at h5
    omega

private theorem wilfGenerators :
    {n : ℕ | 0 < n ∧ n ∈ wilfCounterexample ∧
        ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ wilfCounterexample ∧
          b ∈ wilfCounterexample ∧ n = a + b} = {3, 4} := by
  ext n
  change (0 < n ∧ n ∈ wilfCounterexample ∧
    ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ wilfCounterexample ∧
      b ∈ wilfCounterexample ∧ n = a + b) ↔ n ∈ ({3, 4} : Set ℕ)
  constructor
  · rintro ⟨hn, hs, hnd⟩
    change n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n at hs
    rcases hs with h | h | h | h
    · omega
    · simp [h]
    · simp [h]
    · have h3 : (3 : ℕ) ∈ wilfCounterexample := by
        change (3 : ℕ) = 0 ∨ 3 = 3 ∨ 3 = 4 ∨ 6 ≤ 3
        omega
      by_cases h8 : n = 8
      · have h4 : (4 : ℕ) ∈ wilfCounterexample := by
          change (4 : ℕ) = 0 ∨ 4 = 3 ∨ 4 = 4 ∨ 6 ≤ 4
          omega
        exact False.elim (hnd ⟨4, 4, by omega, by omega, h4, h4, by omega⟩)
      · have hn3 : n - 3 ∈ wilfCounterexample := by
          change n - 3 = 0 ∨ n - 3 = 3 ∨ n - 3 = 4 ∨ 6 ≤ n - 3
          omega
        exact False.elim (hnd ⟨3, n - 3, by omega, by omega, h3, hn3, by omega⟩)
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h
    · subst n
      refine ⟨by omega, ?_, ?_⟩
      · change (3 : ℕ) = 0 ∨ 3 = 3 ∨ 3 = 4 ∨ 6 ≤ 3
        omega
      · rintro ⟨a, b, ha, hb, haS, hbS, hab⟩
        change a = 0 ∨ a = 3 ∨ a = 4 ∨ 6 ≤ a at haS
        change b = 0 ∨ b = 3 ∨ b = 4 ∨ 6 ≤ b at hbS
        omega
    · subst n
      refine ⟨by omega, ?_, ?_⟩
      · change (4 : ℕ) = 0 ∨ 4 = 3 ∨ 4 = 4 ∨ 6 ≤ 4
        omega
      · rintro ⟨a, b, ha, hb, haS, hbS, hab⟩
        change a = 0 ∨ a = 3 ∨ a = 4 ∨ 6 ≤ a at haS
        change b = 0 ∨ b = 3 ∨ b = 4 ∨ 6 ≤ b at hbS
        omega

private theorem wilfGaps :
    ({n : ℕ | n < 6 ∧ n ∉ wilfCounterexample} : Set ℕ) = {1, 2, 5} := by
  ext n
  change (n < 6 ∧ n ∉ wilfCounterexample) ↔ n ∈ ({1, 2, 5} : Set ℕ)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  change (n < 6 ∧ ¬(n = 0 ∨ n = 3 ∨ n = 4 ∨ 6 ≤ n)) ↔
    n = 1 ∨ n = 2 ∨ n = 5
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro H
  let generators : Set ℕ :=
    {n : ℕ | 0 < n ∧ n ∈ wilfCounterexample ∧
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ wilfCounterexample ∧
        b ∈ wilfCounterexample ∧ n = a + b}
  have hgen : generators = {3, 4} := wilfGenerators
  have hcard : generators.ncard = 2 := by
    rw [hgen]
    norm_num
  have hgapcard : ({n : ℕ | n < 6 ∧ n ∉ wilfCounterexample} : Set ℕ).ncard = 3 := by
    rw [wilfGaps]
    norm_num
  have h := H wilfCounterexample 6 (by omega) wilfConductor
  change 0 < generators.ncard →
    generators.ncard * ({n : ℕ | n < 6 ∧ n ∉ wilfCounterexample} : Set ℕ).ncard =
      (generators.ncard - 1) * 6 →
    generators = {n : ℕ | generators.ncard ≤ n ∧ n < 2 * generators.ncard} at h
  have heq := h (by omega) (by rw [hcard, hgapcard])
  have htwo : (2 : ℕ) ∈ generators := by
    rw [heq, hcard]
    simp
  rw [hgen] at htwo
  norm_num at htwo
