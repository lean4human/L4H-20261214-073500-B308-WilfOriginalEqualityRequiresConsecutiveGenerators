import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let S : AddSubmonoid ℕ :=
    { carrier := {x | x = 0 ∨ x = 2 ∨ 4 ≤ x}
      zero_mem' := Or.inl rfl
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at *
        omega }
  have mem (x : ℕ) : x ∈ S ↔ x = 0 ∨ x = 2 ∨ 4 ≤ x := Iff.rfl
  have c : IsLeast {d : ℕ | ∀ n : ℕ, d ≤ n → n ∈ S} 4 := by
    refine ⟨fun n hn => (mem n).mpr (by omega), ?_⟩
    intro d hd
    by_contra! hlt
    have := (mem 3).mp (hd 3 (by omega))
    omega
  have gens : {n : ℕ | 0 < n ∧ n ∈ S ∧
      ¬ ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ∈ S ∧ b ∈ S ∧ n = a + b} =
      ({2,5} : Set ℕ) := by
    ext n
    simp only [Set.mem_ofPred_eq, mem, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hp,hm,hi⟩
      by_contra hne
      exact hi ⟨2,n-2,by omega,by omega,by omega,by omega,by omega⟩
    · intro hn
      refine ⟨by omega, by omega, ?_⟩
      rintro ⟨a,b,ha,hb,ma,mb,e⟩
      omega
  have gaps : {n : ℕ | n < 4 ∧ n ∉ S} = ({1,3} : Set ℕ) := by
    ext n
    simp [mem]
    omega
  have e := h S 4 (by decide) c
  dsimp only at e
  rw [gens,gaps,Set.ncard_pair (by decide : (2 : ℕ) ≠ 5),
    Set.ncard_pair (by decide : (1 : ℕ) ≠ 3)] at e
  have z := e (by decide) (by decide)
  have hz : 5 ∈ ({2,5} : Set ℕ) := by simp
  rw [z] at hz
  exact (by decide : ¬ (2 ≤ 5 ∧ 5 < 2 * 2)) hz
