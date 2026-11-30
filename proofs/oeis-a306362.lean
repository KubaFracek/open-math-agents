import OMAStatements.S_oeis_a306362

open OMA.S_oeis_a306362 in
theorem OMA.solution : type_of% @OMA.S_oeis_a306362.main := by
  intro n hp h3 h
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [b, show (-1 : ℤ) ^ (2 * k) = 1 by simp [pow_mul]] at h
    obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 5 ∧ k = 5 * q + r :=
      ⟨k / 5, k % 5, Nat.mod_lt _ (by omega), (Nat.div_add_mod k 5).symm⟩
    push_cast at h
    interval_cases r <;> ring_nf at h <;> omega
  · have e : b (2 * k + 1) = (2 * k + 1) * (4 * k + 3) := by
      rw [b, show (-1 : ℤ) ^ (2 * k + 1) = -1 by simp [pow_succ, pow_mul]]
      push_cast
      ring_nf
      omega
    rw [e, prime_mul_iff, Int.isUnit_iff, Int.isUnit_iff] at hp
    rcases hp with ⟨-, h1 | h1⟩ | ⟨h1 | h1, -⟩ <;> try omega
    obtain rfl : k = 0 := by omega
    exact h3 (by decide)
