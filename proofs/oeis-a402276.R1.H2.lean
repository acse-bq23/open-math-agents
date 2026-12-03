import OMAReductions.R_oeis_a402276_R1

/-! Credit: @acse-bq23. -/

open Nat

theorem OMA.solution : OMA.R_oeis_a402276_R1.H2 := by
  intro k d p prime step
  let q := nth Nat.Prime
  obtain ⟨i, hi⟩ := subset_range_nth (p := Nat.Prime) (prime 0 (zero_le _))
  have mono : StrictMono q := nth_strictMono infinite_setOfPred_prime
  refine ⟨i, hi, ?_⟩
  intro j hj
  by_contra! gap
  change q _ + d < q _ at gap
  -- A gap wider than d traps every chain entry below its upper endpoint.
  have bounds (m) (hm : m ≤ k) : q (i + m) ≤ p m ∧ p m ≤ q (i + j) := by
    induction m with
    | zero =>
      change q i ≤ p 0 ∧ p 0 ≤ _
      rw [← hi]
      exact ⟨le_rfl, mono.monotone (by omega)⟩
    | succ m ih =>
      obtain ⟨lo, up⟩ := ih (by omega)
      obtain ⟨inc, size⟩ := step m (by omega)
      have cut (n) : p (m + 1) < q (n + 1) → p (m + 1) ≤ q n :=
        (le_nth_of_lt_nth_succ · (prime _ hm))
      grind [cut (i + m), cut (i + j)]
  obtain ⟨lo, up⟩ := bounds (j + 1) hj
  exact (mono (lt_succ_self _)).not_ge (lo.trans up)
