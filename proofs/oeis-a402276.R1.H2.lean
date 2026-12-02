import OMAReductions.R_oeis_a402276_R1

/-! Inserting primes into a bounded-gap chain preserves the gap bound.
Credit: @acse-bq23. -/

private theorem next_le {i q : ℕ} (hq : q.Prime) (h : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q :=
  le_of_not_gt fun hq' => h.not_ge (Nat.le_nth_of_lt_nth_succ hq' hq)

theorem OMA.solution : OMA.R_oeis_a402276_R1.H2 := by
  intro k d p prime step
  let i := Nat.count Nat.Prime (p 0)
  have first : Nat.nth Nat.Prime i = p 0 := Nat.nth_count (prime 0 (Nat.zero_le _))
  refine ⟨i, first, ?_⟩
  -- Between two chain entries the right endpoint is already a suitable witness.
  have cover (m : ℕ) (hm : m ≤ k) (x : ℕ) (hx : p 0 ≤ x) (ht : x < p m) :
      ∃ q, Nat.Prime q ∧ x < q ∧ q ≤ x + d := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases h : x < p m
      · exact ih (by omega) h
      · exact ⟨p (m + 1), prime _ hm, ht,
          (step m (by omega)).2.trans (Nat.add_le_add_right (Nat.le_of_not_gt h) d)⟩
  have below (j : ℕ) (hj : j ≤ k) : Nat.nth Nat.Prime (i + j) ≤ p j := by
    induction j with
    | zero => simpa using first.le
    | succ j ih =>
      exact next_le (prime _ hj) ((ih (by omega)).trans_lt (step j (by omega)).1)
  intro j hj
  have start : p 0 ≤ Nat.nth Nat.Prime (i + j) := by
    rw [← first]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  obtain ⟨q, hq, hx, bound⟩ := cover (j + 1) hj _ start
    ((below j hj.le).trans_lt (step j hj).1)
  exact (next_le hq hx).trans bound
