import OMAStatements.S_mo_407264

/-! Credit: @acse-bq23. -/

open OMA.S_mo_407264

private theorem objective_neg_neg (h : ℝ → ℝ) (l : ℝ) (z : ℂ) :
    objective h (-l) (-z) = objective h l z := by
  simp [objective, pow_two]

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  apply Set.Subset.antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨-z, by simpa using objective_neg_neg h (-l) z⟩
  · rintro _ ⟨z, rfl⟩
    exact ⟨-z, objective_neg_neg h l z⟩
