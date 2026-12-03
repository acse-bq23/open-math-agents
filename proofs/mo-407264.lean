import OMAStatements.S_mo_407264

/-! Credit: @acse-bq23. -/

open OMA.S_mo_407264

theorem OMA.solution : type_of% @OMA.S_mo_407264.main := by
  intro h l
  apply Set.Subset.antisymm <;> rintro _ ⟨z, rfl⟩ <;>
    exact ⟨-z, by simp [objective, pow_two]⟩
