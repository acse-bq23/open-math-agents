import OMAReductions.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1

/-! Credit: @acse-bq23. -/

open Set Metric

private abbrev E := EuclideanSpace ℝ (Fin 4)
private abbrev S := ↥(sphere (0 : E) 1)
private abbrev Poly4 := Fin 4 → MvPolynomial (Fin 4) ℚ

private noncomputable def evalMap (P : Poly4) (x : S) : E :=
  WithLp.toLp 2 (fun i => MvPolynomial.aeval x.val.ofLp (P i))

private theorem sphere_coordinates (x : E) :
    x ∈ sphere (0 : E) 1 ↔ ∑ i, (x i)^2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  have eq := EuclideanSpace.norm_sq_eq x
  simp only [Real.norm_eq_abs, sq_abs] at eq
  constructor <;> intro h <;> nlinarith [norm_nonneg x]

private theorem chord_sq (x y : E) :
    dist x y ^ 2 = ∑ i, (x i - y i)^2 := by
  simpa [Real.dist_eq, sq_abs] using EuclideanSpace.dist_sq_eq x y

private theorem chord_bound (x y u v : E) (N : ℕ) :
    dist x y ≤ (N : ℝ) * dist u v ↔
      ∑ i, (x i - y i)^2 ≤ (N : ℝ)^2 * ∑ i, (u i - v i)^2 := by
  rw [← chord_sq x y, ← chord_sq u v, ← mul_pow]
  exact (sq_le_sq₀ dist_nonneg (mul_nonneg (Nat.cast_nonneg _) dist_nonneg)).symm

private theorem chain_path {α : Type*} {R : α → α → Prop} {m : ℕ}
    (C : Fin (m+1) → α) (step : ∀ i : Fin m, R (C i.castSucc) (C i.succ)) :
    Relation.ReflTransGen R (C 0) (C (Fin.last m)) := by
  have reach (j : Fin (m+1)) : Relation.ReflTransGen R (C 0) (C j) := by
    induction j using Fin.induction with
    | zero => exact .refl
    | succ i ih => exact ih.tail (step i)
  exact reach _

theorem OMA.solution :
    OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1.H1 := by
  dsimp only [OMA.R_opg_smooth_4_dimensional_schoenflies_problem_R1_H2_R1.H1]
  intro chain P hP
  obtain ⟨N, bound⟩ := hP
  obtain ⟨m, C, last, maps, onto, steps⟩ := chain P ⟨N+1, by omega, by
    intro x y hx hy
    let X : S := ⟨WithLp.toLp 2 x, (sphere_coordinates _).2 hx⟩
    let Y : S := ⟨WithLp.toLp 2 y, (sphere_coordinates _).2 hy⟩
    apply (chord_bound X.val Y.val (evalMap P X) (evalMap P Y) (N+1)).1
    exact (bound X Y).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast Nat.le_succ N) dist_nonneg)⟩
  refine ⟨C 0, ?_, ?_⟩
  · change Set.range (evalMap (C 0)) = sphere (0 : E) 1
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact (sphere_coordinates _).2 (maps x.val.ofLp ((sphere_coordinates _).1 x.property))
    · intro y hy
      obtain ⟨x, hx, eq⟩ := onto y.ofLp ((sphere_coordinates _).1 hy)
      refine ⟨⟨WithLp.toLp 2 x, (sphere_coordinates _).2 hx⟩, ?_⟩
      exact (WithLp.equiv 2 (Fin 4 → ℝ)).injective (funext eq)
  · rw [← last]
    apply chain_path C
    intro i
    obtain ⟨K, hK⟩ := steps i
    refine ⟨K, ?_⟩
    intro t ht x y
    apply (chord_bound _ _ _ _ K).2
    have h := hK t ht x.val.ofLp y.val.ofLp
      ((sphere_coordinates _).1 x.property) ((sphere_coordinates _).1 y.property)
    have blend (a b : ℝ) : (1 - t) * a + t * b = a + t * (b - a) := by ring
    simp_rw [blend] at h
    exact h
