import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem real_part_norm_le (A : Matrix ι ι ℂ) :
    ‖A.map Complex.re‖ ≤ ‖A‖ := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun i => (x i : ℂ))
  have hy : ‖y‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [y]
  have hxy : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (A.map Complex.re) x‖ ≤
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM]
    apply Finset.sum_le_sum
    intro i _
    have hentry : (A.map Complex.re *ᵥ x) i = ((A *ᵥ y) i).re := by
      simp [Matrix.mulVec, dotProduct, y, Complex.mul_re]
    rw [hentry]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using Complex.abs_re_le_norm ((A *ᵥ y) i)) 2
  calc
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A y‖ := hxy
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ = _ := by rw [hy, Matrix.l2_opNorm_toEuclideanCLM]

end ZhangLiRankTwo
