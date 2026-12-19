import RealNorm

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complexify_norm (A : Matrix ι ι ℝ) : ‖A.map Complex.ofReal‖ = ‖A‖ := by
  apply le_antisymm
  · rw [← Matrix.l2_opNorm_toEuclideanCLM]
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (x i).re)
    let z : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => (x i).im)
    let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A
    let C := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal)
    have hx : ‖x‖^2 = ‖y‖^2 + ‖z‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, y,z,
        ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hy : ‖C x‖^2 = ‖T y‖^2 + ‖T z‖^2 := by
      simp only [EuclideanSpace.norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Real.norm_eq_abs,
        sq_abs, T,C, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Matrix.mulVec, dotProduct, y,z, Complex.mul_re, Complex.mul_im, pow_two]
    change ‖C x‖ ≤ ‖A‖ * ‖x‖
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [hy,mul_pow,hx,mul_add]
    have hRy : ‖T y‖ ≤ ‖A‖ * ‖y‖ := by
      simpa [T, Matrix.l2_opNorm_toEuclideanCLM] using T.le_opNorm y
    have hRz : ‖T z‖ ≤ ‖A‖ * ‖z‖ := by
      simpa [T, Matrix.l2_opNorm_toEuclideanCLM] using T.le_opNorm z
    rw [← mul_pow, ← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hRy 2)
      (pow_le_pow_left₀ (norm_nonneg _) hRz 2)
  · have h := real_part_norm_le (A.map Complex.ofReal)
    simpa [Matrix.map_map, Function.comp_def] using h

end ZhangLiRankTwo
