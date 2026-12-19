import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

noncomputable def inclusion (f : α ↪ β) : Matrix β α ℂ := fun i j =>
  if i = f j then 1 else 0

omit [Fintype α] in
theorem inclusion_gram (f : α ↪ β) :
    (inclusion f)ᴴ * inclusion f = 1 := by
  classical
  ext i j
  simp only [mul_apply, conjTranspose_apply, inclusion, apply_ite,
    star_one, star_zero, Matrix.one_apply]
  simp [Finset.sum_ite_eq', f.injective.eq_iff, eq_comm]

theorem inclusion_norm (f : α ↪ β) [Nonempty α] : ‖inclusion f‖ = 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (inclusion f)
  rw [inclusion_gram f, norm_one] at h
  nlinarith [norm_nonneg (inclusion f)]

omit [Fintype α] [DecidableEq α] in
theorem submatrix_eq_compression (A : Matrix β β ℂ) (f : α ↪ β) :
    A.submatrix f f = (inclusion f)ᴴ * A * inclusion f := by
  classical
  ext i j
  simp only [mul_apply, conjTranspose_apply, inclusion, apply_ite, star_one, star_zero]
  simp [ite_mul, Finset.sum_ite_eq', Matrix.submatrix_apply]

theorem submatrix_norm_le (A : Matrix β β ℂ) (f : α ↪ β) [Nonempty α] :
    ‖A.submatrix f f‖ ≤ ‖A‖ := by
  rw [submatrix_eq_compression]
  calc
    _ ≤ ‖(inclusion f)ᴴ * A‖ * ‖inclusion f‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖(inclusion f)ᴴ‖ * ‖A‖) * ‖inclusion f‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, inclusion_norm, one_mul, mul_one]

end ZhangLiRankTwo
