import Compression
import Mathlib.LinearAlgebra.Matrix.Permutation

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

theorem norm_entry_le (A : Matrix α α ℂ) (i j : α) : ‖A i j‖ ≤ ‖A‖ := by
  let x : EuclideanSpace ℂ α := WithLp.toLp 2 (Pi.single j 1)
  let T := Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) A
  have hx : ‖x‖ = 1 := by simp [x]
  have he : (T x) i = A i j := by
    simp [T,x]
  calc
    _ = ‖(T x) i‖ := by rw [he]
    _ ≤ ‖T x‖ := PiLp.norm_apply_le _ _
    _ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ = _ := by rw [hx,mul_one, Matrix.l2_opNorm_toEuclideanCLM]

theorem extend_norm_le (A : Matrix α α ℂ) (f : α ↪ β) [Nonempty α] :
    ‖inclusion f * A * (inclusion f)ᴴ‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖inclusion f * A‖ * ‖(inclusion f)ᴴ‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖inclusion f‖ * ‖A‖) * ‖(inclusion f)ᴴ‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = _ := by rw [Matrix.l2_opNorm_conjTranspose, inclusion_norm, one_mul,mul_one]

theorem reindex_norm_eq (A : Matrix β β ℂ) (e : α ≃ β) [Nonempty α] [Nonempty β] :
    ‖A.submatrix e e‖ = ‖A‖ := by
  apply le_antisymm (submatrix_norm_le A e.toEmbedding)
  have h := submatrix_norm_le (A.submatrix e e) e.symm.toEmbedding
  simpa [Matrix.submatrix_submatrix] using h

end ZhangLiRankTwo
