import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix
open scoped Matrix.Norms.L2Operator BigOperators

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def frozenSpectral (A : Matrix ι ι ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : ι → ℂ, (∑ i, ‖x i‖^2) ≤ 1 ∧
    r = Real.sqrt (∑ i, ‖∑ j, A i j * x j‖^2)}

theorem frozenSpectral_eq (A : Matrix ι ι ℂ) :
    frozenSpectral A = ‖A‖ := by
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A
  let S : Set ℝ := {r : ℝ | ∃ x : ι → ℂ, (∑ i, ‖x i‖^2) ≤ 1 ∧
    r = Real.sqrt (∑ i, ‖∑ j, A i j * x j‖^2)}
  change sSup S = ‖A‖
  have hnonempty : (0 : ℝ) ∈ S := by
    refine ⟨0, ?_, ?_⟩
    · simp
    · simp
  have hnorm (x : ι → ℂ) :
      ‖T (WithLp.toLp 2 x)‖ = Real.sqrt (∑ i, ‖∑ j, A i j * x j‖^2) := by
    rw [show T = Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A from rfl,
      Matrix.toEuclideanCLM_toLp, EuclideanSpace.norm_eq]
    rfl
  have hupper : ∀ r ∈ S, r ≤ ‖A‖ := by
    rintro r ⟨x,hx,rfl⟩
    rw [← hnorm x, ← Matrix.l2_opNorm_toEuclideanCLM]
    have hunit : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ≤ 1 := by
      rw [EuclideanSpace.norm_eq]
      exact (Real.sqrt_le_iff).mpr ⟨zero_le_one, by simpa using hx⟩
    calc
      ‖T (WithLp.toLp 2 x)‖ ≤ ‖T‖ * ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ :=
        T.le_opNorm _
      _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hunit (norm_nonneg _)
      _ = ‖T‖ := by rw [mul_one]
  have hb : BddAbove S := ⟨‖A‖,hupper⟩
  apply le_antisymm (csSup_le ⟨0,hnonempty⟩ hupper)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (le_csSup hb hnonempty)
  intro x hx
  apply le_csSup hb
  refine ⟨WithLp.ofLp x,?_,?_⟩
  · rw [← EuclideanSpace.norm_sq_eq x,hx]
    simp
  · rw [EuclideanSpace.norm_eq, Matrix.ofLp_toEuclideanCLM]
    rfl

end ZhangLiRankTwo
