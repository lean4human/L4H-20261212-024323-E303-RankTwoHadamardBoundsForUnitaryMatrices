import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Data.Finset.Max

open scoped Matrix.Norms.L2Operator
open Matrix Unitary

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem gram_eigenvalue_one (A : Matrix ι ι ℝ) (hA : ‖A‖ = 1) :
    let hG := isHermitian_conjTranspose_mul_self A
    (∀ i, 0 ≤ hG.eigenvalues i ∧ hG.eigenvalues i ≤ 1) ∧
      ∃ i, hG.eigenvalues i = 1 := by
  dsimp only
  let hG := isHermitian_conjTranspose_mul_self A
  let e := hG.eigenvalues
  have hpos : ∀ i, 0 ≤ e i := eigenvalues_conjTranspose_mul_self_nonneg A
  have hnorm : ‖Aᴴ * A‖ = 1 := by rw [l2_opNorm_conjTranspose_mul_self,hA,one_mul]
  rw [hG.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
    CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul,
    l2_opNorm_diagonal] at hnorm
  have he : ‖e‖ = 1 := by simpa [e] using hnorm
  have hle (i : ι) : e i ≤ 1 := by
    have h := norm_le_pi_norm e i
    rw [Real.norm_of_nonneg (hpos i),he] at h
    exact h
  refine ⟨fun i => ⟨hpos i,hle i⟩,?_⟩
  obtain ⟨i,hi,himax⟩ := Finset.exists_max_image (Finset.univ : Finset ι) e Finset.univ_nonempty
  have hmax : ‖e‖ ≤ e i := (pi_norm_le_iff_of_nonneg (hpos i)).mpr fun j => by
    rw [Real.norm_of_nonneg (hpos j)]
    exact himax j (Finset.mem_univ _)
  rw [he] at hmax
  exact ⟨i,le_antisymm (hle i) hmax⟩

end ZhangLiRankTwo
