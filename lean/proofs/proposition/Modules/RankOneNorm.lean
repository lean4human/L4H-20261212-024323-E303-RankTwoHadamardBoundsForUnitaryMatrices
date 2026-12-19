import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix Unitary
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem rank_one_norm_eq_frobenius (A : Matrix ι ι ℂ) (hA : A.rank = 1) :
    ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := by
  classical
  let hG := isHermitian_conjTranspose_mul_self A
  let e := hG.eigenvalues
  have hcard : Fintype.card {i : ι // e i ≠ 0} = 1 := by
    rw [← hG.rank_eq_card_non_zero_eigs, rank_conjTranspose_mul_self,hA]
  have hnonempty : Nonempty {i : ι // e i ≠ 0} := Fintype.card_pos_iff.mp (by rw [hcard]; omega)
  obtain ⟨i⟩ := hnonempty
  have huniq : ∀ j : ι, j ≠ i.val → e j = 0 := by
    intro j hj
    by_contra hz
    have hs : Subsingleton {i : ι // e i ≠ 0} :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hcard])
    have hh : (⟨j,hz⟩ : {i : ι // e i ≠ 0}) = i := Subsingleton.elim _ _
    exact hj (congrArg Subtype.val hh)
  have hpos (j : ι) : 0 ≤ e j := eigenvalues_conjTranspose_mul_self_nonneg A j
  have hsum : (∑ j, e j) = e i.val := by
    apply Finset.sum_eq_single i.val
    · intro j _ hj
      exact huniq j hj
    · simp
  have hnorm : ‖(fun j => (e j : ℂ))‖ = e i.val := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (hpos i.val)).mpr
      intro j
      rw [Complex.norm_real, Real.norm_of_nonneg (hpos j)]
      by_cases hj : j = i.val
      · rw [hj]
      · rw [huniq j hj]; exact hpos _
    · have hh := norm_le_pi_norm (fun j => (e j : ℂ)) i.val
      simpa [Complex.norm_real, Real.norm_of_nonneg (hpos i.val)] using hh
  have hGnorm : ‖A‖ * ‖A‖ = e i.val := by
    rw [← l2_opNorm_conjTranspose_mul_self A, hG.spectral_theorem,
      Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
      CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    exact hnorm
  have htrace := hG.trace_eq_sum_eigenvalues
  change (Aᴴ*A).trace = ∑ j, (e j : ℂ) at htrace
  have htrace' : (Aᴴ*A).trace = (∑ j, ∑ i, ‖A i j‖^2 : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self]
    rfl
  rw [htrace', ← Complex.ofReal_sum] at htrace
  have hF : (∑ i, ∑ j, ‖A i j‖^2) = e i.val := by
    rw [Finset.sum_comm]
    have heq := Complex.ofReal_injective htrace
    exact heq.trans hsum
  rw [hF,← hGnorm,← sq]
  exact (Real.sqrt_sq (norm_nonneg _)).symm

end ZhangLiRankTwo
