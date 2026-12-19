import CounterexampleFin
import RankOneNorm
import SpectralBridge

open Matrix
open scoped Matrix.Norms.L2Operator Matrix

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem unitary_norm (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) : ‖W‖ = 1 := by
  have h := l2_opNorm_conjTranspose_mul_self W
  rw [hW, norm_one] at h
  nlinarith [norm_nonneg W]

omit [Nonempty ι] in
theorem unitary_norm_mul (U V A : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖U * A * V‖ = ‖A‖ := by
  let u : unitary (Matrix ι ι ℂ) := ⟨U, by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨hU,mul_eq_one_comm.mp hU⟩⟩
  let v : unitary (Matrix ι ι ℂ) := ⟨V, by
    rw [Unitary.mem_iff, Matrix.star_eq_conjTranspose]
    exact ⟨hV,mul_eq_one_comm.mp hV⟩⟩
  change ‖(u : Matrix ι ι ℂ) * A * (v : Matrix ι ι ℂ)‖ = ‖A‖
  rw [CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

theorem unitary_inverse_norm (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) :
    ‖W⁻¹‖ = 1 := by
  rw [Matrix.inv_eq_left_inv hW,Matrix.l2_opNorm_conjTranspose,unitary_norm W hW]

omit [Nonempty ι] in
theorem unitary_det (W : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) :
    IsUnit W.det := by
  have h := congrArg Matrix.det hW
  rw [Matrix.det_mul,Matrix.det_one] at h
  apply (isUnit_iff_ne_zero).2
  intro hz
  rw [hz,mul_zero] at h
  exact zero_ne_one h

omit [Nonempty ι] in
theorem inverse_hadamard_norm (W G : Matrix ι ι ℂ) (hW : Wᴴ * W = 1)
    (hG : ∀ r s, star (G r s) = G r s) : ‖W⁻¹ ⊙ Gᵀ‖ = ‖W ⊙ G‖ := by
  rw [Matrix.inv_eq_left_inv hW]
  have he : Wᴴ ⊙ Gᵀ = (W ⊙ G)ᴴ := by
    ext i j
    simp [hadamard_apply,hG]
  rw [he, Matrix.l2_opNorm_conjTranspose]

end ZhangLiRankTwo
