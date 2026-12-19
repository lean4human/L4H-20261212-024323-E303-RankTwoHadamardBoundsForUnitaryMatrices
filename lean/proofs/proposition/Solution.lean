import Target
import UnitaryNorm

open Matrix ZhangLiRankTwo
open scoped Matrix.Norms.L2Operator Matrix

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  dsimp only at h
  have hh := h (fun _ A => ‖A‖)
  have hnorm : ∀ n : ℕ, 1 ≤ n →
      (∀ A : Matrix (Fin n) (Fin n) ℂ, 0 ≤ ‖A‖) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ, ‖A‖ = 0 ↔ A = 0) ∧
      (∀ (a : ℂ) (A : Matrix (Fin n) (Fin n) ℂ), ‖a • A‖ = ‖a‖ * ‖A‖) ∧
      (∀ A B : Matrix (Fin n) (Fin n) ℂ, ‖A+B‖ ≤ ‖A‖+‖B‖) ∧
      (∀ U V A : Matrix (Fin n) (Fin n) ℂ, (Uᴴ*U=1 ∧ U*Uᴴ=1) →
        (Vᴴ*V=1 ∧ V*Vᴴ=1) → ‖U*A*V‖=‖A‖) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℂ, A.rank=1 →
        ‖A‖ = Real.sqrt (∑ i, ∑ j, ‖A i j‖^2)) := by
    intro n _
    exact ⟨norm_nonneg,fun _ => norm_eq_zero,norm_smul,norm_add_le,
      fun U V A hU hV => unitary_norm_mul U V A hU.1 hV.1,rank_one_norm_eq_frobenius⟩
  obtain ⟨c,hc,hcAll⟩ := hh hnorm
  have hcpos : 0 < c := by linarith
  obtain ⟨n,hn,W,G,hW₁,hW₂,hG,_,hsmall,hperm⟩ := counterexample_fin c⁻¹ (by positivity)
  obtain ⟨σ,_,hσ⟩ := hcAll n hn G hG
  have hl := hperm σ
  have hu := hσ W ⟨hW₁,hW₂⟩
  change ‖σ.permMatrix ℂ ⊙ G‖ ≤ c * ‖W ⊙ G‖ at hu
  have hlt := mul_lt_mul_of_pos_left hsmall hcpos
  rw [mul_inv_cancel₀ hcpos.ne'] at hlt
  linarith
