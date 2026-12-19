import Mathlib.Analysis.CStarAlgebra.Matrix
import Fourier

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

noncomputable def dft (n : ℕ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => SunOmega.root n ^ ((i.val : ℤ) * (j.val : ℤ))

theorem root_star (n : ℕ) : star (SunOmega.root n) = (SunOmega.root n)⁻¹ := by
  unfold SunOmega.root
  change starRingEnd ℂ (Complex.exp _) = _
  rw [← Complex.exp_conj, ← Complex.exp_neg]
  congr 1
  simp [map_ofNat]
  ring

theorem fin_dvd_sub_iff {n : ℕ} (i j : Fin n) :
    (n : ℤ) ∣ ((j.val : ℤ) - (i.val : ℤ)) ↔ i = j := by
  constructor
  · intro h
    have he := Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h)
    have hi : (i.val : ℤ) % n = i.val := Int.emod_eq_of_lt (by omega) (by omega)
    have hj : (j.val : ℤ) % n = j.val := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hi,hj] at he
    exact Fin.ext (by omega)
  · rintro rfl
    simp

theorem dft_gram (n : ℕ) (hn : 0 < n) : (dft n)ᴴ * dft n = (n : ℂ) • 1 := by
  ext i j
  rw [Matrix.mul_apply]
  change (∑ k : Fin n, star (SunOmega.root n ^ ((k.val : ℤ) * i.val)) *
    SunOmega.root n ^ ((k.val : ℤ) * j.val)) = _
  calc
    _ = ∑ k : Fin n, (SunOmega.root n ^ ((j.val : ℤ) - i.val)) ^ k.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [star_zpow₀,root_star, ← zpow_neg_one, ← zpow_mul, ← zpow_add₀ (SunOmega.root_ne_zero n),
        ← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    _ = if i = j then (n : ℂ) else 0 := by
      rw [Fin.sum_univ_eq_sum_range, SunOmega.fourier_indicator n hn]
      simp [fin_dvd_sub_iff]
    _ = _ := by simp [Matrix.one_apply]

theorem dft_norm_sq (n : ℕ) (hn : 0 < n) : ‖dft n‖ * ‖dft n‖ = n := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self, dft_gram n hn, norm_smul, norm_one,
    mul_one, Complex.norm_natCast]

noncomputable def multiplier (n : ℕ) (symbols : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (n : ℂ)⁻¹ • (dft n * diagonal symbols * (dft n)ᴴ)

theorem multiplier_norm_le_one (n : ℕ) (hn : 0 < n) (symbols : Fin n → ℂ)
    (hsymbols : ∀ j, ‖symbols j‖ ≤ 1) : ‖multiplier n symbols‖ ≤ 1 := by
  have hd : ‖diagonal symbols‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr hsymbols
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold multiplier
  calc
    _ = (n : ℝ)⁻¹ * ‖dft n * diagonal symbols * (dft n)ᴴ‖ := by
      rw [norm_smul, norm_inv, Complex.norm_natCast]
    _ ≤ (n : ℝ)⁻¹ * ((‖dft n‖ * ‖diagonal symbols‖) * ‖(dft n)ᴴ‖) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Matrix.l2_opNorm_mul (dft n * diagonal symbols) (dft n)ᴴ).trans
        (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul (dft n) (diagonal symbols)) (norm_nonneg _))
    _ ≤ (n : ℝ)⁻¹ * ((‖dft n‖ * 1) * ‖dft n‖) := by
      rw [Matrix.l2_opNorm_conjTranspose]
      gcongr
    _ = 1 := by rw [mul_one, dft_norm_sq n hn, inv_mul_cancel₀ hn'.ne']

end ZhangLiRankTwo
