import DftCore
import Compression
import SineKernel
import RealNorm

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

noncomputable def halfSymbols (m : ℕ) (k : Fin (m+m)) : ℂ :=
  if k.val < m then -Complex.I else 0

theorem halfSymbols_norm (m : ℕ) (k : Fin (m+m)) : ‖halfSymbols m k‖ ≤ 1 := by
  unfold halfSymbols
  split <;> simp

noncomputable def kernelMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  (multiplier (m+m) (halfSymbols m) |>.submatrix
    (Fin.castLE (Nat.le_add_right m m)) (Fin.castLE (Nat.le_add_right m m))).map Complex.re

theorem kernelMatrix_norm (m : ℕ) (hm : 0 < m) : ‖kernelMatrix m‖ ≤ 1 := by
  unfold kernelMatrix
  apply (real_part_norm_le _).trans
  let f : Fin m ↪ Fin (m+m) := ⟨Fin.castLE (Nat.le_add_right m m), Fin.castLE_injective _⟩
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact (submatrix_norm_le (multiplier (m+m) (halfSymbols m)) f).trans
    (multiplier_norm_le_one _ (by omega) _ (halfSymbols_norm m))

theorem dft_product_entry (n : ℕ) (i j k : Fin n) :
    dft n i k * star (dft n j k) =
      SunOmega.root n ^ (((i.val : ℤ) - j.val) * k.val) := by
  unfold dft
  rw [star_zpow₀,root_star, ← zpow_neg_one, ← zpow_mul,
    ← zpow_add₀ (SunOmega.root_ne_zero n)]
  congr 1
  ring

theorem halfMultiplier_entry (m : ℕ) (i j : Fin (m+m)) :
    multiplier (m+m) (halfSymbols m) i j =
      ((m+m : ℕ) : ℂ)⁻¹ * ∑ k ∈ Finset.range m,
        (-Complex.I) * SunOmega.root (m+m) ^ (((i.val : ℤ) - j.val) * k) := by
  unfold multiplier
  rw [Matrix.smul_apply, smul_eq_mul, mul_apply]
  simp only [Matrix.mul_diagonal, conjTranspose_apply]
  congr 1
  calc
    _ = ∑ k : Fin (m+m), if k.val < m then
        (-Complex.I) * SunOmega.root (m+m) ^ (((i.val : ℤ) - j.val) * k.val) else 0 := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases hk : k.val < m
      · rw [halfSymbols, ite_eq_left hk, ite_eq_left hk, mul_comm (dft (m+m) i k), mul_assoc,
          dft_product_entry]
      · simp [halfSymbols, hk]
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => if k < m then
        (-Complex.I) * SunOmega.root (m+m) ^ (((i.val : ℤ) - j.val) * k) else 0), Finset.sum_range_add]
      have hz : (∑ k ∈ Finset.range m, if m + k < m then
          (-Complex.I) * SunOmega.root (m+m) ^ (((i.val : ℤ) - j.val) * (m+k : ℕ)) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro k _
        rw [ite_eq_right (by omega)]
      rw [hz, add_zero]
      apply Finset.sum_congr rfl
      intro k hk
      rw [ite_eq_left (Finset.mem_range.mp hk)]

theorem root_half_exp (m : ℕ) (d : ℤ) (k : ℕ) :
    SunOmega.root (m+m) ^ (d * (k : ℤ)) =
      Complex.exp ((↑(Real.pi * (k : ℝ) * (d : ℝ) / m) : ℂ) * Complex.I) := by
  rw [SunOmega.root, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem halfMultiplier_re (m : ℕ) (i j : Fin (m+m)) :
    (multiplier (m+m) (halfSymbols m) i j).re =
      sineKernel m ((i.val : ℤ) - j.val) / 2 := by
  rw [halfMultiplier_entry]
  simp only [root_half_exp, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum,
    Complex.neg_re, Complex.I_re, Complex.I_im, zero_mul,
    zero_sub, neg_mul, neg_neg, Complex.exp_ofReal_mul_I_im]
  unfold sineKernel
  push_cast
  ring_nf
  congr 2
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  ring

theorem kernelMatrix_entry (m : ℕ) (i j : Fin m) :
    kernelMatrix m i j = sineKernel m ((i.val : ℤ) - j.val) / 2 := by
  exact halfMultiplier_re m (Fin.castLE _ i) (Fin.castLE _ j)

end ZhangLiRankTwo
