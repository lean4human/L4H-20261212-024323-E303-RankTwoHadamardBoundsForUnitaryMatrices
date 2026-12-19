import KernelMatrix

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

noncomputable def weights (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => 1 + (2 : ℝ) ^ ((i.val : ℤ) - j.val)

noncomputable def weightedKernel (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j => kernelMatrix m i j / weights m i j

noncomputable def paired (m : ℕ) (i j : Fin m) : ℝ :=
  -(weightedKernel m i j + weightedKernel m j i)

theorem paired_swap (m : ℕ) (i j : Fin m) : paired m j i = paired m i j := by
  unfold paired
  rw [add_comm]

theorem paired_eq (m : ℕ) (i j : Fin m) :
    paired m i j = (sineKernel m ((i.val : ℤ)-j.val) / 2) *
      (((2 : ℝ)^((i.val : ℤ)-j.val)-1) / ((2 : ℝ)^((i.val : ℤ)-j.val)+1)) := by
  unfold paired weightedKernel weights
  rw [kernelMatrix_entry, kernelMatrix_entry]
  rw [show (j.val : ℤ) - i.val = -((i.val : ℤ)-j.val) by ring,
    sineKernel_neg, zpow_neg]
  let q : ℝ := 2 ^ ((i.val : ℤ)-j.val)
  have hq : 0 < q := by dsimp [q]; positivity
  change -(sineKernel m ((i.val : ℤ)-j.val)/2/(1+q) +
    -sineKernel m ((i.val : ℤ)-j.val)/2/(1+q⁻¹)) = _ * ((q-1)/(q+1))
  have h1 : 1 + q ≠ 0 := by positivity
  have h2 : q + 1 ≠ 0 := by positivity
  have h3 : 1 + q⁻¹ ≠ 0 := by positivity
  field_simp
  ring

theorem ratio_lower (d : ℕ) (hd : 0 < d) :
    1/3 ≤ ((2 : ℝ)^(d : ℤ)-1)/((2 : ℝ)^(d : ℤ)+1) := by
  rw [zpow_natCast]
  apply (le_div_iff₀ (by positivity)).2
  have h : (2:ℝ) ≤ 2^d := by
    calc
      (2:ℝ) = 2^1 := by norm_num
      _ ≤ 2^d := pow_le_pow_right₀ (by norm_num) hd
  linarith

theorem paired_nonneg (m : ℕ) (hm : 0 < m) (i j : Fin m) :
    0 ≤ paired m i j := by
  wlog h : j.val ≤ i.val generalizing i j
  · rw [← paired_swap]
    exact this j i (by omega)
  by_cases he : i = j
  · subst j
    simp [paired_eq,sineKernel_zero]
  · let d := i.val-j.val
    have hd : 0 < d := by dsimp [d]; omega
    have hdm : d < m := by dsimp [d]; omega
    have heq : (i.val : ℤ)-j.val = (d : ℤ) := by dsimp [d]; omega
    rw [paired_eq, heq]
    exact mul_nonneg (div_nonneg (sineKernel_nonneg m d hm hd hdm) (by norm_num))
      ((by norm_num : (0:ℝ) ≤ 1/3).trans (ratio_lower d hd))

theorem paired_lower (m : ℕ) (hm : 0 < m) (i j : Fin m) (d : ℕ)
    (heq : (i.val : ℤ)-j.val = d) (hd : 0 < d) (hdm : 2*d ≤ m) (ho : Odd d) :
    1/(6*Real.pi*d) ≤ paired m i j := by
  rw [paired_eq, heq]
  have hs := sineKernel_lower m d hm hd hdm ho
  have hr := ratio_lower d hd
  calc
    _ = (1 / (Real.pi * d) / 2) * (1 / 3) := by ring
    _ ≤ _ := mul_le_mul (div_le_div_of_nonneg_right hs (by norm_num)) hr (by norm_num)
      (div_nonneg ((by positivity : (0:ℝ) ≤ 1/(Real.pi*d)).trans hs) (by norm_num))

end ZhangLiRankTwo
