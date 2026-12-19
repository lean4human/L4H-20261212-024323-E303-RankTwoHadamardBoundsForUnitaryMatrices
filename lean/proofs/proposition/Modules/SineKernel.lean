import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

namespace ZhangLiRankTwo

noncomputable def sineKernel (m : ℕ) (d : ℤ) : ℝ :=
  (∑ r ∈ Finset.range m, Real.sin (Real.pi * (r : ℝ) * (d : ℝ) / m)) / m

theorem sineKernel_neg (m : ℕ) (d : ℤ) : sineKernel m (-d) = -sineKernel m d := by
  unfold sineKernel
  simp only [Int.cast_neg, mul_neg, neg_div, Real.sin_neg, Finset.sum_neg_distrib]

theorem sineKernel_zero (m : ℕ) : sineKernel m 0 = 0 := by
  simp [sineKernel]

theorem sineKernel_identity (m : ℕ) (hm : 0 < m) (d : ℤ) :
    (m : ℝ) * Real.sin (Real.pi * d / (2*m)) * sineKernel m d =
      Real.sin (Real.pi * d / 2) * Real.sin (Real.pi * d / 2 - Real.pi * d / (2*m)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h := Real.sin_mul_sum_sin m (Real.pi * d / m) 0
  simp only [add_zero] at h
  have hangle : Real.pi * (d : ℝ) / m / 2 = Real.pi * d / (2*m) := by ring
  have hangle' : (m : ℝ) * (Real.pi * d / m) / 2 = Real.pi * d / 2 := by
    field_simp
  have hangle'' : ((m : ℝ) - 1) * (Real.pi * d / m) / 2 =
      Real.pi * d / 2 - Real.pi * d / (2*m) := by field_simp
  rw [hangle,hangle',hangle''] at h
  have hsum : (∑ r ∈ Finset.range m, Real.sin (Real.pi * d / m * (r : ℝ))) =
      ∑ r ∈ Finset.range m, Real.sin (Real.pi * (r : ℝ) * (d : ℝ) / m) := by
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    ring
  rw [hsum] at h
  unfold sineKernel
  rw [← h, mul_comm (m : ℝ), mul_assoc, mul_div_cancel₀ _ hm']

theorem sineKernel_even (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdm : d < m)
    (he : Even d) : sineKernel m d = 0 := by
  have h := sineKernel_identity m hm (d : ℤ)
  push_cast at h
  obtain ⟨k,hk⟩ := he
  have hangle : Real.pi * (d : ℝ) / 2 = (k : ℝ) * Real.pi := by
    rw [hk]
    push_cast
    ring
  rw [hangle, Real.sin_nat_mul_pi, zero_mul] at h
  have ha : 0 < Real.pi * (d : ℝ) / (2*m) := by positivity
  have hb : Real.pi * (d : ℝ) / (2*m) < Real.pi := by
    apply (div_lt_iff₀ (by positivity)).2
    have hd' : (d : ℝ) < m := by exact_mod_cast hdm
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi ha hb
  exact (mul_eq_zero.mp h).resolve_left (mul_ne_zero (by positivity) hs.ne')

theorem sineKernel_odd (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdm : d < m)
    (ho : Odd d) : sineKernel m d =
      Real.cos (Real.pi * d / (2*m)) / ((m : ℝ) * Real.sin (Real.pi * d / (2*m))) := by
  have h := sineKernel_identity m hm (d : ℤ)
  push_cast at h
  obtain ⟨k,hk⟩ := ho
  have hangle : Real.pi * (d : ℝ) / 2 = Real.pi / 2 + (k : ℝ) * Real.pi := by
    rw [hk]
    push_cast
    ring
  have hsin : Real.sin (Real.pi * (d : ℝ) / 2) = (-1 : ℝ)^k := by
    rw [hangle, Real.sin_add_nat_mul_pi, Real.sin_pi_div_two, mul_one]
  have hcos : Real.cos (Real.pi * (d : ℝ) / 2) = 0 := by
    rw [hangle, Real.cos_add_nat_mul_pi, Real.cos_pi_div_two, mul_zero]
  rw [Real.sin_sub, hsin, hcos, zero_mul, sub_zero, ← mul_assoc, ← pow_add, ← two_mul, pow_mul] at h
  norm_num at h
  have ha : 0 < Real.pi * (d : ℝ) / (2*m) := by positivity
  have hb : Real.pi * (d : ℝ) / (2*m) < Real.pi := by
    apply (div_lt_iff₀ (by positivity)).2
    have hd' : (d : ℝ) < m := by exact_mod_cast hdm
    nlinarith [Real.pi_pos]
  have hs := Real.sin_pos_of_pos_of_lt_pi ha hb
  apply (eq_div_iff (mul_ne_zero (by positivity) hs.ne')).2
  simpa [mul_comm] using h

theorem sineKernel_nonneg (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdm : d < m) :
    0 ≤ sineKernel m d := by
  rcases Nat.even_or_odd d with he | ho
  · rw [sineKernel_even m d hm hd hdm he]
  · rw [sineKernel_odd m d hm hd hdm ho]
    have ha : 0 < Real.pi * (d : ℝ) / (2*m) := by positivity
    have hb : Real.pi * (d : ℝ) / (2*m) < Real.pi / 2 := by
      apply (div_lt_iff₀ (by positivity)).2
      have hd' : (d : ℝ) < m := by exact_mod_cast hdm
      nlinarith [Real.pi_pos]
    exact div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],hb.le⟩)
      (mul_nonneg (by positivity) (Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])).le)

theorem sineKernel_lower (m d : ℕ) (hm : 0 < m) (hd : 0 < d) (hdm : 2*d ≤ m)
    (ho : Odd d) : 1 / (Real.pi*d) ≤ sineKernel m d := by
  rw [sineKernel_odd m d hm hd (by omega) ho]
  let a := Real.pi * (d : ℝ) / (2*m)
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : a ≤ Real.pi / 4 := by
    dsimp [a]
    apply (div_le_iff₀ (by positivity)).2
    have hdm' : 2 * (d : ℝ) ≤ m := by exact_mod_cast hdm
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hdm')]
  have hs := Real.sin_pos_of_pos_of_lt_pi ha (by linarith [Real.pi_pos])
  have hc : 1/2 ≤ Real.cos a := by
    rw [← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [Real.pi_pos])
    linarith [Real.pi_pos]
  change 1 / (Real.pi * d) ≤ Real.cos a / ((m : ℝ) * Real.sin a)
  apply (div_le_div_iff₀ (by positivity) (mul_pos (by positivity) hs)).2
  have hsin := Real.sin_le ha.le
  have hma : (m : ℝ) * a = Real.pi * d / 2 := by
    dsimp [a]
    field_simp
  calc
    1 * ((m : ℝ) * Real.sin a) ≤ (m : ℝ) * a := by
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = Real.pi * d / 2 := hma
    _ ≤ Real.cos a * (Real.pi * d) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (show 0 ≤ Real.pi * (d : ℝ) by positivity)]

end ZhangLiRankTwo
