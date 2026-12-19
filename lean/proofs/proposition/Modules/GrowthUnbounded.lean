import WeightedGrowth
import Mathlib.NumberTheory.Harmonic.Bounds

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

theorem growth_log_lower (k : ℕ) (hk : 0 < k) :
    Real.log ((k:ℝ)+1) ≤ 48 * Real.pi * ‖weightedKernel (4*k)‖ := by
  have hg := weighted_growth k hk
  have hsum : ((harmonic k : ℚ) : ℝ) ≤
      (12*Real.pi) * ∑ j : Fin k, 1 / (6 * Real.pi * (2*(j.val : ℝ)+1)) := by
    unfold harmonic
    rw [Rat.cast_sum, Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun j : ℕ =>
      12*Real.pi * (1/(6*Real.pi*(2*(j:ℝ)+1))))]
    apply Finset.sum_le_sum
    intro j _
    simp only [Rat.cast_inv, Nat.cast_add, Nat.cast_one, Rat.cast_add, Rat.cast_one, Rat.cast_natCast]
    have h1 : (0:ℝ) < (j:ℝ)+1 := by positivity
    have h2 : (0:ℝ) < 6*Real.pi*(2*(j:ℝ)+1) := by positivity
    rw [← mul_div_assoc, mul_one, ← one_div]
    apply (div_le_div_iff₀ h1 h2).2
    nlinarith [Real.pi_pos]
  have hlog := log_add_one_le_harmonic k
  push_cast at hlog
  calc
    _ ≤ ((harmonic k : ℚ) : ℝ) := hlog
    _ ≤ _ := hsum
    _ ≤ (12*Real.pi) * (4*‖weightedKernel (4*k)‖) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

theorem weighted_norm_unbounded (R : ℝ) :
    ∃ k : ℕ, 0 < k ∧ R < ‖weightedKernel (4*k)‖ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (48*Real.pi*R))
  have hkpos : 0 < k := by
    have h : (0:ℝ) < k := (Real.exp_pos _).trans hk
    exact_mod_cast h
  refine ⟨k,hkpos,?_⟩
  have hlog : 48 * Real.pi * R < Real.log ((k:ℝ)+1) := by
    rw [← Real.log_exp (48*Real.pi*R)]
    apply Real.log_lt_log (Real.exp_pos _)
    linarith
  have hh := hlog.trans_le (growth_log_lower k hkpos)
  exact (mul_lt_mul_iff_of_pos_left (by positivity : 0 < 48*Real.pi)).mp hh

end ZhangLiRankTwo
