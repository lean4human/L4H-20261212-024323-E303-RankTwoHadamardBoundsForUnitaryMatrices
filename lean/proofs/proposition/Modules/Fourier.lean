import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace SunOmega

noncomputable def root (m : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / m)

theorem root_primitive (m : ℕ) (hm : 0 < m) : IsPrimitiveRoot (root m) m := by
  exact Complex.isPrimitiveRoot_exp m (by omega)

theorem root_ne_zero (m : ℕ) : root m ≠ 0 := Complex.exp_ne_zero _

theorem fourier_indicator (m : ℕ) (hm : 0 < m) (a : ℤ) :
    (∑ j ∈ Finset.range m, ((root m)^a)^j) =
      if (m : ℤ) ∣ a then (m : ℂ) else 0 := by
  classical
  have hr := root_primitive m hm
  by_cases hd : (m : ℤ) ∣ a
  · rw [ite_eq_left hd, (hr.zpow_eq_one_iff_dvd _).mpr hd]
    simp
  · have hne : (root m)^a ≠ 1 := mt (hr.zpow_eq_one_iff_dvd _).mp hd
    have hp : ((root m)^a)^m = 1 := by
      rw [← zpow_natCast, ← zpow_mul]
      apply (hr.zpow_eq_one_iff_dvd _).mpr
      exact dvd_mul_left _ _
    have hsum := geom_sum_mul ((root m)^a) m
    rw [hp,sub_self] at hsum
    rw [ite_eq_right hd]
    exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hne)

end SunOmega
