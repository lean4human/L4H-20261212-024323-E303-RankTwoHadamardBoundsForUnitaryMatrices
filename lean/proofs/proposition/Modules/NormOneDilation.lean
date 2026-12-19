import GramDefect
import OrthoExtend
import Mathlib.Tactic.Abel

open Matrix Unitary
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem norm_one_dilation (A : Matrix ι ι ℝ) (hA : ‖A‖ = 1) :
    ∃ i : ι, ∃ W : Matrix (ι ⊕ {j : ι // j ≠ i}) (ι ⊕ {j : ι // j ≠ i}) ℝ,
      Wᵀ * W = 1 ∧ W * Wᵀ = 1 ∧
      ∀ r s, W (Sum.inl r) (Sum.inl s) = A r s := by
  classical
  let hG := isHermitian_conjTranspose_mul_self A
  let e := hG.eigenvalues
  let U := hG.eigenvectorUnitary
  let V : Matrix ι ι ℝ := U
  obtain ⟨he,⟨i,hi⟩⟩ := gram_eigenvalue_one A hA
  change e i = 1 at hi
  have hGreal : Aᵀ * A = V * diagonal e * Vᵀ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Unitary.conjStarAlgAut_apply,
      Matrix.star_eq_conjTranspose, V,U,e] using hG.spectral_theorem
  have hV : V * Vᵀ = 1 := by
    have hh := Unitary.coe_mul_star_self hG.eigenvectorUnitary
    change V * star V = 1 at hh
    rw [Matrix.star_eq_conjTranspose V, Matrix.conjTranspose_eq_transpose_of_trivial V] at hh
    exact hh
  let s : ι → ℝ := fun j => Real.sqrt (1-e j)
  let C : Matrix ι ι ℝ := diagonal s * Vᵀ
  have hs : ∀ j, s j * s j = 1-e j := by
    intro j
    rw [←sq,show s j = Real.sqrt (1-e j) from rfl,
      Real.sq_sqrt (sub_nonneg.mpr (he j).2)]
  have hC : Cᵀ * C = 1-Aᵀ*A := by
    calc
      Cᵀ*C = V * (diagonal s * diagonal s) * Vᵀ := by
        rw [show Cᵀ = V * diagonal s by simp [C, transpose_mul, diagonal_transpose]]
        unfold C
        simp only [Matrix.mul_assoc]
      _ = V * diagonal (fun j => 1-e j) * Vᵀ := by
        rw [diagonal_mul_diagonal, show (fun j => s j * s j) = (fun j => 1-e j) from funext hs]
      _ = V * (1-diagonal e) * Vᵀ := by
        simp only [← diagonal_one (n := ι) (α := ℝ), ← diagonal_sub]
      _ = 1-Aᵀ*A := by
        rw [mul_sub,sub_mul,mul_one,hV,hGreal]
  have hrow : ∀ j, C i j = 0 := by
    intro j
    simp [C, diagonal_mul, s, hi]
  let β := {j : ι // j ≠ i}
  let B : Matrix β ι ℝ := fun j k => C j.val k
  have hB : Bᵀ*B=Cᵀ*C := by
    ext j k
    change (∑ l : {l : ι // l ≠ i}, C l.val j * C l.val k) =
      ∑ l : ι, C l j * C l k
    have hh := Fintype.sum_subtype_add_sum_subtype (fun l : ι => l ≠ i)
      (fun l => C l j * C l k)
    have hzero : (∑ l : {l : ι // ¬l ≠ i}, C l.val j * C l.val k) = 0 := by
      apply Finset.sum_eq_zero
      intro l _
      have hl : l.val = i := not_ne_iff.mp l.prop
      simp [hl,hrow]
    rw [hzero,add_zero] at hh
    exact hh
  let M : Matrix (ι ⊕ β) ι ℝ := fun j k => Sum.elim (fun l => A l k) (fun l => B l k) j
  have hM : Mᵀ * M = 1 := by
    have hsum : Mᵀ*M = Aᵀ*A+Bᵀ*B := by
      ext j k
      change (∑ l : ι ⊕ β, M l j * M l k) =
        (∑ l : ι, A l j * A l k) + ∑ l : β, B l j * B l k
      rw [Fintype.sum_sum_type]
      rfl
    rw [hsum,hB,hC]
    abel
  obtain ⟨W,hW₁,hW₂,hcol⟩ := extend_orthonormal_columns M hM
  refine ⟨i,W,hW₁,hW₂,?_⟩
  intro r s
  exact hcol (Sum.inl r) s

end ZhangLiRankTwo
