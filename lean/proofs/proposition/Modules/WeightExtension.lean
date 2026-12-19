import RankTwoCore
import GrowthUnbounded
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.L2Operator

namespace ZhangLiRankTwo

variable {m : ℕ} {β : Type*} [Fintype β]

def scale (t : ℝ) : Fin m ⊕ β → ℝ := Sum.elim (fun _ => 1) (fun _ => t)

noncomputable def baseRow : Fin m ⊕ β → ℝ :=
  Sum.elim (fun i => (2:ℝ)^i.val) (fun _ => 1)

noncomputable def baseCol : Fin m ⊕ β → ℝ :=
  Sum.elim (fun i => ((2:ℝ)^i.val)⁻¹) (fun _ => 1)

noncomputable def extendWeights (t : ℝ) : Matrix (Fin m ⊕ β) (Fin m ⊕ β) ℂ :=
  fun i j => (scale t i : ℂ) * (scale t j : ℂ) *
    (1 + (baseRow i : ℂ) * (baseCol j : ℂ))

omit [Fintype β] in
theorem extendWeights_left (t : ℝ) (i j : Fin m) :
    (extendWeights (β := β) t) (Sum.inl i) (Sum.inl j) = (weights m i j : ℂ) := by
  simp [extendWeights,scale,baseRow,baseCol,weights,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv]

omit [Fintype β] in
theorem extendWeights_real (t : ℝ) (i j : Fin m ⊕ β) :
    star (extendWeights t i j) = extendWeights t i j := by
  simp [extendWeights]

theorem weights_one_le (m : ℕ) (i j : Fin m) : 1 ≤ weights m i j := by
  unfold weights
  have h : 0 ≤ (2:ℝ)^((i.val : ℤ)-j.val) := by positivity
  linarith

theorem extendWeights_rank (hm : 2 ≤ m) (t : ℝ) :
    (extendWeights (m := m) (β := β) t).rank = 2 := by
  classical
  let a : Fin m ⊕ β → ℂ := fun i => scale t i
  let c : Fin m ⊕ β → ℂ := fun i => (scale t i : ℂ) * (baseRow i : ℂ)
  let d : Fin m ⊕ β → ℂ := fun i => (scale t i : ℂ) * (baseCol i : ℂ)
  have he : extendWeights t = twoTerm a a c d := by
    ext i j
    simp [extendWeights,twoTerm,a,c,d]
    ring
  rw [he]
  let r : Fin 2 → Fin m ⊕ β := fun i => Sum.inl (Fin.castLE hm i)
  apply twoTerm_rank_eq_of_minor a a c d r r
  rw [← he, Matrix.det_fin_two]
  have h00 : extendWeights (β := β) t (r 0) (r 0) = 2 := by
    change extendWeights t (Sum.inl _) (Sum.inl _) = _
    rw [extendWeights_left]
    norm_num [weights]
  have h01 : extendWeights (β := β) t (r 0) (r 1) = 3/2 := by
    change extendWeights t (Sum.inl _) (Sum.inl _) = _
    rw [extendWeights_left]
    norm_num [weights]
  have h10 : extendWeights (β := β) t (r 1) (r 0) = 3 := by
    change extendWeights t (Sum.inl _) (Sum.inl _) = _
    rw [extendWeights_left]
    norm_num [weights]
  have h11 : extendWeights (β := β) t (r 1) (r 1) = 2 := by
    change extendWeights t (Sum.inl _) (Sum.inl _) = _
    rw [extendWeights_left]
    norm_num [weights]
  simp only [Matrix.submatrix_apply,h00,h01,h10,h11]
  norm_num

end ZhangLiRankTwo
