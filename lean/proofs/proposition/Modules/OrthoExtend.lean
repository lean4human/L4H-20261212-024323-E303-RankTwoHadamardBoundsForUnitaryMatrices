import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open Matrix RealInnerProductSpace

namespace ZhangLiRankTwo

theorem extend_orthonormal_columns {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (M : Matrix (α ⊕ β) α ℝ) (hM : Mᵀ * M = 1) :
    ∃ W : Matrix (α ⊕ β) (α ⊕ β) ℝ,
      Wᵀ * W = 1 ∧ W * Wᵀ = 1 ∧
        ∀ i j, W i (Sum.inl j) = M i j := by
  classical
  let E := EuclideanSpace ℝ (α ⊕ β)
  let v : α ⊕ β → E := Sum.elim (fun j => WithLp.toLp 2 (fun i => M i j)) (fun _ => 0)
  let s : Set (α ⊕ β) := Set.range Sum.inl
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i,hi⟩ ⟨j,hj⟩
    obtain ⟨a,rfl⟩ : ∃ a : α, Sum.inl a = i := hi
    obtain ⟨b,rfl⟩ : ∃ b : α, Sum.inl b = j := hj
    have hij := congrFun (congrFun hM a) b
    change ⟪(WithLp.toLp 2 (fun i => M i a) : EuclideanSpace ℝ (α ⊕ β)),
      WithLp.toLp 2 (fun i => M i b)⟫ = _
    rw [EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm]
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, dotProduct,
      Subtype.ext_iff] using hij
  obtain ⟨basis,hbasis⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := E) (ι := α ⊕ β) (by simp [E])
  let W : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
    (EuclideanSpace.basisFun (α ⊕ β) ℝ).toBasis.toMatrix basis.toBasis
  refine ⟨W, ?_, ?_, ?_⟩
  · simpa [W, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (α ⊕ β) ℝ).toMatrix_orthonormalBasis_conjTranspose_mul_self basis
  · simpa [W, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (EuclideanSpace.basisFun (α ⊕ β) ℝ).toMatrix_orthonormalBasis_self_mul_conjTranspose basis
  · intro i j
    have he := hbasis (Sum.inl j) (show Sum.inl j ∈ s from ⟨j,rfl⟩)
    change (EuclideanSpace.basisFun (α ⊕ β) ℝ).toBasis.repr
      (basis (Sum.inl j)) i = M i j
    rw [he]
    rfl

end ZhangLiRankTwo
