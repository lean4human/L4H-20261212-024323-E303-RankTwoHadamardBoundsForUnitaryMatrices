import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Card

open Matrix

namespace ZhangLiRankTwo

variable {ι : Type*} [Fintype ι]

def twoTerm (a b c d : ι → ℂ) : Matrix ι ι ℂ :=
  fun i j => a i * b j + c i * d j

theorem twoTerm_rank_le (a b c d : ι → ℂ) :
    (twoTerm a b c d).rank ≤ 2 := by
  let U : Matrix ι (Fin 2) ℂ := fun i k => if k = 0 then a i else c i
  let V : Matrix (Fin 2) ι ℂ := fun k j => if k = 0 then b j else d j
  have h : twoTerm a b c d = U * V := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    simp [twoTerm, U, V]
  rw [h]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

theorem twoTerm_rank_eq_of_minor (a b c d : ι → ℂ) (r s : Fin 2 → ι)
    (h : ((twoTerm a b c d).submatrix r s).det ≠ 0) :
    (twoTerm a b c d).rank = 2 := by
  apply le_antisymm (twoTerm_rank_le a b c d)
  have hr := Matrix.rank_of_det_ne_zero h
  have hl := Matrix.rank_submatrix_le (twoTerm a b c d) r s
  rw [hr] at hl
  simpa using hl

theorem perm_hits_left {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card β < Fintype.card α) (σ : Equiv.Perm (α ⊕ β)) :
    ∃ i j : α, σ (Sum.inl i) = Sum.inl j := by
  classical
  by_contra h
  have hr (i : α) : ∃ j : β, σ (Sum.inl i) = Sum.inr j := by
    cases hs : σ (Sum.inl i) with
    | inl j => exact False.elim (h ⟨i,j,hs⟩)
    | inr j => exact ⟨j,rfl⟩
  choose f hf using hr
  have hfi : Function.Injective f := by
    intro i j he
    have hh : σ (Sum.inl i) = σ (Sum.inl j) := by rw [hf i,hf j,he]
    exact Sum.inl.inj (σ.injective hh)
  exact (Nat.not_le_of_lt hcard) (Fintype.card_le_of_injective f hfi)

end ZhangLiRankTwo
