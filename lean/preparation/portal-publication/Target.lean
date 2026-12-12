import Mathlib

def wishpool_target_prop : Prop :=
  let SquareMatrix : ℕ → Type := fun n => Matrix (Fin n) (Fin n) ℂ
  let isUnitary := fun (n : ℕ) (U : SquareMatrix n) =>
    Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
  let hadamard : (n : ℕ) → SquareMatrix n → SquareMatrix n → SquareMatrix n :=
    fun _ A B i j => A i j * B i j
  ∀ N : (n : ℕ) → SquareMatrix n → ℝ,
    (∀ (n : ℕ), 1 ≤ n →
      (∀ A : SquareMatrix n, 0 ≤ N n A) ∧
      (∀ A : SquareMatrix n, N n A = 0 ↔ A = 0) ∧
      (∀ (a : ℂ) (A : SquareMatrix n), N n (a • A) = ‖a‖ * N n A) ∧
      (∀ A B : SquareMatrix n, N n (A + B) ≤ N n A + N n B) ∧
      (∀ U V A : SquareMatrix n, isUnitary n U → isUnitary n V →
        N n (U * A * V) = N n A) ∧
      (∀ A : SquareMatrix n, Matrix.rank A = 1 →
        N n A = Real.sqrt (Finset.univ.sum (fun i : Fin n =>
          Finset.univ.sum (fun j : Fin n => ‖A i j‖ ^ 2))))) →
    ∃ c : ℝ, 1 ≤ c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ G : SquareMatrix n, Matrix.rank G = 2 →
        ∃ σ : Equiv.Perm (Fin n),
          let minimum := N n (hadamard n (σ.permMatrix ℂ) G)
          (∀ τ : Equiv.Perm (Fin n),
            minimum ≤ N n (hadamard n (τ.permMatrix ℂ) G)) ∧
          (∀ W : SquareMatrix n, isUnitary n W →
            minimum ≤ c * N n (hadamard n W G))
