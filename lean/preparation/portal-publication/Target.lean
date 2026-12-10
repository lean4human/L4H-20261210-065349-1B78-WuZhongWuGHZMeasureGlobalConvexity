import Mathlib

open scoped BigOperators Kronecker ComplexOrder MatrixOrder

abbrev WZWGHZ.Qubit := Fin 2
abbrev WZWGHZ.ThreeQubits := Fin 2 × (Fin 2 × Fin 2)
abbrev WZWGHZ.Direction := Fin 3 → ℝ

def WZWGHZ.IsDensity {n : Type*} [Fintype n] (ρ : Matrix n n ℂ) : Prop :=
  ρ.PosSemidef ∧ Matrix.trace ρ = 1

/-- The spin observable nₓ X + nᵧ Y + n_z Z in Bloch coordinates. -/
noncomputable def WZWGHZ.spin (a : WZWGHZ.Direction) :
    Matrix WZWGHZ.Qubit WZWGHZ.Qubit ℂ :=
  let r : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 (fun i => 2 * a i)
  let t : ℝ := 0
  !![((t + r 2 : ℝ) : ℂ) / 2, ((r 0 : ℂ) - (r 1 : ℂ) * Complex.I) / 2;
     ((r 0 : ℂ) + (r 1 : ℂ) * Complex.I) / 2, ((t - r 2 : ℝ) : ℂ) / 2]

noncomputable def WZWGHZ.expect {n : Type*} [Fintype n] [DecidableEq n]
    (ρ A : Matrix n n ℂ) : ℝ :=
  (Matrix.trace (A * ρ)).re

noncomputable def WZWGHZ.observable (a b c : WZWGHZ.Direction) :
    Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ :=
  WZWGHZ.spin a ⊗ₖ (WZWGHZ.spin b ⊗ₖ WZWGHZ.spin c)

noncomputable def WZWGHZ.E (ρ : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ)
    (a b c : WZWGHZ.Direction) : ℝ :=
  WZWGHZ.expect ρ (WZWGHZ.observable a b c)

noncomputable def WZWGHZ.Istar (ρ : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ)
    (a₁ a₂ b₁ b₂ c₁ c₂ : WZWGHZ.Direction) : ℝ :=
  WZWGHZ.E ρ a₁ b₁ c₁ -
    WZWGHZ.E ρ a₁ b₂ c₂ * WZWGHZ.E ρ a₂ b₁ c₂ * WZWGHZ.E ρ a₂ b₂ c₁

def WZWGHZ.values (ρ : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ) : Set ℝ :=
  {v | ∃ a₁ a₂ b₁ b₂ c₁ c₂,
    Orthonormal ℝ (![WithLp.toLp 2 a₁, WithLp.toLp 2 a₂] :
      Fin 2 → EuclideanSpace ℝ (Fin 3)) ∧
    Orthonormal ℝ (![WithLp.toLp 2 b₁, WithLp.toLp 2 b₂] :
      Fin 2 → EuclideanSpace ℝ (Fin 3)) ∧
    Orthonormal ℝ (![WithLp.toLp 2 c₁, WithLp.toLp 2 c₂] :
      Fin 2 → EuclideanSpace ℝ (Fin 3)) ∧
    v = |WZWGHZ.Istar ρ a₁ a₂ b₁ b₂ c₁ c₂|}

noncomputable def WZWGHZ.EGHZ (ρ : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ) : ℝ :=
  (1 / 2) * sSup (WZWGHZ.values ρ)

/-- Proposition 4 (P6) for arbitrary finite mixtures of three-qubit density matrices. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (p : Fin n → ℝ)
    (ρ : Fin n → Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ),
    (∀ i, WZWGHZ.IsDensity (ρ i)) →
    (∀ i, 0 ≤ p i) →
    (∑ i, p i) = 1 →
    WZWGHZ.EGHZ (∑ i, p i • ρ i) ≤ ∑ i, p i * WZWGHZ.EGHZ (ρ i)
