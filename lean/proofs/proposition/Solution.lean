import Mathlib
import Target

private lemma ortho_coords (u v : WZWGHZ.Direction)
    (h : Orthonormal ℝ (![WithLp.toLp 2 u, WithLp.toLp 2 v] :
      Fin 2 → EuclideanSpace ℝ (Fin 3))) :
    u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 ∧
    v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 ∧
    u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
  have hu : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ = 1 := h.1 0
  have hv : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ = 1 := h.1 1
  have huv : inner ℝ (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))
      (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3)) = 0 :=
    h.2 (show (0 : Fin 2) ≠ 1 by decide)
  have hu2 : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp [Fin.sum_univ_three] at hsq
    linarith
  have hv2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    have hsq : ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      rw [hv]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp [Fin.sum_univ_three] at hsq
    linarith
  have huv' : u 0 * v 0 + u 1 * v 1 + u 2 * v 2 = 0 := by
    rw [PiLp.inner_apply] at huv
    simp [Fin.sum_univ_three, RCLike.inner_apply] at huv
    linarith
  exact ⟨hu2, hv2, huv'⟩

private lemma bessel_pair (w0 w1 w2 u0 u1 u2 v0 v1 v2 : ℝ)
    (hu : u0 ^ 2 + u1 ^ 2 + u2 ^ 2 = 1)
    (hv : v0 ^ 2 + v1 ^ 2 + v2 ^ 2 = 1)
    (huv : u0 * v0 + u1 * v1 + u2 * v2 = 0) :
    (w0 * u0 + w1 * u1 + w2 * u2) ^ 2 + (w0 * v0 + w1 * v1 + w2 * v2) ^ 2 ≤
      w0 ^ 2 + w1 ^ 2 + w2 ^ 2 := by
  set s1 := w0 * u0 + w1 * u1 + w2 * u2
  set s2 := w0 * v0 + w1 * v1 + w2 * v2
  have hsq : 0 ≤ (w0 - s1 * u0 - s2 * v0) ^ 2 + (w1 - s1 * u1 - s2 * v1) ^ 2 +
      (w2 - s1 * u2 - s2 * v2) ^ 2 := by positivity
  have hid : (w0 - s1 * u0 - s2 * v0) ^ 2 + (w1 - s1 * u1 - s2 * v1) ^ 2 +
      (w2 - s1 * u2 - s2 * v2) ^ 2 =
      w0 ^ 2 + w1 ^ 2 + w2 ^ 2 - s1 ^ 2 - s2 ^ 2 +
      s1 ^ 2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2 - 1) +
      s2 ^ 2 * (v0 ^ 2 + v1 ^ 2 + v2 ^ 2 - 1) +
      2 * s1 * s2 * (u0 * v0 + u1 * v1 + u2 * v2) := by
    dsimp only [s1, s2]
    ring
  rw [hu, hv, huv] at hid
  linarith

private lemma abs_istar_le_one (x y m11 m12 m21 m22 : ℝ)
    (hxy : x ^ 2 + y ^ 2 ≤ 1)
    (hm1 : m11 ^ 2 + m12 ^ 2 ≤ 1)
    (hm2 : m11 ^ 2 + m21 ^ 2 ≤ 1)
    (hm3 : m22 ^ 2 ≤ 1) :
    |x * m11 - (x * m22) * (y * m12) * (y * m21)| ≤ 1 := by
  set ax := |x|
  set p := |m11|
  set q := |m22|
  set r := |m12|
  set s := |m21|
  have hax0 : 0 ≤ ax := abs_nonneg x
  have hp0 : 0 ≤ p := abs_nonneg m11
  have hq0 : 0 ≤ q := abs_nonneg m22
  have hr0 : 0 ≤ r := abs_nonneg m12
  have hs0 : 0 ≤ s := abs_nonneg m21
  have hax2 : ax ^ 2 + y ^ 2 ≤ 1 := by simpa [ax] using hxy
  have hax1 : ax ≤ 1 := by nlinarith
  have hp2r2 : p ^ 2 + r ^ 2 ≤ 1 := by simpa [p, r] using hm1
  have hp2s2 : p ^ 2 + s ^ 2 ≤ 1 := by simpa [p, s] using hm2
  have hq2 : q ^ 2 ≤ 1 := by simpa [q] using hm3
  have hq1 : q ≤ 1 := by nlinarith
  have hp1 : p ≤ 1 := by nlinarith
  have hrs : r * s ≤ 1 - p ^ 2 := by
    have h1 : r ^ 2 ≤ 1 - p ^ 2 := by linarith
    have h2 : s ^ 2 ≤ 1 - p ^ 2 := by linarith
    have h3 : (r * s) ^ 2 ≤ (1 - p ^ 2) ^ 2 := by nlinarith
    nlinarith
  have hqrs : q * r * s ≤ 1 - p ^ 2 := by
    have h1 : q * (r * s) ≤ 1 * (1 - p ^ 2) :=
      mul_le_mul hq1 hrs (by positivity) (by linarith)
    linarith
  have htri : |x * m11 - (x * m22) * (y * m12) * (y * m21)| ≤
      ax * (p + y ^ 2 * (q * r * s)) := by
    have hfac : x * m11 - (x * m22) * (y * m12) * (y * m21) =
        x * (m11 - y ^ 2 * (m22 * m12 * m21)) := by ring
    rw [hfac, abs_mul]
    apply mul_le_mul_of_nonneg_left _ hax0
    have h1 := abs_sub m11 (y ^ 2 * (m22 * m12 * m21))
    have h2 : |y ^ 2 * (m22 * m12 * m21)| = y ^ 2 * (q * r * s) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y)]
    linarith
  have hstep : ax * (p + y ^ 2 * (q * r * s)) ≤ ax * (p + (1 - ax ^ 2) * (1 - p ^ 2)) := by
    apply mul_le_mul_of_nonneg_left _ hax0
    have hy : y ^ 2 ≤ 1 - ax ^ 2 := by linarith
    have hnn : 0 ≤ q * r * s := by positivity
    nlinarith
  have hmain : ax * (p + (1 - ax ^ 2) * (1 - p ^ 2)) ≤ 1 := by
    by_cases h : ax ≤ 4 / 5
    · have h0 : (1 - ax ^ 2) * (1 - p ^ 2) ≤ 1 - p ^ 2 := by
        have h1p : 0 ≤ 1 - p ^ 2 := by nlinarith
        nlinarith
      have h1 : p + (1 - ax ^ 2) * (1 - p ^ 2) ≤ 5 / 4 := by
        nlinarith [sq_nonneg (p - 1 / 2)]
      nlinarith
    · push Not at h
      have h1 : 1 - ax ^ 2 ≤ 1 / 2 := by nlinarith
      have h2 : (1 - ax ^ 2) * (1 - p ^ 2) ≤ 1 - p := by nlinarith
      nlinarith
  linarith

private def dirX : WZWGHZ.Direction := ![1, 0, 0]
private def dirY : WZWGHZ.Direction := ![0, 1, 0]

private lemma norm_toLp_eq_one (u : WZWGHZ.Direction)
    (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1) :
    ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three]
    linarith
  exact (sq_eq_one_iff.mp hsq).resolve_right (by linarith [norm_nonneg (WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))])

private lemma orthonormal_dirX_dirY :
    Orthonormal ℝ (![WithLp.toLp 2 dirX, WithLp.toLp 2 dirY] :
      Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact norm_toLp_eq_one dirX (by simp [dirX])
    · exact norm_toLp_eq_one dirY (by simp [dirY])
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [PiLp.inner_apply]
      simp [dirX, dirY, Fin.sum_univ_three, RCLike.inner_apply]
    · rw [PiLp.inner_apply]
      simp [dirX, dirY, Fin.sum_univ_three, RCLike.inner_apply]
    · exact absurd rfl hij

private lemma orthonormal_dirY_dirX :
    Orthonormal ℝ (![WithLp.toLp 2 dirY, WithLp.toLp 2 dirX] :
      Fin 2 → EuclideanSpace ℝ (Fin 3)) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact norm_toLp_eq_one dirY (by simp [dirY])
    · exact norm_toLp_eq_one dirX (by simp [dirX])
  · fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · rw [PiLp.inner_apply]
      simp [dirX, dirY, Fin.sum_univ_three, RCLike.inner_apply]
    · rw [PiLp.inner_apply]
      simp [dirX, dirY, Fin.sum_univ_three, RCLike.inner_apply]
    · exact absurd rfl hij

private noncomputable def rankOneMat (v : WZWGHZ.ThreeQubits → ℂ) :
    Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ :=
  let M : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ :=
    Matrix.of (fun i j => if i = (0, (0, 0)) then star (v j) else 0)
  Matrix.conjTranspose M * M

private lemma rankOneMat_apply (v : WZWGHZ.ThreeQubits → ℂ)
    (i j : WZWGHZ.ThreeQubits) :
    rankOneMat v i j = v i * star (v j) := by
  simp [rankOneMat, Matrix.mul_apply]

private noncomputable def vec0 : WZWGHZ.ThreeQubits → ℂ
  | (0, (1, 1)) => (1 / 2 : ℂ)
  | (1, (0, 0)) => (1 / 2 : ℂ)
  | _ => 0

private noncomputable def vec1 : WZWGHZ.ThreeQubits → ℂ
  | (0, (0, 0)) => (1 / 2 : ℂ)
  | (1, (1, 1)) => (1 / 2 : ℂ)
  | _ => 0

private noncomputable def vec2 : WZWGHZ.ThreeQubits → ℂ
  | (0, (1, 0)) => (1 / 2 : ℂ)
  | (1, (0, 1)) => -(1 / 2 : ℂ)
  | _ => 0

private noncomputable def vec3 : WZWGHZ.ThreeQubits → ℂ
  | (0, (0, 1)) => (1 / 2 : ℂ)
  | (1, (1, 0)) => -(1 / 2 : ℂ)
  | _ => 0

private noncomputable def rho1 : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ :=
  rankOneMat vec1 + rankOneMat vec0

private noncomputable def rho2 : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ :=
  rankOneMat vec2 + rankOneMat vec0

private noncomputable def rho3 : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ :=
  rankOneMat vec3 + rankOneMat vec0

private lemma rankOneMat_dotProduct (v x : WZWGHZ.ThreeQubits → ℂ) :
    star x ⬝ᵥ (rankOneMat v).mulVec x =
      ((Complex.normSq (∑ i, star (x i) * v i) : ℝ) : ℂ) := by
  have h1 : star x ⬝ᵥ (rankOneMat v).mulVec x =
      (∑ i, star (x i) * v i) * star (∑ j, star (x j) * v j) := by
    simp only [dotProduct, Matrix.mulVec, rankOneMat_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h1]
  exact Complex.mul_conj (∑ i, star (x i) * v i)

private lemma rankOneMat_add_isDensity (u v : WZWGHZ.ThreeQubits → ℂ)
    (htr : Matrix.trace (rankOneMat u + rankOneMat v) = 1) :
    WZWGHZ.IsDensity (rankOneMat u + rankOneMat v) := by
  refine ⟨?_, htr⟩
  let : PartialOrder ℂ := Complex.partialOrder
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, rankOneMat_apply, mul_comm]
  · intro x
    have hmul : star x ⬝ᵥ (rankOneMat u + rankOneMat v).mulVec x =
        (((Complex.normSq (∑ i, star (x i) * u i) +
          Complex.normSq (∑ i, star (x i) * v i) : ℝ) : ℂ)) := by
      rw [Matrix.add_mulVec, dotProduct_add, rankOneMat_dotProduct, rankOneMat_dotProduct]
      push_cast
      rfl
    rw [hmul, Complex.le_def]
    exact ⟨by simpa using add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _), by simp⟩

private lemma isDensity_rho1 : WZWGHZ.IsDensity rho1 := by
  apply rankOneMat_add_isDensity
  simp [Matrix.trace, Matrix.diag, rankOneMat_apply, vec0, vec1,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_ofNat]
  norm_num

private lemma isDensity_rho2 : WZWGHZ.IsDensity rho2 := by
  apply rankOneMat_add_isDensity
  simp [Matrix.trace, Matrix.diag, rankOneMat_apply, vec0, vec2,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_ofNat]
  norm_num

private lemma isDensity_rho3 : WZWGHZ.IsDensity rho3 := by
  apply rankOneMat_add_isDensity
  simp [Matrix.trace, Matrix.diag, rankOneMat_apply, vec0, vec3,
    Fintype.sum_prod_type, Fin.sum_univ_two, Complex.conj_ofNat]
  norm_num

private lemma E_rho1 (a b c : WZWGHZ.Direction) :
    WZWGHZ.E rho1 a b c = a 0 * (b 0 * c 0 - b 1 * c 1) := by
  simp [WZWGHZ.E, WZWGHZ.expect, WZWGHZ.observable, WZWGHZ.spin, rho1,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMat_apply, vec0, vec1,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma E_rho2 (a b c : WZWGHZ.Direction) :
    WZWGHZ.E rho2 a b c = c 1 * (a 1 * b 0 - a 0 * b 1) := by
  simp [WZWGHZ.E, WZWGHZ.expect, WZWGHZ.observable, WZWGHZ.spin, rho2,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMat_apply, vec0, vec2,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma E_rho3 (a b c : WZWGHZ.Direction) :
    WZWGHZ.E rho3 a b c = b 1 * (a 1 * c 0 - a 0 * c 1) := by
  simp [WZWGHZ.E, WZWGHZ.expect, WZWGHZ.observable, WZWGHZ.spin, rho3,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, rankOneMat_apply, vec0, vec3,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

private lemma EGHZ_rho1_le : WZWGHZ.EGHZ rho1 ≤ 1 / 2 := by
  unfold WZWGHZ.EGHZ
  have hsup : sSup (WZWGHZ.values rho1) ≤ 1 := by
    apply csSup_le
    · refine ⟨|WZWGHZ.Istar rho1 dirX dirY dirX dirY dirX dirY|,
        dirX, dirY, dirX, dirY, dirX, dirY,
        orthonormal_dirX_dirY, orthonormal_dirX_dirY, orthonormal_dirX_dirY, rfl⟩
    · rintro v ⟨a1, a2, b1, b2, c1, c2, ha, hb, hc, rfl⟩
      rcases ortho_coords a1 a2 ha with ⟨ha1, ha2, ha12⟩
      rcases ortho_coords b1 b2 hb with ⟨hb1, hb2, hb12⟩
      rcases ortho_coords c1 c2 hc with ⟨hc1, hc2, hc12⟩
      have hxy : a1 0 ^ 2 + a2 0 ^ 2 ≤ 1 := by
        have := bessel_pair 1 0 0 (a1 0) (a1 1) (a1 2) (a2 0) (a2 1) (a2 2) ha1 ha2 ha12
        linarith
      have hm1 : (b1 0 * c1 0 - b1 1 * c1 1) ^ 2 + (b1 0 * c2 0 - b1 1 * c2 1) ^ 2 ≤ 1 := by
        have := bessel_pair (b1 0) (-b1 1) 0 (c1 0) (c1 1) (c1 2) (c2 0) (c2 1) (c2 2) hc1 hc2 hc12
        nlinarith
      have hm2 : (b1 0 * c1 0 - b1 1 * c1 1) ^ 2 + (b2 0 * c1 0 - b2 1 * c1 1) ^ 2 ≤ 1 := by
        have := bessel_pair (c1 0) (-c1 1) 0 (b1 0) (b1 1) (b1 2) (b2 0) (b2 1) (b2 2) hb1 hb2 hb12
        nlinarith
      have hm3 : (b2 0 * c2 0 - b2 1 * c2 1) ^ 2 ≤ 1 := by
        have hcs : (b2 0 * c2 0 - b2 1 * c2 1) ^ 2 ≤
            (b2 0 ^ 2 + b2 1 ^ 2) * (c2 0 ^ 2 + c2 1 ^ 2) := by
          have : 0 ≤ (b2 0 * c2 1 + b2 1 * c2 0) ^ 2 := sq_nonneg _
          nlinarith
        nlinarith
      have hist : WZWGHZ.Istar rho1 a1 a2 b1 b2 c1 c2 =
          a1 0 * (b1 0 * c1 0 - b1 1 * c1 1) -
            (a1 0 * (b2 0 * c2 0 - b2 1 * c2 1)) *
            (a2 0 * (b1 0 * c2 0 - b1 1 * c2 1)) *
            (a2 0 * (b2 0 * c1 0 - b2 1 * c1 1)) := by
        unfold WZWGHZ.Istar
        rw [E_rho1, E_rho1, E_rho1, E_rho1]
      rw [hist]
      exact abs_istar_le_one (a1 0) (a2 0)
        (b1 0 * c1 0 - b1 1 * c1 1) (b1 0 * c2 0 - b1 1 * c2 1)
        (b2 0 * c1 0 - b2 1 * c1 1) (b2 0 * c2 0 - b2 1 * c2 1)
        hxy hm1 hm2 hm3
  linarith

private lemma EGHZ_rho2_le : WZWGHZ.EGHZ rho2 ≤ 1 / 2 := by
  unfold WZWGHZ.EGHZ
  have hsup : sSup (WZWGHZ.values rho2) ≤ 1 := by
    apply csSup_le
    · refine ⟨|WZWGHZ.Istar rho2 dirX dirY dirX dirY dirX dirY|,
        dirX, dirY, dirX, dirY, dirX, dirY,
        orthonormal_dirX_dirY, orthonormal_dirX_dirY, orthonormal_dirX_dirY, rfl⟩
    · rintro v ⟨a1, a2, b1, b2, c1, c2, ha, hb, hc, rfl⟩
      rcases ortho_coords a1 a2 ha with ⟨ha1, ha2, ha12⟩
      rcases ortho_coords b1 b2 hb with ⟨hb1, hb2, hb12⟩
      rcases ortho_coords c1 c2 hc with ⟨hc1, hc2, hc12⟩
      have hxy : c1 1 ^ 2 + c2 1 ^ 2 ≤ 1 := by
        have := bessel_pair 0 1 0 (c1 0) (c1 1) (c1 2) (c2 0) (c2 1) (c2 2) hc1 hc2 hc12
        linarith
      have hm1 : (a1 1 * b1 0 - a1 0 * b1 1) ^ 2 + (a1 1 * b2 0 - a1 0 * b2 1) ^ 2 ≤ 1 := by
        have := bessel_pair (a1 1) (-a1 0) 0 (b1 0) (b1 1) (b1 2) (b2 0) (b2 1) (b2 2) hb1 hb2 hb12
        nlinarith
      have hm2 : (a1 1 * b1 0 - a1 0 * b1 1) ^ 2 + (a2 1 * b1 0 - a2 0 * b1 1) ^ 2 ≤ 1 := by
        have := bessel_pair (-b1 1) (b1 0) 0 (a1 0) (a1 1) (a1 2) (a2 0) (a2 1) (a2 2) ha1 ha2 ha12
        nlinarith
      have hm3 : (a2 1 * b2 0 - a2 0 * b2 1) ^ 2 ≤ 1 := by
        have hcs : (a2 1 * b2 0 - a2 0 * b2 1) ^ 2 ≤
            (a2 0 ^ 2 + a2 1 ^ 2) * (b2 0 ^ 2 + b2 1 ^ 2) := by
          have : 0 ≤ (a2 0 * b2 0 + a2 1 * b2 1) ^ 2 := sq_nonneg _
          nlinarith
        nlinarith
      have hist : WZWGHZ.Istar rho2 a1 a2 b1 b2 c1 c2 =
          c1 1 * (a1 1 * b1 0 - a1 0 * b1 1) -
            (c1 1 * (a2 1 * b2 0 - a2 0 * b2 1)) *
            (c2 1 * (a1 1 * b2 0 - a1 0 * b2 1)) *
            (c2 1 * (a2 1 * b1 0 - a2 0 * b1 1)) := by
        unfold WZWGHZ.Istar
        rw [E_rho2, E_rho2, E_rho2, E_rho2]
        ring
      rw [hist]
      exact abs_istar_le_one (c1 1) (c2 1)
        (a1 1 * b1 0 - a1 0 * b1 1) (a1 1 * b2 0 - a1 0 * b2 1)
        (a2 1 * b1 0 - a2 0 * b1 1) (a2 1 * b2 0 - a2 0 * b2 1)
        hxy hm1 hm2 hm3
  linarith

private lemma EGHZ_rho3_le : WZWGHZ.EGHZ rho3 ≤ 1 / 2 := by
  unfold WZWGHZ.EGHZ
  have hsup : sSup (WZWGHZ.values rho3) ≤ 1 := by
    apply csSup_le
    · refine ⟨|WZWGHZ.Istar rho3 dirX dirY dirX dirY dirX dirY|,
        dirX, dirY, dirX, dirY, dirX, dirY,
        orthonormal_dirX_dirY, orthonormal_dirX_dirY, orthonormal_dirX_dirY, rfl⟩
    · rintro v ⟨a1, a2, b1, b2, c1, c2, ha, hb, hc, rfl⟩
      rcases ortho_coords a1 a2 ha with ⟨ha1, ha2, ha12⟩
      rcases ortho_coords b1 b2 hb with ⟨hb1, hb2, hb12⟩
      rcases ortho_coords c1 c2 hc with ⟨hc1, hc2, hc12⟩
      have hxy : b1 1 ^ 2 + b2 1 ^ 2 ≤ 1 := by
        have := bessel_pair 0 1 0 (b1 0) (b1 1) (b1 2) (b2 0) (b2 1) (b2 2) hb1 hb2 hb12
        linarith
      have hm1 : (a1 1 * c1 0 - a1 0 * c1 1) ^ 2 + (a1 1 * c2 0 - a1 0 * c2 1) ^ 2 ≤ 1 := by
        have := bessel_pair (a1 1) (-a1 0) 0 (c1 0) (c1 1) (c1 2) (c2 0) (c2 1) (c2 2) hc1 hc2 hc12
        nlinarith
      have hm2 : (a1 1 * c1 0 - a1 0 * c1 1) ^ 2 + (a2 1 * c1 0 - a2 0 * c1 1) ^ 2 ≤ 1 := by
        have := bessel_pair (-c1 1) (c1 0) 0 (a1 0) (a1 1) (a1 2) (a2 0) (a2 1) (a2 2) ha1 ha2 ha12
        nlinarith
      have hm3 : (a2 1 * c2 0 - a2 0 * c2 1) ^ 2 ≤ 1 := by
        have hcs : (a2 1 * c2 0 - a2 0 * c2 1) ^ 2 ≤
            (a2 0 ^ 2 + a2 1 ^ 2) * (c2 0 ^ 2 + c2 1 ^ 2) := by
          have : 0 ≤ (a2 0 * c2 0 + a2 1 * c2 1) ^ 2 := sq_nonneg _
          nlinarith
        nlinarith
      have hist : WZWGHZ.Istar rho3 a1 a2 b1 b2 c1 c2 =
          b1 1 * (a1 1 * c1 0 - a1 0 * c1 1) -
            (b1 1 * (a2 1 * c2 0 - a2 0 * c2 1)) *
            (b2 1 * (a1 1 * c2 0 - a1 0 * c2 1)) *
            (b2 1 * (a2 1 * c1 0 - a2 0 * c1 1)) := by
        unfold WZWGHZ.Istar
        rw [E_rho3, E_rho3, E_rho3, E_rho3]
        ring
      rw [hist]
      exact abs_istar_le_one (b1 1) (b2 1)
        (a1 1 * c1 0 - a1 0 * c1 1) (a1 1 * c2 0 - a1 0 * c2 1)
        (a2 1 * c1 0 - a2 0 * c1 1) (a2 1 * c2 0 - a2 0 * c2 1)
        hxy hm1 hm2 hm3
  linarith

private noncomputable def rhoMix : Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ :=
  (1 / 3 : ℝ) • rho1 + (1 / 3 : ℝ) • rho2 + (1 / 3 : ℝ) • rho3

private lemma E_rhoMix (a b c : WZWGHZ.Direction) :
    WZWGHZ.E rhoMix a b c =
      (1 / 3 : ℝ) * (WZWGHZ.E rho1 a b c + WZWGHZ.E rho2 a b c + WZWGHZ.E rho3 a b c) := by
  unfold WZWGHZ.E WZWGHZ.expect rhoMix
  rw [mul_add, mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul]
  rw [Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

private lemma abs_mul_sub_le_two (u0 u1 v0 v1 w : ℝ)
    (hu0 : |u0| ≤ 1) (hu1 : |u1| ≤ 1) (hv0 : |v0| ≤ 1) (hv1 : |v1| ≤ 1) (hw : |w| ≤ 1) :
    |w * (u0 * v0 - u1 * v1)| ≤ 2 := by
  rw [abs_mul]
  have h1 : |u0 * v0| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg u0, abs_nonneg v0]
  have h2 : |u1 * v1| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg u1, abs_nonneg v1]
  have h3 : |u0 * v0 - u1 * v1| ≤ 2 := by
    linarith [abs_sub (u0 * v0) (u1 * v1)]
  nlinarith [abs_nonneg w, abs_nonneg (u0 * v0 - u1 * v1)]

private lemma abs_E_rhoMix_le (a b c : WZWGHZ.Direction)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1)
    (hc : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1) :
    |WZWGHZ.E rhoMix a b c| ≤ 2 := by
  rw [E_rhoMix, E_rho1, E_rho2, E_rho3]
  have ha0 : |a 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have ha1 : |a 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hb0 : |b 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hb1 : |b 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hc0 : |c 0| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have hc1 : |c 1| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith
  have h1 := abs_mul_sub_le_two (b 0) (b 1) (c 0) (c 1) (a 0) hb0 hb1 hc0 hc1 ha0
  have h2 := abs_mul_sub_le_two (a 1) (a 0) (b 0) (b 1) (c 1) ha1 ha0 hb0 hb1 hc1
  have h3 := abs_mul_sub_le_two (a 1) (a 0) (c 0) (c 1) (b 1) ha1 ha0 hc0 hc1 hb1
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  have hsum := abs_add_le (a 0 * (b 0 * c 0 - b 1 * c 1) + c 1 * (a 1 * b 0 - a 0 * b 1))
    (b 1 * (a 1 * c 0 - a 0 * c 1))
  have hsum2 := abs_add_le (a 0 * (b 0 * c 0 - b 1 * c 1)) (c 1 * (a 1 * b 0 - a 0 * b 1))
  linarith

private lemma bddAbove_values_rhoMix : BddAbove (WZWGHZ.values rhoMix) := by
  refine ⟨10, ?_⟩
  rintro v ⟨a1, a2, b1, b2, c1, c2, ha, hb, hc, rfl⟩
  rcases ortho_coords a1 a2 ha with ⟨ha1, ha2, _⟩
  rcases ortho_coords b1 b2 hb with ⟨hb1, hb2, _⟩
  rcases ortho_coords c1 c2 hc with ⟨hc1, hc2, _⟩
  have h1 := abs_E_rhoMix_le a1 b1 c1 ha1 hb1 hc1
  have h2 := abs_E_rhoMix_le a1 b2 c2 ha1 hb2 hc2
  have h3 := abs_E_rhoMix_le a2 b1 c2 ha2 hb1 hc2
  have h4 := abs_E_rhoMix_le a2 b2 c1 ha2 hb2 hc1
  unfold WZWGHZ.Istar
  have h23 : |WZWGHZ.E rhoMix a1 b2 c2 * WZWGHZ.E rhoMix a2 b1 c2| ≤ 4 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (WZWGHZ.E rhoMix a1 b2 c2), abs_nonneg (WZWGHZ.E rhoMix a2 b1 c2)]
  have h234 : |WZWGHZ.E rhoMix a1 b2 c2 * WZWGHZ.E rhoMix a2 b1 c2 * WZWGHZ.E rhoMix a2 b2 c1| ≤ 8 := by
    rw [abs_mul]
    nlinarith [abs_nonneg (WZWGHZ.E rhoMix a1 b2 c2 * WZWGHZ.E rhoMix a2 b1 c2),
      abs_nonneg (WZWGHZ.E rhoMix a2 b2 c1)]
  linarith [abs_sub (WZWGHZ.E rhoMix a1 b1 c1)
    (WZWGHZ.E rhoMix a1 b2 c2 * WZWGHZ.E rhoMix a2 b1 c2 * WZWGHZ.E rhoMix a2 b2 c1)]

private lemma EGHZ_rhoMix_ge : 14 / 27 ≤ WZWGHZ.EGHZ rhoMix := by
  unfold WZWGHZ.EGHZ
  have hmem : (28 / 27 : ℝ) ∈ WZWGHZ.values rhoMix := by
    refine ⟨dirX, dirY, dirY, dirX, dirY, dirX,
      orthonormal_dirX_dirY, orthonormal_dirY_dirX, orthonormal_dirY_dirX, ?_⟩
    unfold WZWGHZ.Istar
    rw [E_rhoMix, E_rhoMix, E_rhoMix, E_rhoMix]
    simp only [E_rho1, E_rho2, E_rho3, dirX, dirY, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hle : (28 / 27 : ℝ) ≤ sSup (WZWGHZ.values rhoMix) :=
    le_csSup bddAbove_values_rhoMix hmem
  linarith

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let p : Fin 3 → ℝ := fun _ => 1 / 3
  let ρ : Fin 3 → Matrix WZWGHZ.ThreeQubits WZWGHZ.ThreeQubits ℂ := ![rho1, rho2, rho3]
  have hdens : ∀ i : Fin 3, WZWGHZ.IsDensity (ρ i) := by
    intro i
    fin_cases i
    · exact isDensity_rho1
    · exact isDensity_rho2
    · exact isDensity_rho3
  have hp0 : ∀ i : Fin 3, 0 ≤ p i := by
    intro i
    norm_num [p]
  have hpsum : ∑ i : Fin 3, p i = 1 := by
    simp [p]
  have hineq := h 3 p ρ hdens hp0 hpsum
  have hmix : (∑ i : Fin 3, p i • ρ i) = rhoMix := by
    simp [p, ρ, rhoMix, Fin.sum_univ_three, add_assoc]
  rw [hmix] at hineq
  have hrhs : (∑ i : Fin 3, p i * WZWGHZ.EGHZ (ρ i)) ≤ 1 / 2 := by
    simp only [p, ρ, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    have h1 := EGHZ_rho1_le
    have h2 := EGHZ_rho2_le
    have h3 := EGHZ_rho3_le
    linarith
  have hlhs := EGHZ_rhoMix_ge
  linarith
