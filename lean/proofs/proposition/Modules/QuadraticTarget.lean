import SpectralQuadratic

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {d n : ℕ}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def spectralPower (A : Mat d) (q : ℝ) (B : Mat d) : Prop :=
  ∃ (basis : Fin d → Fin d → ℂ) (eigenvalues : Fin d → ℝ),
    (∀ i j, inner (basis i) (basis j) = (if i = j then 1 else 0)) ∧
    (∀ i, 0 ≤ eigenvalues i) ∧
    A = ∑ i, (eigenvalues i : ℂ) • proj (basis i) ∧
    B = ∑ i, (Real.rpow (eigenvalues i) q : ℂ) • proj (basis i)

def scaledBregman (A B : Mat d) (q value : ℝ) : Prop :=
  ∃ (Aq Bq Bqm : Mat d),
    spectralPower A q Aq ∧ spectralPower B q Bq ∧
    spectralPower B (q - 1) Bqm ∧
    value = (Matrix.trace Aq).re / q + (q - 1) / q * (Matrix.trace Bq).re -
      (Matrix.trace (A * Bqm)).re

lemma spectral_two {A B : Mat d} (h : spectralPower A 2 B) : B = A * A := by
  obtain ⟨v,e,ho,_,ha,hb⟩ := h
  rw [ha,hb,square_spectral v e ho]

lemma spectral_one {A B : Mat d} (h : spectralPower A 1 B) : B = A := by
  obtain ⟨v,e,_,_,ha,hb⟩ := h
  rw [ha,hb,first_spectral]

theorem quadratic_value {A B : Mat d} {z : ℝ} (hz : scaledBregman A B 2 z) :
    z = (Matrix.trace ((A-B)*(A-B))).re / 2 := by
  obtain ⟨Aq,Bq,Bqm,hA,hB,hBqm,hz⟩ := hz
  have hBqm' : spectralPower B 1 Bqm := by convert hBqm using 1; norm_num
  rw [hz,spectral_two hA,spectral_two hB,spectral_one hBqm']
  convert trace_difference A B using 1; ring

theorem quadratic_ensemble {A B : Mat d} (w : Fin n → ℝ) (x y : Fin n → Fin d → ℂ)
    (hw : ∀ k, 0 ≤ w k) (hs : ∑ k, w k = 1)
    (hx : ∀ k, inner (x k) (x k) = 1) (hy : ∀ k, inner (y k) (y k) = 1)
    (ha : (∑ k, (w k : ℂ) • proj (x k)) = A)
    (hb : (∑ k, (w k : ℂ) • proj (y k)) = B)
    {z : ℝ} (hz : scaledBregman A B 2 z) :
    ((∑ k, w k * (1 - Complex.normSq (inner (x k) (y k)))) = z) ↔
      ∀ k, 0 < w k → proj (x k) - proj (y k) = A - B := by
  have hd : (∑ k, (w k : ℂ) • (proj (x k) - proj (y k))) = A - B := by
    simp only [smul_sub,Finset.sum_sub_distrib,ha,hb]
  have h := pure_pair_equality w x y hw hs hx hy
  dsimp only at h
  rw [hd] at h
  rw [quadratic_value hz]
  exact h

end TsallisEquality
