import SpectralState

open scoped BigOperators ComplexOrder

namespace TsallisEquality

variable {d : ℕ} {κ : Type*} [Fintype κ]

namespace SpectralState

noncomputable def solution (P Q : SpectralState d) (s t : ℝ) : Mat d :=
  modeSolution (basisMat P.v) (basisMat Q.v) P.e Q.e s t (P.mat-Q.mat)

noncomputable def resolvent (P Q : SpectralState d) (s t : ℝ) : ℝ :=
  resolventModes P.v Q.v P.e Q.e s t

lemma solve (P Q : SpectralState d) (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    shifted P.mat Q.mat s t (solution P Q s t) = P.mat-Q.mat := by
  unfold solution
  rw [mat,spectral_sum_matrix,mat,spectral_sum_matrix]
  exact modeSolution_solves _ _ _ _ _ _ _ (basis_left_unitary P.v P.orthonormal)
    (basis_right_unitary P.v P.orthonormal) (basis_left_unitary Q.v Q.orthonormal)
    (basis_right_unitary Q.v Q.orthonormal) P.nonneg Q.nonneg hs ht ht'

lemma pos (P Q : SpectralState d) (s t : ℝ) (X : Mat d) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hX : X ≠ 0) : 0 < hsInner X (shifted P.mat Q.mat s t X) := by
  rw [mat,spectral_sum_matrix,mat,spectral_sum_matrix]
  exact shifted_positive _ _ _ _ _ _ _ (basis_left_unitary P.v P.orthonormal)
    (basis_right_unitary P.v P.orthonormal) (basis_left_unitary Q.v Q.orthonormal)
    (basis_right_unitary Q.v Q.orthonormal) P.nonneg Q.nonneg hs ht ht' hX

lemma energy (P Q : SpectralState d) (s t : ℝ) :
    hsInner (P.mat-Q.mat) (solution P Q s t) = resolvent P Q s t :=
  resolvent_modes_energy _ _ _ _ _ _ P.orthonormal Q.orthonormal

lemma shifted_nonneg (P Q : SpectralState d) (s t : ℝ) (X : Mat d) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ hsInner X (shifted P.mat Q.mat s t X) := by
  by_cases hX : X=0
  · simp [hX,hsInner]
  · exact (pos P Q s t X hs ht ht' hX).le

lemma average_sub (w : κ → ℝ) (A B : κ → Mat d) :
    average w (fun k => A k-B k) = average w A - average w B := by
  simp [average,smul_sub,Finset.sum_sub_distrib]

theorem resolvent_gap (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (P Q : SpectralState d) (p r : κ → SpectralState d)
    (hP : average w (fun k => (p k).mat) = P.mat)
    (hQ : average w (fun k => (r k).mat) = Q.mat)
    (s t : ℝ) (hs : 0 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0 ≤ (∑ k, w k * resolvent (p k) (r k) s t) - resolvent P Q s t ∧
      (((∑ k, w k * resolvent (p k) (r k) s t) - resolvent P Q s t) = 0 ↔
        ∀ k, 0 < w k → solution (p k) (r k) s t = solution P Q s t) := by
  let A := fun k => (p k).mat
  let B := fun k => (r k).mat
  let D := fun k => A k - B k
  let X := fun k => solution (p k) (r k) s t
  let Y := solution P Q s t
  have hD : average w D=P.mat-Q.mat := by
    change average w (fun k => (p k).mat-(r k).mat) = _
    rw [average_sub,hP,hQ]
  have hy : shifted (average w A) (average w B) s t Y = average w D := by
    change shifted (average w (fun k => (p k).mat)) (average w (fun k => (r k).mat)) s t Y = _
    rw [hP,hQ,hD]
    exact solve P Q s t hs ht ht'
  have hgap := shifted_ensemble_gap w hsum A B D X Y s t
    (fun k => (p k).hermitian) (fun k => (r k).hermitian)
    (fun k => solve (p k) (r k) s t hs ht ht') hy
  rw [hD] at hgap
  change (∑ k, w k * hsInner ((p k).mat-(r k).mat) (solution (p k) (r k) s t)) -
    hsInner (P.mat-Q.mat) (solution P Q s t) = _ at hgap
  simp_rw [energy] at hgap
  rw [hgap]
  have hn : ∀ k ∈ (Finset.univ : Finset κ),
      0 ≤ w k * hsInner (X k-Y) (shifted (A k) (B k) s t (X k-Y)) := by
    intro k _
    exact mul_nonneg (hw k) (shifted_nonneg (p k) (r k) s t _ hs ht ht')
  refine ⟨Finset.sum_nonneg hn,?_⟩
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  constructor
  · intro h k hk
    have hz := h k (Finset.mem_univ k)
    rcases mul_eq_zero.mp hz with hh | hh
    · exact (ne_of_gt hk hh).elim
    · by_contra hne
      have hp := pos (p k) (r k) s t (X k-Y) hs ht ht' (sub_ne_zero.mpr hne)
      change hsInner (X k-Y) (shifted (p k).mat (r k).mat s t (X k-Y)) = 0 at hh
      linarith
  · intro h k _
    rcases (hw k).eq_or_lt with hh | hk
    · simp [← hh]
    · have hXY : X k=Y := h k hk
      simp [hXY,hsInner]

end SpectralState

end TsallisEquality
