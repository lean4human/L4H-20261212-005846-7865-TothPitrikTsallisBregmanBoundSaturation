import DivergenceGap

open scoped BigOperators ComplexOrder Topology
open Filter Set

namespace TsallisEquality
namespace SpectralState

variable {d : ℕ} {κ : Type*} [Fintype κ]

lemma mode_limit (a b c t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*((a-b)^2*c/modeDenom n t a b)) atTop (𝓝 ((a-b)^2*c)) := by
  have h := (tendsto_natCast_div_add_atTop (t*a+(1-t)*b)).const_mul ((a-b)^2*c)
  rw [mul_one] at h
  apply h.congr
  intro n
  unfold modeDenom
  rw [add_assoc]
  ring

lemma resolvent_limit_modes (P Q : SpectralState d) (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*resolvent P Q n t) atTop
      (𝓝 (∑ i, ∑ j, (P.e i-Q.e j)^2*Complex.normSq (inner (P.v i) (Q.v j)))) := by
  unfold resolvent resolventModes
  simp_rw [Finset.mul_sum]
  exact tendsto_finsetSum _ (fun i _ => tendsto_finsetSum _ (fun j _ =>
    mode_limit (P.e i) (Q.e j) (Complex.normSq (inner (P.v i) (Q.v j))) t))

lemma modes_square (P Q : SpectralState d) :
    (∑ i, ∑ j, (P.e i-Q.e j)^2*Complex.normSq (inner (P.v i) (Q.v j))) =
      hsInner (P.mat-Q.mat) (P.mat-Q.mat) := by
  rw [← hsInner_basis_invariant (basisMat P.v) (basisMat Q.v) _ _
    (basis_right_unitary P.v P.orthonormal) (basis_right_unitary Q.v Q.orthonormal),hsInner_self]
  change _ = ∑ i, ∑ j, Complex.normSq (basisTransform (basisMat P.v) (basisMat Q.v) (P.mat-Q.mat) i j)
  unfold mat
  simp_rw [difference_mode_norm P.v Q.v P.e Q.e P.orthonormal Q.orthonormal]

lemma resolvent_limit (P Q : SpectralState d) (t : ℝ) :
    Tendsto (fun n : ℕ => (n:ℝ)*resolvent P Q n t) atTop
      (𝓝 (hsInner (P.mat-Q.mat) (P.mat-Q.mat))) := by
  simpa only [modes_square] using resolvent_limit_modes P Q t

theorem resolvent_equality_quadratic (w : κ → ℝ) (P Q : SpectralState d) (a b : κ → SpectralState d) (t : ℝ)
    (he : ∀ s : ℝ, 0 < s → (∑ k, w k * resolvent (a k) (b k) s t) - resolvent P Q s t = 0) :
    (∑ k, w k * hsInner ((a k).mat-(b k).mat) ((a k).mat-(b k).mat)) =
      hsInner (P.mat-Q.mat) (P.mat-Q.mat) := by
  have h1 : Tendsto (fun n : ℕ => ∑ k, w k*((n:ℝ)*resolvent (a k) (b k) n t)) atTop
      (𝓝 (∑ k, w k * hsInner ((a k).mat-(b k).mat) ((a k).mat-(b k).mat))) :=
    tendsto_finsetSum _ (fun k _ => (resolvent_limit (a k) (b k) t).const_mul (w k))
  have h2 := resolvent_limit P Q t
  have heq : (fun n : ℕ => ∑ k, w k*((n:ℝ)*resolvent (a k) (b k) n t)) =ᶠ[atTop]
      fun n => (n:ℝ)*resolvent P Q n t := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have h := sub_eq_zero.mp (he n (by exact_mod_cast hn))
    rw [← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  exact tendsto_nhds_unique (h1.congr' heq) h2

theorem divergence_equality_quadratic (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k, w k = 1)
    (P Q : SpectralState d) (a b : κ → SpectralState d)
    (hP : average w (fun k => (a k).mat) = P.mat)
    (hQ : average w (fun k => (b k).mat) = Q.mat)
    (q : ℝ) (hq : q ∈ Ioo 1 2)
    (he : (∑ k, w k * divergence q (a k) (b k)) = divergence q P Q) :
    (∑ k, w k * hsInner ((a k).mat-(b k).mat) ((a k).mat-(b k).mat)) =
      hsInner (P.mat-Q.mat) (P.mat-Q.mat) := by
  apply resolvent_equality_quadratic w P Q a b (1/2)
  intro s hs
  exact (divergence_gap w hw hsum P Q a b hP hQ q hq).2 (sub_eq_zero.mpr he) s (1/2) hs (by norm_num)

end SpectralState
end TsallisEquality
