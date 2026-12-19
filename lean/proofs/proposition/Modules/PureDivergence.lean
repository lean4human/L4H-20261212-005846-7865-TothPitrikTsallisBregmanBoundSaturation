import ResolventLimit

open scoped BigOperators ComplexOrder

namespace TsallisEquality
namespace SpectralState

variable {d : ℕ}

lemma eigen_idempotent (P : SpectralState d) (hP : P.mat*P.mat=P.mat) (i : Fin d) : P.e i=0 ∨ P.e i=1 := by
  have hv : inner (P.v i) (P.v i) = 1 := by simp [P.orthonormal]
  have hnonzero : P.v i ≠ 0 := by
    intro h
    simp [h,inner] at hv
  have hei : P.mat.mulVec (P.v i) = (P.e i : ℂ) • P.v i := eigen_on_basis P.v P.orthonormal _ i
  have hh := congrArg (fun M : Mat d => M.mulVec (P.v i)) hP
  rw [← Matrix.mulVec_mulVec,hei,Matrix.mulVec_smul,hei,smul_smul] at hh
  have hmul : (P.e i : ℂ)*(P.e i : ℂ) = (P.e i : ℂ) := by
    apply (smul_left_injective ℂ hnonzero)
    exact hh
  have hr : P.e i*P.e i=P.e i := by exact_mod_cast hmul
  have hz : P.e i*(P.e i-1)=0 := by nlinarith
  exact (mul_eq_zero.mp hz).imp id sub_eq_zero.mp

lemma pow_idempotent (P : SpectralState d) (q : ℝ) (hq : q>0) (hP : P.mat*P.mat=P.mat) :
    P.powMat q=P.mat := by
  unfold powMat mat
  apply Finset.sum_congr rfl
  intro i _
  rcases eigen_idempotent P hP i with hi | hi
  · simp [hi,Real.zero_rpow (ne_of_gt hq)]
  · simp [hi]

theorem pure_divergence (P Q : SpectralState d) (x y : Fin d → ℂ)
    (hx : inner x x=1) (hy : inner y y=1) (hP : P.mat=proj x) (hQ : Q.mat=proj y)
    (q : ℝ) (hq : 1<q) : divergence q P Q=1-Complex.normSq (inner x y) := by
  have hPi : P.mat*P.mat=P.mat := by rw [hP,proj_idem x hx]
  have hQi : Q.mat*Q.mat=Q.mat := by rw [hQ,proj_idem y hy]
  have hz := divergence_is_scaled q P Q
  have hval : divergence q P Q = (Matrix.trace (P.powMat q)).re/q + (q-1)/q*(Matrix.trace (Q.powMat q)).re -
      (Matrix.trace (P.mat*Q.powMat (q-1))).re :=
    (trace_bregman_modes P.v Q.v P.e Q.e q P.orthonormal Q.orthonormal).symm
  rw [hval,pow_idempotent P q (by linarith) hPi,pow_idempotent Q q (by linarith) hQi,
    pow_idempotent Q (q-1) (by linarith) hQi,hP,hQ,trace_proj x hx,trace_proj y hy,proj_trace]
  simp only [Complex.one_re,Complex.ofReal_re]
  have hn : q ≠ 0 := by linarith
  field_simp
  ring

lemma quadratic_divergence (P Q : SpectralState d) :
    divergence 2 P Q=(Matrix.trace ((P.mat-Q.mat)*(P.mat-Q.mat))).re/2 :=
  quadratic_value (divergence_is_scaled 2 P Q)

end SpectralState
end TsallisEquality
