import QubitPure

open scoped BigOperators ComplexOrder

namespace TsallisEquality

lemma qubit_normal_form (A : Mat 2) (hA : density A) :
    A=qubitMat (A 0 0).re (A 0 1) ∧ 0 ≤ (A 0 0).re ∧ (A 0 0).re ≤ 1 ∧
      Complex.normSq (A 0 1) ≤ (A 0 0).re*(1-(A 0 0).re) := by
  have hherm : A.conjTranspose=A := hA.1.isHermitian
  have h00 : star (A 0 0)=A 0 0 := congrArg (fun M : Mat 2 => M 0 0) hherm
  have h11 : star (A 1 1)=A 1 1 := congrArg (fun M : Mat 2 => M 1 1) hherm
  have h10 : star (A 0 1)=A 1 0 := congrArg (fun M : Mat 2 => M 1 0) hherm
  have htr : A 0 0+A 1 1=1 := by simpa [Matrix.trace,Fin.sum_univ_two] using hA.2
  have h00r : A 0 0=((A 0 0).re:ℂ) := by
    apply Complex.ext
    · simp
    · have h := congrArg Complex.im h00
      simp at h ⊢
      linarith
  have h11r : A 1 1=((1-(A 0 0).re : ℝ):ℂ) := by
    rw [h00r] at htr
    push_cast
    linear_combination htr
  have hform : A=qubitMat (A 0 0).re (A 0 1) := by
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [qubitMat] using h00r
    · simp [qubitMat]
    · simpa [qubitMat] using h10.symm
    · simpa [qubitMat] using h11r
  have h0 : 0 ≤ (A 0 0).re := (Complex.nonneg_iff.mp (hA.1.diag_nonneg (i:=0))).1
  have h1 : (A 0 0).re ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (hA.1.diag_nonneg (i:=1))).1
    rw [h11r,Complex.ofReal_re] at h
    linarith
  have hdet := (Complex.nonneg_iff.mp hA.1.det_nonneg).1
  rw [Matrix.det_fin_two,h00r,h11r,←h10] at hdet
  have hz : A 0 1 * star (A 0 1)=(Complex.normSq (A 0 1):ℂ) := Complex.mul_conj _
  rw [hz,←Complex.ofReal_mul,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_re] at hdet
  exact ⟨hform,h0,h1,by linarith⟩

lemma qubit_purity (a : ℝ) (z : ℂ) :
    (Matrix.trace (qubitMat a z*qubitMat a z)).re=a^2+(1-a)^2+2*Complex.normSq z := by
  simp [Matrix.trace,Fin.sum_univ_two,qubitMat,Complex.mul_re,Complex.normSq_apply]
  ring

lemma qubit_swapped (A B : Mat 2) (hA : density A) (hB : density B) (hne : A≠B)
    (hpur : (Matrix.trace (A*A)).re=(Matrix.trace (B*B)).re) (hoff : A 0 1=B 0 1) :
    ∃ a : ℝ, ∃ z : ℂ, 0 ≤ a ∧ a≤1 ∧ Complex.normSq z≤a*(1-a) ∧
      A=qubitMat a z ∧ B=qubitMat (1-a) z := by
  obtain ⟨ha,ha0,ha1,haz⟩ := qubit_normal_form A hA
  obtain ⟨hb,hb0,hb1,hbz⟩ := qubit_normal_form B hB
  let a := (A 0 0).re
  let b := (B 0 0).re
  let z := A 0 1
  have ha' : A=qubitMat a z := ha
  have hb' : B=qubitMat b z := by rw [hb,← hoff]
  have hab : a≠b := by
    intro h
    apply hne
    rw [ha',hb',h]
  rw [ha',hb',qubit_purity,qubit_purity] at hpur
  have hfac : (a-b)*(a+b-1)=0 := by nlinarith
  have hsum : a+b=1 := sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hab))
  have hswap : b=1-a := by linarith
  exact ⟨a,z,ha0,ha1,haz,ha',by rw [hb',hswap]⟩

end TsallisEquality
