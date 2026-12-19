import Compression

open scoped BigOperators ComplexOrder

namespace TsallisEquality

noncomputable def qubitMat (a : ℝ) (z : ℂ) : Mat 2 := !![(a:ℂ), z; star z, ((1-a:ℝ):ℂ)]

lemma inner_two (x : Fin 2 → ℂ) : inner x x=↑(Complex.normSq (x 0)+Complex.normSq (x 1)) := by
  rw [inner,Fin.sum_univ_two]
  have h (z : ℂ) : star z*z=(Complex.normSq z:ℂ) := by rw [mul_comm]; exact Complex.mul_conj _
  rw [h,h,Complex.ofReal_add]

lemma qubit_pure (a : ℝ) (z : ℂ) (ha : 0 ≤ a) (ha' : a ≤ 1) (hz : Complex.normSq z=a*(1-a)) :
    ∃ x : Fin 2 → ℂ, inner x x=1 ∧ proj x=qubitMat a z := by
  rcases ha.eq_or_lt with h0 | hp
  · have ha0 : a=0 := h0.symm
    have hz0 : z=0 := Complex.normSq_eq_zero.mp (by simp [hz,ha0])
    refine ⟨![0,1],?_,?_⟩
    · simp [inner_two]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [proj,Matrix.vecMulVec_apply,qubitMat,ha0,hz0]
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr hp
  have hr0 : (r:ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hr
  have hr2 : r*r=a := by rw [←pow_two,Real.sq_sqrt ha]
  have hr2C : (r:ℂ)*(r:ℂ)=(a:ℂ) := by exact_mod_cast hr2
  let x : Fin 2 → ℂ := ![(r:ℂ),star z/(r:ℂ)]
  have hnorm : Complex.normSq (star z/(r:ℂ))=1-a := by
    have hn : Complex.normSq (star z)=Complex.normSq z := Complex.normSq_conj z
    rw [Complex.normSq_div,hn,Complex.normSq_ofReal,hz,hr2]
    exact mul_div_cancel_left₀ (1-a) (ne_of_gt hp)
  have hdiag : (star z/(r:ℂ))*star (star z/(r:ℂ))=((1-a:ℝ):ℂ) := by
    rw [show (star z/(r:ℂ))*star (star z/(r:ℂ))=(Complex.normSq (star z/(r:ℂ)):ℂ) from Complex.mul_conj _,hnorm]
  refine ⟨x,?_,?_⟩
  · rw [inner_two]
    change (↑(Complex.normSq (r:ℂ)+Complex.normSq (star z/(r:ℂ))):ℂ)=1
    rw [Complex.normSq_ofReal,hr2,hnorm]
    push_cast
    ring
  · ext i j
    fin_cases i <;> fin_cases j
    · simpa [x,proj,Matrix.vecMulVec_apply,qubitMat] using hr2C
    · change (r:ℂ)*star (star z/(r:ℂ))=z
      rw [star_div₀,star_star]
      have hrstar : star (r:ℂ)=(r:ℂ) := Complex.conj_ofReal r
      rw [hrstar]
      rw [← mul_div_assoc]
      exact mul_div_cancel_left₀ z hr0
    · change (star z/(r:ℂ))*star (r:ℂ)=star z
      have hrstar : star (r:ℂ)=(r:ℂ) := Complex.conj_ofReal r
      rw [hrstar,div_mul_cancel₀ _ hr0]
    · simpa [x,proj,Matrix.vecMulVec_apply,qubitMat] using hdiag

lemma two_circle_points (R : ℝ) (z : ℂ) (hR : Complex.normSq z ≤ R) :
    ∃ w : ℂ, Complex.normSq (z+w)=R ∧ Complex.normSq (z-w)=R := by
  by_cases hz : z=0
  · have hR0 : 0 ≤ R := by simpa [hz] using hR
    refine ⟨(Real.sqrt R : ℂ),?_,?_⟩
    · simp [hz,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt hR0]
    · simp [hz,Complex.normSq_ofReal,←pow_two,Real.sq_sqrt hR0]
  have hn : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  let c := Real.sqrt ((R-Complex.normSq z)/Complex.normSq z)
  have hc : c^2=(R-Complex.normSq z)/Complex.normSq z := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hR) hn.le)
  have hc' : c^2 * Complex.normSq z = R-Complex.normSq z := by rw [hc]; field_simp
  let w := (c:ℂ)*Complex.I*z
  refine ⟨w,?_,?_⟩
  · have h : Complex.normSq (z+w)=Complex.normSq z+c^2*Complex.normSq z := by
      simp [w,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
      ring
    rw [h,hc']; ring
  · have h : Complex.normSq (z-w)=Complex.normSq z+c^2*Complex.normSq z := by
      simp [w,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im]
      ring
    rw [h,hc']; ring

end TsallisEquality
