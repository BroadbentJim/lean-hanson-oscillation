import Hanson
namespace Hanson.KM

theorem growth (A : ℕ → ℝ) {L s : ℝ} (hL : 1 ≤ L) (hs : 1 < s)
    (ha : ∀ n, 1 ≤ A n) (hb : ∀ n, A n ≤ L^n) (N : ℕ) :
    ∃ n > N, A (n*2) ≤ (s^n * A n)^2 := by
  have sp : 0 < s := zero_lt_one.trans hs
  by_contra! h
  have aux (j : ℕ) : ∃ n > N, (s^j)^n ≤ A n := by
    induction j with
    | zero => exact ⟨N+1,by omega,by simpa using ha (N+1)⟩
    | succ j ih =>
      obtain ⟨n,hn,e⟩ := ih
      refine ⟨n*2,by omega,le_trans ?_ (h n hn).le⟩
      rw [pow_mul,pow_succ' s,mul_pow]
      exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left e (by positivity)) _
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt L hs
  obtain ⟨n,hn,e⟩ := aux j
  exact hj.not_ge ((pow_le_pow_iff_left₀ (by positivity) (zero_le_one.trans hL)
    (by omega : n ≠ 0)).mp (e.trans (hb n)))

theorem taper (A : ℕ → ℝ) {L r : ℝ} (hL : 1 ≤ L) (hr : 1 < r)
    (ha : ∀ n, 1 ≤ A n) (hb : ∀ n, A n ≤ L^n) (R : ℝ) :
    ∃ (b : ℝ) (N : ℕ) (w : ℕ → ℝ), 1 ≤ b ∧ b ≤ L ∧
      w 0 = 1 ∧ w N * A N = 1 ∧ (∃ n < N, R < w n * A n) ∧
      (∀ k, 0 < w k) ∧ (∀ k, w k ≤ r * (b * w (k+1))) ∧
      ∀ k, b * w (k+1) ≤ r * w k := by
  have rp := zero_lt_one.trans hr
  let s := Real.sqrt r
  have hs : 1 < s := by unfold s; nlinarith [Real.sq_sqrt rp.le,Real.sqrt_nonneg r]
  have sp := zero_lt_one.trans hs
  obtain ⟨M,hM⟩ := pow_unbounded_of_one_lt R hs
  obtain ⟨n,hn,e⟩ := growth A hL hs ha hb M
  let N := n*2
  have hn0 : N ≠ 0 := by unfold N; omega
  have hp (k) := zero_lt_one.trans_le (ha k)
  let b := (A N) ^ (N : ℝ)⁻¹
  have bp : 0 < b := Real.rpow_pos_of_pos (hp _) _
  have be : b^N = A N := Real.rpow_inv_natCast_pow (hp _).le hn0
  let m (k : ℕ) := min k (N-k)
  let w (k : ℕ) := r^(m k)/b^k
  refine ⟨b,N,w,(pow_le_pow_iff_left₀ zero_le_one bp.le hn0).mp (by rw [one_pow,be]; exact ha _),
    (pow_le_pow_iff_left₀ bp.le (zero_le_one.trans hL) hn0).mp (be.le.trans (hb _)),
    by simp [w,m],?_,⟨n,by unfold N; omega,?_⟩,fun k => by unfold w; positivity,?_,?_⟩
  · simp only [w,m,tsub_self,Nat.min_zero,pow_zero,be,one_div,inv_mul_cancel₀ (hp _).ne']
  · have hbn : b^n ≤ s^n * A n := by
      apply (sq_le_sq₀ (by positivity) (mul_nonneg (by positivity) (hp _).le)).mp
      rw [← pow_mul]
      exact be.le.trans e
    refine lt_of_lt_of_le (hM.trans_le (pow_le_pow_right₀ hs.le hn.le)) ?_
    rw [show w n = r^n/b^n by unfold w m N; rw [show n*2-n=n by omega,min_self],
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    have he : r^n = s^n*s^n := by rw [← mul_pow,show s*s=r from Real.mul_self_sqrt rp.le]
    rw [he,mul_assoc]
    exact mul_le_mul_of_nonneg_left hbn (by positivity)
  · intro k
    unfold w
    rw [pow_succ' b,← mul_div_assoc b,mul_div_mul_left _ _ bp.ne',← mul_div_assoc,← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hr.le (by unfold m;omega)) (by positivity)
  · intro k
    unfold w
    rw [pow_succ' b,← mul_div_assoc b,mul_div_mul_left _ _ bp.ne',← mul_div_assoc,← pow_succ']
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hr.le (by unfold m;omega)) (by positivity)
end Hanson.KM
