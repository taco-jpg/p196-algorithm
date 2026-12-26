import P196.Foundations.LychrelDigitSums

/-! A symbolic scalar classification for the next physical Q5 column.
The arithmetic premises are the exact U/T/R and S/Z carry balances.
This lemma has no actual-orbit occurrence claim. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem mid_division (n : Nat) (hlo : 10 ≤ n) (hhi : n ≤ 19) :
    n / 10 = 1 := by omega

private theorem small_two_step_values
    (s z w beta zeta ds dz bz : Nat)
    (hslo : 9 ≤ s) (hshi : s ≤ 15)
    (hbeta : beta ≤ 1) (hzeta : zeta ≤ 1)
    (hds : ds = (s+1)/10)
    (hz : z + 10*(ds+1) = 2*s+1+beta)
    (hdz : dz = z/10) (hbz : bz = (z+zeta)/10)
    (hw : w + 10*(dz+bz) = 2*z+zeta) (hsmall : w ≤ 9) :
    s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15 := by
  have hdiv := mid_division (s+1) (by omega) (by omega)
  have hdsOne : ds=1 := by omega
  have hnot12 : s≠12 := by
    intro hs
    have hzRange : 5≤z ∧ z≤6 := by omega
    have hdzZero : dz=0 := by
      rw [hdz]
      exact Nat.div_eq_of_lt (by omega)
    have hbzZero : bz=0 := by
      rw [hbz]
      exact Nat.div_eq_of_lt (by omega)
    omega
  have hnot13 : s≠13 := by
    intro hs
    have hzRange : 7≤z ∧ z≤8 := by omega
    have hdzZero : dz=0 := by
      rw [hdz]
      exact Nat.div_eq_of_lt (by omega)
    have hbzZero : bz=0 := by
      rw [hbz]
      exact Nat.div_eq_of_lt (by omega)
    omega
  omega

private theorem five_predecessor_q_values
    (q s xi : Nat) (hq : q≤17) (hxi : xi≤1)
    (hs : s=q%10+5+(q+xi)/10)
    (hvalues : s=9 ∨ s=10 ∨ s=11 ∨ s=14 ∨ s=15) :
    q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15 := by
  by_cases hsmall : q≤8
  · have hd : (q+xi)/10=0 := Nat.div_eq_of_lt (by omega)
    have hm : q%10=q := Nat.mod_eq_of_lt (by omega)
    rw [hd,hm] at hs
    omega
  · by_cases hnine : q=9
    · omega
    · have hqlo : 10≤q := by omega
      have hd := mid_division (q+xi) (by omega) (by omega)
      have hqdiv := mid_division q hqlo (by omega)
      have hm := Nat.mod_add_div q 10
      rw [hqdiv] at hm
      rw [hd] at hs
      omega

def NineRows (x t r q eta theta phi : Nat) : Prop :=
  (x=2 ∧ t=4 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=2 ∧ t=5 ∧ r=12 ∧ q=4 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=2 ∧ t=5 ∧ r=12 ∧ q=5 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=6 ∧ r=13 ∧ q=6 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=3 ∧ t=6 ∧ r=14 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
  (x=3 ∧ t=7 ∧ r=16 ∧ q=13 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=4 ∧ t=8 ∧ r=17 ∧ q=14 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=4 ∧ t=8 ∧ r=17 ∧ q=15 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=4 ∧ t=9 ∧ r=9 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1)

private theorem following_q_bound
    (q r phi dr : Nat) (hphi : phi≤1) (hrbound : r≤18)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi) : q≤17 := by
  by_cases hsmallR : r≤9
  · have hd : r/10=0 := Nat.div_eq_of_lt (by omega)
    omega
  · have hd := mid_division r (by omega) (by omega)
    omega

private theorem value_of_add_eq (v b c : Nat) (h : v+b=c) :
    v=c-b := by omega


private theorem scalar_bit_cases (n : Nat) (h : n≤1) :
    n=0 ∨ n=1 := by omega

private theorem allowed_q_not_small
    (q : Nat)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15)
    (hSmall : q≤3) : False := by omega

private theorem allowed_q_not_seven_eight
    (q : Nat)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15)
    (hBad : q=7 ∨ q=8) : False := by omega

private theorem allowed_q_not_ten_twelve
    (q : Nat)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15)
    (hBad : q=10 ∨ q=11 ∨ q=12) : False := by omega

private theorem allowed_q_not_large
    (q : Nat)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15)
    (hLarge : 16≤q) : False := by omega

private theorem nine_rows_two_zero
    (r q theta phi dr : Nat)
    (htheta : theta≤1) (hphi : phi≤1)
    (hr : r=9+theta) (hrback : 10≤r+phi)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15) :
    NineRows 2 4 r q 0 theta phi := by
  rcases scalar_bit_cases theta htheta with rfl | rfl
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hFalse : False := by omega
      exact False.elim hFalse
    · have hqNine : q=9 := value_of_add_eq q 10 19 hq
      subst q
      exact Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqZero : q=0 := value_of_add_eq q 20 20 hq
      subst q
      exact False.elim (allowed_q_not_small 0 hAllowed (by decide))
    · have hqOne : q=1 := value_of_add_eq q 20 21 hq
      subst q
      exact False.elim (allowed_q_not_small 1 hAllowed (by decide))

private theorem nine_rows_two_one
    (r q theta phi dr : Nat)
    (htheta : theta≤1) (hphi : phi≤1)
    (hr : r=11+theta)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15) :
    NineRows 2 5 r q 1 theta phi := by
  rcases scalar_bit_cases theta htheta with rfl | rfl
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqTwo : q=2 := value_of_add_eq q 20 22 hq
      subst q
      exact False.elim (allowed_q_not_small 2 hAllowed (by decide))
    · have hqThree : q=3 := value_of_add_eq q 20 23 hq
      subst q
      exact False.elim (allowed_q_not_small 3 hAllowed (by decide))
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqFour : q=4 := value_of_add_eq q 20 24 hq
      subst q
      exact Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)
    · have hqFive : q=5 := value_of_add_eq q 20 25 hq
      subst q
      exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩))

private theorem nine_rows_three_zero
    (r q theta phi dr : Nat)
    (htheta : theta≤1) (hphi : phi≤1)
    (hr : r=13+theta)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15) :
    NineRows 3 6 r q 0 theta phi := by
  rcases scalar_bit_cases theta htheta with rfl | rfl
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqSix : q=6 := value_of_add_eq q 20 26 hq
      subst q
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))
    · have hqSeven : q=7 := value_of_add_eq q 20 27 hq
      subst q
      exact False.elim (allowed_q_not_seven_eight 7 hAllowed (Or.inl rfl))
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqEight : q=8 := value_of_add_eq q 20 28 hq
      subst q
      exact False.elim (allowed_q_not_seven_eight 8 hAllowed (Or.inr rfl))
    · have hqNine : q=9 := value_of_add_eq q 20 29 hq
      subst q
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩))))

private theorem nine_rows_three_one
    (r q theta phi dr : Nat)
    (htheta : theta≤1) (hphi : phi≤1)
    (hr : r=15+theta)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15) :
    NineRows 3 7 r q 1 theta phi := by
  rcases scalar_bit_cases theta htheta with rfl | rfl
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqTen : q=10 := value_of_add_eq q 20 30 hq
      subst q
      exact False.elim (allowed_q_not_ten_twelve 10 hAllowed (Or.inl rfl))
    · have hqEleven : q=11 := value_of_add_eq q 20 31 hq
      subst q
      exact False.elim (allowed_q_not_ten_twelve 11 hAllowed (Or.inr (Or.inl rfl)))
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqTwelve : q=12 := value_of_add_eq q 20 32 hq
      subst q
      exact False.elim (allowed_q_not_ten_twelve 12 hAllowed (Or.inr (Or.inr rfl)))
    · have hqThirteen : q=13 := value_of_add_eq q 20 33 hq
      subst q
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))))

private theorem nine_rows_four_zero
    (r q theta phi dr : Nat)
    (htheta : theta≤1) (hphi : phi≤1)
    (hr : r=17+theta)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi)
    (hAllowed : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15) :
    NineRows 4 8 r q 0 theta phi := by
  rcases scalar_bit_cases theta htheta with rfl | rfl
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqFourteen : q=14 := value_of_add_eq q 20 34 hq
      subst q
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩))))))
    · have hqFifteen : q=15 := value_of_add_eq q 20 35 hq
      subst q
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))
  · subst r
    subst dr
    rcases scalar_bit_cases phi hphi with rfl | rfl
    · have hqSixteen : q=16 := value_of_add_eq q 20 36 hq
      subst q
      exact False.elim (allowed_q_not_large 16 hAllowed (by decide))
    · have hqSeventeen : q=17 := value_of_add_eq q 20 37 hq
      subst q
      exact False.elim (allowed_q_not_large 17 hAllowed (by decide))

private theorem nine_rows_four_one
    (r q theta phi dr : Nat)
    (htback : 9+theta≤9) (hphi : phi≤1)
    (hr : r+10=19+theta) (hrback : 10≤r+phi)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi) :
    NineRows 4 9 r q 1 theta phi := by
  have hthetaZero : theta=0 := by omega
  subst theta
  have hrNine : r=9 := value_of_add_eq r 10 19 hr
  subst r
  subst dr
  rcases scalar_bit_cases phi hphi with rfl | rfl
  · have hFalse : False := by omega
    exact False.elim hFalse
  · have hqNine : q=9 := value_of_add_eq q 10 19 hq
    subst q
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩)))))))

private theorem nine_rows_of_allowed_q
    (x t r q eta theta phi dt dr : Nat)
    (hx : x=2 ∨ x=3 ∨ x=4)
    (heta : eta≤1) (htheta : theta≤1) (hphi : phi≤1)
    (ht : t=2*x+eta) (htback : t+theta≤9)
    (hdt : dt=(t+1)/10)
    (hr : r+10*dt=2*t+1+theta)
    (hrback : 10≤r+phi) (_hrbound : r≤18)
    (hdr : dr=r/10) (hq : q+10*(dr+1)=2*r+phi)
    (hQValues : q=4 ∨ q=5 ∨ q=6 ∨ q=9 ∨ q=13 ∨ q=14 ∨ q=15) :
    NineRows x t r q eta theta phi := by
  have hetaCases := scalar_bit_cases eta heta
  rcases hx with rfl | rfl | rfl
  · rcases hetaCases with rfl | rfl
    · subst t
      subst dt
      exact nine_rows_two_zero r q theta phi dr htheta hphi
        (by simpa only using hr) hrback hdr hq hQValues
    · subst t
      subst dt
      exact nine_rows_two_one r q theta phi dr htheta hphi
        (by simpa only using hr) hdr hq hQValues
  · rcases hetaCases with rfl | rfl
    · subst t
      subst dt
      exact nine_rows_three_zero r q theta phi dr htheta hphi
        (by simpa only using hr) hdr hq hQValues
    · subst t
      subst dt
      exact nine_rows_three_one r q theta phi dr htheta hphi
        (by simpa only using hr) hdr hq hQValues
  · rcases hetaCases with rfl | rfl
    · subst t
      subst dt
      exact nine_rows_four_zero r q theta phi dr htheta hphi
        (by simpa only using hr) hdr hq hQValues
    · subst t
      subst dt
      exact nine_rows_four_one r q theta phi dr htback hphi
        (by simpa only using hr) hrback hdr hq

theorem following_nine_rows
    (x t r q eta theta phi dt dr s z w xi beta zeta ds dz bz : Nat)
    (hx : x=2 ∨ x=3 ∨ x=4)
    (heta : eta≤1) (htheta : theta≤1) (hphi : phi≤1)
    (ht : t=2*x+eta) (htback : t+theta≤9)
    (hdt : dt=(t+1)/10)
    (hr : r+10*dt=2*t+1+theta)
    (hrback : 10≤r+phi) (hrbound : r≤18)
    (hdr : dr=r/10)
    (hq : q+10*(dr+1)=2*r+phi)
    (hxi : xi≤1)
    (hs : s=q%10+5+(q+xi)/10)
    (hslo : 9≤s) (hshi : s≤15)
    (hbeta : beta≤1) (hzeta : zeta≤1)
    (hds : ds=(s+1)/10)
    (hz : z+10*(ds+1)=2*s+1+beta)
    (hdz : dz=z/10) (hbz : bz=(z+zeta)/10)
    (hw : w+10*(dz+bz)=2*z+zeta) (hsmall : w≤9) :
    NineRows x t r q eta theta phi := by
  have hqBound := following_q_bound q r phi dr hphi hrbound hdr hq
  have hSValues := small_two_step_values s z w beta zeta ds dz bz
    hslo hshi hbeta hzeta hds hz hdz hbz hw hsmall
  have hQValues := five_predecessor_q_values q s xi hqBound hxi hs hSValues
  exact nine_rows_of_allowed_q x t r q eta theta phi dt dr
    hx heta htheta hphi ht htback hdt hr hrback hrbound hdr hq hQValues

end P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar

#print axioms P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar.following_nine_rows
