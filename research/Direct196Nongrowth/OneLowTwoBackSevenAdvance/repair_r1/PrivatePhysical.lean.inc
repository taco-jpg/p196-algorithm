private theorem one_ten_zero_one_zero_q_small
    (e u : Nat → Nat) (E L k : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hNextL : k+1<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u (k+1)=0) (hUB : carry u (L-(k+1))=1)
    (hTL : carry (nextColumns u L) (k+1)=1)
    (hTB : carry (nextColumns u L) (L-(k+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (k+1)=0)
    (hECurrent : e k=1+9*carry e (E-k)) :
    nextColumns (nextColumns (nextColumns u L) L) L (k+1)≤1 := by
  let ell := k+1
  have hRoom := room_from_zero_low_one_back u L ell hu hNextL hU0 hUL hUB
  have hEllE : ell<E := by omega
  have hPred : ell-1=k := Nat.add_sub_cancel k 1
  have hGrowth := growth_identity e E ell he heg (Nat.zero_lt_succ k) hEllE
  rw [heu ell hNextL,hPred,hECurrent] at hGrowth
  have hBeta := carry_bounded e E he.2.2.1 (E-ell) (Nat.sub_le _ _)
  have hUpper := one_growth_upper (u ell) (output e ell)
    (carry e (E-k)) (carry e (E-ell)) (output_bounded e ell) hBeta hGrowth
  have hSmall := actual_low_zero_one_zero_back_one_one_small u L ell hu hNextL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hUpper
  exact hSmall.2.2.2

