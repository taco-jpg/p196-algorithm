private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem matched_balance
    (a value oldBack back lowNext digit base c : Nat)
    (hColumn : digit+10*lowNext=a+oldBack)
    (hGrowth : value+10*oldBack=digit+(base+9*oldBack)+back)
    (hValue : value=base+c) :
    a+back=c+10*lowNext := by omega

private theorem matched_incoming
    (e u : Nat → Nat) (E L i base c : Nat)
    (he : Admissible E e) (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hValue : u i=base+c) (hC1 : 1≤c) (hC8 : c≤8) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hiL : i<L := Nat.lt_trans hi (by omega)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [heu i hiL,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_balance (e i) (u i) (carry e (E-(i-1)))
    (carry e (E-i)) (carry e (i+1)) (output e i) base c
    hColumn hGrowth hValue
  have hBack := back_equation e E i he hi
  have hForward : carry e (i+1)=(e i+carry e i)/10 := rfl
  rw [hLow] at hForward
  have hAlpha := carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta := carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  exact incoming_a_base (e i) (carry e (E-(i-1))) (carry e (E-(i+1)))
    (carry e (E-i)) (carry e (i+1)) c (he.2.2.1 i hi)
    hAlpha hDelta hC1 hC8 hBack hForward hBalance

private theorem grown_width_lt (E L : Nat) (h : L=E+1) : E<L := by omega

private theorem predecessor_successor (j : Nat) : (j+1)-1=j := by omega

private theorem strict_of_le_ne (j selected : Nat) (h : j≤selected)
    (hne : j≠selected) : j<selected := by omega

private theorem matched_cases (value back low base : Nat) (hBack : back≤1)
    (hValue : value=base+9*back) (hLow : low=back) :
    OddMatchedCases value back low base := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with h0 | h1
  · exact Or.inl ⟨by simpa only [h0,Nat.mul_zero,Nat.add_zero] using hValue,h0,hLow.trans h0⟩
  · exact Or.inr ⟨by simpa only [h1,Nat.mul_one] using hValue,h1,hLow.trans h1⟩

private theorem mismatch_nine_upper (value digit beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10=digit+9+beta) : value≤9 := by omega

private theorem fourteen_not_upper_nine (x : Nat) (hLower : 14≤x) (hUpper : x≤9) :
    False := by omega

private theorem stop_after_start (i b count : Nat) (hStart : i<b) :
    i≤(b+2*count)+1 := by omega

private theorem original_start_before_m (i : Nat) : i<((i+1)+1)+1 := by omega

private theorem nine_before_selected (Q : Nat → Nat) (j selected : Nat)
    (h : j≤selected) (hNine : Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) : j<selected := by
  by_cases hEqual : j=selected
  · have hAt : Q selected=9 := by simpa only [hEqual] using hNine
    rcases hExit with hExit | hExit | hExit <;> omega
  · exact strict_of_le_ne j selected h hEqual

private theorem bounded_low_one_zero_one_scalar
    (x t r q eta theta phi : Nat)
    (hx : x≤16) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hUB : 1=(x+eta)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hTB : 1=(t+theta)/10)
    (hR : r=t%10+(t+theta)%10)
    (hRB : 1=(r+phi)/10)
    (hQ : q=(r+1)%10+(r+phi)%10) :
    r=9 ∧ q=0 ∧ theta=1 ∧ phi=1 ∧
    ((x=14 ∧ t=9 ∧ eta=0) ∨ (x=16 ∧ t=14 ∧ eta=1)) := by
  have hxLower : 9≤x := by omega
  by_cases hNine : x=9
  · have hEtaOne : eta=1 := by omega
    rw [hNine,hEtaOne] at hT
    omega
  · have hxTen : 10≤x := by omega
    have hTLinear : t+20=2*x+1+eta := by omega
    have hTLower : 9≤t := by omega
    have hTUpper : t≤14 := by omega
    by_cases hTNine : t=9
    · have hTheta : theta=1 := by omega
      rw [hTNine,hTheta] at hR
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=14 := by omega
      have hEta : eta=0 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inl ⟨hX,hTNine,hEta⟩⟩
    · have hTTen : 10≤t := by omega
      have hRLinear : r+20=2*t+theta := by omega
      have hRLower : 9≤r := by omega
      have hTFourteen : t=14 := by omega
      have hTheta : theta=1 := by omega
      have hRNine : r=9 := by omega
      have hPhi : phi=1 := by omega
      have hX : x=16 := by omega
      have hEta : eta=1 := by omega
      rw [hRNine,hPhi] at hQ
      exact ⟨hRNine,by omega,hTheta,hPhi,Or.inr ⟨hX,hTFourteen,hEta⟩⟩
