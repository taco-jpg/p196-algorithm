import P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor
import P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
import P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen

/-! Strict U4/U5/U6 stops after the finite E1/E10 same-mask corridor.
U4 reuses the exact001/010 point; U6 forces the SAME selected Q10 next column. -/
namespace P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.OneLowTwoBackBoundary
open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture
open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine
open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight
open P196.Direct196Nongrowth.OneLowTwoBackOddEightNineReturn
open P196.Direct196Nongrowth.OneLowTwoBackOddOneTenCorridor
open P196.Direct196Nongrowth.OneLowTwoBackThreeAdvance
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OddFourTerminalPoint (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  ThreeNextRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=T j/10 ∧
  carry R (j+1)=(R j+1)/10

def OddFiveTerminalRows (x t r q eta theta phi : Nat) : Prop :=
  (x=10 ∧ t=1 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1) ∨
  (x=11 ∧ t=2 ∧ r=5 ∧ q=10 ∧ eta=0 ∧ theta=0 ∧ phi=0) ∨
  (x=11 ∧ t=2 ∧ r=5 ∧ q=11 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
  (x=11 ∧ t=3 ∧ r=7 ∧ q=14 ∧ eta=1 ∧ theta=0 ∧ phi=0)

def OddFiveTerminalPoint (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddFiveTerminalRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=(T j+1)/10 ∧
  carry R (j+1)=R j/10

def OddSixTerminalRows (x t r q eta theta phi : Nat) : Prop :=
  (x=15 ∧ t=11 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=0) ∨
  (x=15 ∧ t=11 ∧ r=4 ∧ q=10 ∧ eta=1 ∧ theta=1 ∧ phi=1)

def OddSixTerminalPoint (u : Nat → Nat) (L j : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  OddSixTerminalRows (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) ∧
  carry u (j+1)=u j/10 ∧ carry T (j+1)=(T j+1)/10 ∧
  carry R (j+1)=(R j+1)/10

def OddFourTerminalFollowing (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=4 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧
  e p=3+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=0 ∧ carry R j=1 ∧
  carry u (L-j)=0 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
  OddFourTerminalPoint u L j ∧
  e j=(u j-3)+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j) ∧
  OddMatchedCases (e j) (carry e (E-j)) (carry e (j+1)) (u j-3) ∧
  ((j<selected ∧ Q j=9 ∧
      ThreeStrictRows (u j) (T j) (R j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
   (j=selected ∧
      ThreeExitRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))

def OddFiveTerminalFollowing (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=5 ∧ T p=12 ∧ R p=4 ∧ Q p=9 ∧
  e p=4+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=1 ∧ carry R j=0 ∧
  carry u (L-j)=1 ∧ carry T (L-j)=0 ∧ carry R (L-j)=0 ∧
  OddFiveTerminalPoint u L j ∧
  e j=(u j-4)+9*carry e (E-j) ∧ carry e (j+1)=carry e (E-j) ∧
  OddMatchedCases (e j) (carry e (E-j)) (carry e (j+1)) (u j-4) ∧
  ((j<selected ∧ Q j=9 ∧ u j=10) ∨
   (j=selected ∧ u j=11 ∧ (Q j=10 ∨ Q j=11 ∨ Q j=14)))

def OddSixTerminalExit (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  u p=6 ∧ T p=14 ∧ R p=9 ∧ Q p=9 ∧
  e p=5+9*carry e (E-p) ∧ carry e j=carry e (E-p) ∧
  carry u j=0 ∧ carry T j=1 ∧ carry R j=1 ∧
  carry u (L-j)=1 ∧ carry T (L-j)=1 ∧ carry R (L-j)=0 ∧
  OddSixTerminalPoint u L j ∧ j=selected ∧ Q j=10 ∧
  u j=15 ∧ T j=11 ∧ R j=4 ∧
  carry u (L-(j+1))=1 ∧ carry T (L-(j+1))=1 ∧ carry R (L-(j+1))=1 ∧
  carry u (j+1)=1 ∧ carry T (j+1)=1 ∧ carry R (j+1)=0 ∧
  e p=5 ∧ carry e (E-p)=0 ∧ carry e j=0 ∧
  e j=9 ∧ output e j=9 ∧ carry e (E-j)=1 ∧
  carry e (E-(j+1))=1 ∧ carry e (j+1)=0

def OddTerminalSuccessor (e u : Nat → Nat) (E L p selected : Nat) : Prop :=
  OddOneTenIncoming e u E L p ∧ p<selected ∧ p+1≤selected ∧ p+1<E ∧
  selected-(p+1)<selected-p ∧
  (OddFourTerminalFollowing e u E L p selected ∨
   OddFiveTerminalFollowing e u E L p selected ∨
   OddSixTerminalExit e u E L p selected)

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

private theorem strict_departure_rows (x t r q eta theta phi : Nat)
    (hRows : OddOneTenRows x t r q eta theta phi) (hQ : q=9) (hNotNine : x≠9) :
    OddOneTenStrictDepartures x t r eta theta phi := by
  rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · obtain ⟨hx,ht,hr,_hq,he,hth,hp⟩ := h1
    exact Or.inl ⟨hx,ht,hr,he,hth,hp⟩
  · obtain ⟨hx,ht,hr,_hq,he,hth,hp⟩ := h2
    exact Or.inr (Or.inl ⟨hx,ht,hr,he,hth,hp⟩)
  · obtain ⟨hx,ht,hr,_hq,he,hth,hp⟩ := h3
    exact Or.inr (Or.inr ⟨hx,ht,hr,he,hth,hp⟩)
  · exact False.elim ((by decide : (9:Nat)≠10) (hQ.symm.trans h4.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠11) (hQ.symm.trans h5.2.2.2.1))
  · exact False.elim ((by decide : (9:Nat)≠14) (hQ.symm.trans h6.2.2.2.1))
  · exact False.elim (hNotNine h7.1)

private theorem matched_cases (value back low base : Nat) (hBack : back≤1)
    (hValue : value=base+9*back) (hLow : low=back) :
    OddMatchedCases value back low base := by
  have hCases : back=0 ∨ back=1 := by omega
  rcases hCases with h0 | h1
  · exact Or.inl ⟨by simpa only [h0,Nat.mul_zero,Nat.add_zero] using hValue,h0,hLow.trans h0⟩
  · exact Or.inr ⟨by simpa only [h1,Nat.mul_one] using hValue,h1,hLow.trans h1⟩

private theorem same_selected_cover (Q : Nat → Nat) (i k selected : Nat)
    (hi : i≤k) (hk : k≤selected)
    (hPrefix : ∀ j, i≤j → j<selected → Q j=9)
    (hExit : Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    Q k=9 ∨ Q k=10 ∨ Q k=11 ∨ Q k=14 := by
  by_cases hEqual : k=selected
  · exact Or.inr (by simpa only [hEqual] using hExit)
  · exact Or.inl (hPrefix k hi (strict_of_le_ne k selected hk hEqual))

private theorem three_range (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) : 4≤x ∧ x≤7 := by
  rcases h with h | h | h | h | h | h <;> omega

private theorem three_strict (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi) (hQ : q=9) :
    ThreeStrictRows x y z eta theta phi := by
  rcases h with h | h | h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · exact Or.inr (Or.inr ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩)
  · omega
  · omega
  · omega

private theorem three_selected (x y z q eta theta phi : Nat)
    (h : ThreeNextRows x y z q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) : ThreeExitRows x y z q eta theta phi := by
  rcases h with h | h | h | h | h | h
  · omega
  · omega
  · omega
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

private theorem three_offset (x : Nat) (hLower : 4≤x) (hUpper : x≤7) :
    1≤x-3 ∧ x-3≤8 ∧ x=3+(x-3) := by omega

private theorem five_terminal_scalar
    (x t r q eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 1=(x+eta)/10) (hTB : 0=(t+theta)/10)
    (hRB : 0=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddFiveTerminalRows x t r q eta theta phi := by
  have hTBound : t+theta≤9 := by omega
  have hRBound : r+phi≤9 := by omega
  have hTNotNine : t≠9 := by
    intro ht
    have hth : theta=0 := by omega
    have hr : r=9 := by simpa only [ht,hth] using hR
    have hp : phi=0 := by omega
    have hq : q=18 := by simpa only [hr,hp] using hQ
    rcases hCover with h | h | h | h <;> omega
  have hT8 : t≤8 := by omega
  have hXRange : 9≤x ∧ x≤19 := by omega
  have hXNotNine : x≠9 := by
    intro hx
    have he : eta=1 := by omega
    have ht : t=9 := by simpa only [hx,he] using hT
    exact hTNotNine ht
  have hXTen : 10≤x := by omega
  have hXM : x%10=x-10 := by omega
  have hXEM : (x+eta)%10=x+eta-10 := by omega
  have hTLin : t+20=2*x+eta := by rw [hXM,hXEM] at hT; omega
  have hTM : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have hTTM : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
  have hRLin : r=2*t+1+theta := by rw [hTM,hTTM] at hR; omega
  have hRM : r%10=r := Nat.mod_eq_of_lt (by omega)
  have hRPM : (r+phi)%10=r+phi := Nat.mod_eq_of_lt (by omega)
  have hQLin : q=2*r+phi := by rw [hRM,hRPM] at hQ; omega
  clear hT hR hQ hXM hXEM hTM hTTM hRM hRPM hXB hTB hRB
  rcases hCover with h9 | h10 | h11 | h14
  · have hr : r=4 := by omega
    have hp : phi=1 := by omega
    have ht : t=1 := by omega
    have hth : theta=1 := by omega
    have hx : x=10 := by omega
    have he : eta=1 := by omega
    exact Or.inl ⟨hx,ht,hr,h9,he,hth,hp⟩
  · have hr : r=5 := by omega
    have hp : phi=0 := by omega
    have ht : t=2 := by omega
    have hth : theta=0 := by omega
    have hx : x=11 := by omega
    have he : eta=0 := by omega
    exact Or.inr (Or.inl ⟨hx,ht,hr,h10,he,hth,hp⟩)
  · have hr : r=5 := by omega
    have hp : phi=1 := by omega
    have ht : t=2 := by omega
    have hth : theta=0 := by omega
    have hx : x=11 := by omega
    have he : eta=0 := by omega
    exact Or.inr (Or.inr (Or.inl ⟨hx,ht,hr,h11,he,hth,hp⟩))
  · have hr : r=7 := by omega
    have hp : phi=0 := by omega
    have ht : t=3 := by omega
    have hth : theta=0 := by omega
    have hx : x=11 := by omega
    have he : eta=1 := by omega
    exact Or.inr (Or.inr (Or.inr ⟨hx,ht,hr,h14,he,hth,hp⟩))

private theorem six_terminal_scalar
    (x t r q eta theta phi : Nat)
    (hUpper : x≤15)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXB : 1=(x+eta)/10) (hTB : 1=(t+theta)/10)
    (hRB : 0=(r+phi)/10)
    (hT : t=x%10+(x+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hQ : q=(r+1)%10+(r+phi)%10)
    (hCover : q=9 ∨ q=10 ∨ q=11 ∨ q=14) :
    OddSixTerminalRows x t r q eta theta phi := by
  have hTBound : 9≤t ∧ t+theta≤19 := by omega
  have hTNotNine : t≠9 := by
    intro ht
    have hth : theta=1 := by omega
    have hr : r=0 := by simpa only [ht,hth] using hR
    have hpM : phi%10=phi := Nat.mod_eq_of_lt (by omega)
    have hq : q=1+phi := by simpa only [hr,Nat.zero_add,hpM] using hQ
    rcases hCover with h | h | h | h <;> omega
  have hTTen : 10≤t := by omega
  have hXNine : 9≤x := by omega
  have hXNotNine : x≠9 := by
    intro hx
    have he : eta=1 := by omega
    have ht : t=9 := by simpa only [hx,he] using hT
    exact hTNotNine ht
  have hXTen : 10≤x := by omega
  have hXM : x%10=x-10 := by omega
  have hXEM : (x+eta)%10=x+eta-10 := by omega
  have hTLin : t+20=2*x+eta := by rw [hXM,hXEM] at hT; omega
  have hTEleven : t≤11 := by omega
  have hTM : (t+1)%10=t+1-10 := by omega
  have hTTM : (t+theta)%10=t+theta-10 := by omega
  have hRLin : r+19=2*t+theta := by rw [hTM,hTTM] at hR; omega
  have hRFour : r≤4 := by omega
  have hRM : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
  have hRPM : (r+phi)%10=r+phi := Nat.mod_eq_of_lt (by omega)
  have hQLin : q=2*r+1+phi := by rw [hRM,hRPM] at hQ; omega
  clear hT hR hQ hXM hXEM hTM hTTM hRM hRPM hXB hTB hRB
  have hQNine : 9≤q := by rcases hCover with h | h | h | h <;> omega
  have hr : r=4 := by omega
  have ht : t=11 := by omega
  have hth : theta=1 := by omega
  have hx : x=15 := by omega
  have he : eta=1 := by omega
  by_cases hp : phi=0
  · have hq : q=9 := by omega
    exact Or.inl ⟨hx,ht,hr,hq,he,hth,hp⟩
  · have hp1 : phi=1 := by omega
    have hq : q=10 := by omega
    exact Or.inr ⟨hx,ht,hr,hq,he,hth,hp1⟩


private theorem successor_room (p selected E : Nat)
    (hStrict : p<selected) (hSelected : selected<E) :
    p+1≤selected ∧ p+1<E ∧ selected-(p+1)<selected-p := by omega

private theorem five_row_range (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi) : 10≤x ∧ x≤11 := by
  rcases h with h | h | h | h <;> omega

private theorem five_row_strict (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi) (hQ : q=9) : x=10 := by
  rcases h with h | h | h | h <;> omega

private theorem five_row_selected (x t r q eta theta phi : Nat)
    (h : OddFiveTerminalRows x t r q eta theta phi)
    (hQ : q=10 ∨ q=11 ∨ q=14) : x=11 := by
  rcases h with h | h | h | h
  · rcases hQ with hQ | hQ | hQ <;> omega
  · exact h.1
  · exact h.1
  · exact h.1

private theorem four_offset (x : Nat) (hLower : 10≤x) (hUpper : x≤11) :
    1≤x-4 ∧ x-4≤8 ∧ x=4+(x-4) := by omega

private theorem six_row_common (x t r q eta theta phi : Nat)
    (h : OddSixTerminalRows x t r q eta theta phi) :
    x=15 ∧ t=11 ∧ r=4 ∧ eta=1 ∧ theta=1 := by
  rcases h with h | h
  all_goals exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩

private theorem six_row_selected (x t r q eta theta phi : Nat)
    (h : OddSixTerminalRows x t r q eta theta phi)
    (hExit : q=10 ∨ q=11 ∨ q=14) : q=10 ∧ phi=1 := by
  rcases h with h | h
  · rcases hExit with hExit | hExit | hExit <;> omega
  · exact ⟨h.2.2.2.1,h.2.2.2.2.2.2⟩

private theorem five_previous_upper (value digit alpha beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10*alpha=digit+(5+9*alpha)+beta) : value≤15 := by omega

private theorem five_fifteen_mismatch
    (a alpha beta delta low digit : Nat)
    (hA : a≤18) (hAlpha : alpha≤1) (hBeta : beta≤1)
    (hDelta : delta≤1) (hDigit : digit≤9)
    (hGrowth : 15+10*alpha=digit+(5+9*alpha)+beta)
    (hColumn : digit+10*low=a+alpha)
    (hBack : beta=(a+delta)/10) :
    alpha=0 ∧ beta=1 ∧ digit=9 ∧ a=9 ∧ low=0 ∧ delta=1 := by
  have ha0 : alpha=0 := by omega
  have hb1 : beta=1 := by omega
  have hd9 : digit=9 := by omega
  have hl0 : low=0 := by omega
  have hav9 : a=9 := by omega
  have hdel1 : delta=1 := by omega
  exact ⟨ha0,hb1,hd9,hav9,hl0,hdel1⟩

private theorem mismatch_nine_upper (value digit beta : Nat)
    (hDigit : digit≤9) (hBeta : beta≤1)
    (hGrowth : value+10=digit+9+beta) : value≤9 := by omega

private theorem fourteen_not_upper_nine (x : Nat) (hLower : 14≤x) (hUpper : x≤9) :
    False := by omega

private theorem stop_after_start (i b count : Nat) (hStart : i<b) :
    i≤(b+2*count)+1 := by omega

private theorem original_start_before_m (i : Nat) : i<((i+1)+1)+1 := by omega

theorem actual_low_zero_one_zero_back_one_zero_zero
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u) (hj : j<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=1)
    (hTL : carry (nextColumns u L) j=1)
    (hTB : carry (nextColumns u L) (L-j)=0)
    (hRL : carry (nextColumns (nextColumns u L) L) j=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14) :
    OddFiveTerminalPoint u L j := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTLow : carry T j=1 := hTL
  have hTBackAt : carry T (L-j)=0 := hTB
  have hRLow : carry R j=0 := hRL
  have hRBackAt : carry R (L-j)=0 := hRB
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hWT : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hWT] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hUBack := back_equation u L j hu hj
  have hTBack := back_equation T L j hTAdm hj
  have hRBack := back_equation R L j hRAdm hj
  rw [hUB] at hUBack
  rw [hTBackAt] at hTBack
  rw [hRBackAt] at hRBack
  have hIndex : L-1-j=L-(j+1) := by omega
  have hTF := folded_emission_no_overflow u L j hj hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L j hj hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L j hj hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTLow] at hRF
  rw [hIndex,hRLow,Nat.add_zero] at hQF
  have hCoverAt : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := hCover
  have hRows := five_terminal_scalar (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))
    hEta hTheta hPhi hUBack hTBack hRBack hTF hRF hQF hCoverAt
  refine ⟨hRows,?_,?_,?_⟩
  · change (u j+carry u j)/10=u j/10
    rw [hUL,Nat.add_zero]
  · change (T j+carry T j)/10=(T j+1)/10
    rw [hTLow]
  · change (R j+carry R j)/10=R j/10
    rw [hRLow,Nat.add_zero]

theorem actual_low_zero_one_one_back_one_one_zero
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u) (hj : j<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u j=0) (hUB : carry u (L-j)=1)
    (hTL : carry (nextColumns u L) j=1)
    (hTB : carry (nextColumns u L) (L-j)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) j=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-j)=0)
    (hUpper : u j≤15)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14) :
    OddSixTerminalPoint u L j := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTLow : carry T j=1 := hTL
  have hTBackAt : carry T (L-j)=1 := hTB
  have hRLow : carry R j=1 := hRL
  have hRBackAt : carry R (L-j)=0 := hRB
  have hWU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L=0 from hU0)
  have hWT : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L=0 from hTNG)
  have hTAdm : Admissible L T := by
    simpa only [hWU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [hWT] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hRAdm.2.2.1 (L-(j+1)) (Nat.sub_le _ _)
  have hUBack := back_equation u L j hu hj
  have hTBack := back_equation T L j hTAdm hj
  have hRBack := back_equation R L j hRAdm hj
  rw [hUB] at hUBack
  rw [hTBackAt] at hTBack
  rw [hRBackAt] at hRBack
  have hIndex : L-1-j=L-(j+1) := by omega
  have hTF := folded_emission_no_overflow u L j hj hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L j hj hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L j hj hRAdm.2.2.2.1 hRNG
  rw [hIndex,hUL,Nat.add_zero] at hTF
  rw [hIndex,hTLow] at hRF
  rw [hIndex,hRLow] at hQF
  have hCoverAt : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 := hCover
  have hRows := six_terminal_scalar (u j) (T j) (R j) (Q j)
    (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))
    hUpper hEta hTheta hPhi hUBack hTBack hRBack hTF hRF hQF hCoverAt
  refine ⟨hRows,?_,?_,?_⟩
  · change (u j+carry u j)/10=u j/10
    rw [hUL,Nat.add_zero]
  · change (T j+carry T j)/10=(T j+1)/10
    rw [hTLow]
  · change (R j+carry R j)/10=(R j+1)/10
    rw [hRLow]

theorem physical_strict_odd_terminal_successor
    (e u : Nat → Nat) (E L p selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hIncoming : OddOneTenIncoming e u E L p) (hNotNine : u p≠9)
    (hStrict : p<selected) (hSelected : selected<E)
    (hPrefix : ∀ j, p≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
    OddTerminalSuccessor e u E L p selected := by
  let j := p+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  obtain ⟨hJLe,hJE,hRank⟩ := successor_room p selected E hStrict hSelected
  have hjLe : j≤selected := hJLe
  have hjE : j<E := hJE
  have hjL : j<L := Nat.lt_trans hjE (grown_width_lt E L hEL)
  have hj0 : 0<j := Nat.zero_lt_succ p
  have hStart : p≤j := Nat.le_succ p
  have hPrefixAt : ∀ k, p≤k → k<selected → Q k=9 := hPrefix
  have hExitAt : Q selected=10 ∨ Q selected=11 ∨ Q selected=14 := hExit
  have hQP : Q p=9 := hPrefixAt p (Nat.le_refl p) hStrict
  have hCover : Q j=9 ∨ Q j=10 ∨ Q j=11 ∨ Q j=14 :=
    same_selected_cover Q p j selected hStart hjLe hPrefixAt hExitAt
  have hIncomingCopy := hIncoming
  obtain ⟨hOldPoint,_hOldLower,_hOldUpper,_hOldBound,_hBackBound,_hInnerBound,
    _hLowBound,_hOldGrowth,_hOldBalance,hOldValue,hOldLow,_hCase4,_hCase5,_hCase6,
    _hCase9⟩ := hIncomingCopy
  obtain ⟨hOldRows,hOutU,hOutT,hOutR⟩ := hOldPoint
  have hRowsAt : OddOneTenRows (u p) (T p) (R p) (Q p)
      (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) := hOldRows
  have hOutTAt : carry T (p+1)=T p/10 := hOutT
  have hOutRAt : carry R (p+1)=(R p+1)/10 := hOutR
  have hCurrentLow : carry e j=carry e (E-(j-1)) := by
    simpa only [j,predecessor_successor] using hOldLow
  have hEBackJ := carry_bounded e E he.2.2.1 (E-j) (Nat.sub_le _ _)
  have hStrictRows := strict_departure_rows (u p) (T p) (R p) (Q p)
    (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1)))
    hRowsAt hQP hNotNine
  refine ⟨hIncoming,hStrict,hJLe,hJE,hRank,?_⟩
  rcases hStrictRows with hFour | hFive | hSix
  · obtain ⟨hUP,hTP,hRP,hEtaP,hThetaP,hPhiP⟩ := hFour
    have hPreviousAt : e p=3+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hOldValue
      _=3+9*carry e (E-p) := by rw [hUP]
    have hPrevious : e (j-1)=3+9*carry e (E-(j-1)) := by
      simpa only [j,predecessor_successor] using hPreviousAt
    have hULJ : carry u j=0 := calc
      carry u j=(u p+1)/10 := hOutU
      _=0 := by rw [hUP]
    have hTLJ : carry T j=0 := calc
      carry T j=T p/10 := hOutTAt
      _=0 := by rw [hTP]
    have hRLJ : carry R j=1 := calc
      carry R j=(R p+1)/10 := hOutRAt
      _=1 := by rw [hRP]
    have hUBJ : carry u (L-j)=0 := hEtaP
    have hTBJ : carry T (L-j)=1 := hThetaP
    have hRBJ : carry R (L-j)=0 := hPhiP
    have hPoint : OddFourTerminalPoint u L j :=
      OneLowTwoBackThreeAdvance.actual_low_zero_zero_one_back_zero_one_zero
        u L j hu hjL hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hCover
    have hRows : ThreeNextRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hPoint.1
    obtain ⟨hLower,hUpper⟩ := three_range (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows
    obtain ⟨hC1,hC8,hValue⟩ := three_offset (u j) hLower hUpper
    have hMatch := matched_incoming e u E L j 3 (u j-3) he hEL heg heu hj0 hjE
      hPrevious hCurrentLow hValue hC1 hC8
    have hAliases := matched_cases (e j) (carry e (E-j)) (carry e (j+1))
      (u j-3) hEBackJ hMatch.1 hMatch.2
    apply Or.inl
    refine ⟨hUP,hTP,hRP,hQP,hPreviousAt,hOldLow,hULJ,hTLJ,hRLJ,
      hUBJ,hTBJ,hRBJ,hPoint,hMatch.1,hMatch.2,hAliases,?_⟩
    by_cases hEqual : j=selected
    · have hAtExit : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
        simpa only [hEqual] using hExitAt
      exact Or.inr ⟨hEqual,three_selected (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAtExit⟩
    · have hBefore := strict_of_le_ne j selected hjLe hEqual
      have hQJ := hPrefixAt j hStart hBefore
      exact Or.inl ⟨hBefore,hQJ,three_strict (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hQJ⟩
  · obtain ⟨hUP,hTP,hRP,hEtaP,hThetaP,hPhiP⟩ := hFive
    have hPreviousAt : e p=4+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hOldValue
      _=4+9*carry e (E-p) := by rw [hUP]
    have hPrevious : e (j-1)=4+9*carry e (E-(j-1)) := by
      simpa only [j,predecessor_successor] using hPreviousAt
    have hULJ : carry u j=0 := calc
      carry u j=(u p+1)/10 := hOutU
      _=0 := by rw [hUP]
    have hTLJ : carry T j=1 := calc
      carry T j=T p/10 := hOutTAt
      _=1 := by rw [hTP]
    have hRLJ : carry R j=0 := calc
      carry R j=(R p+1)/10 := hOutRAt
      _=0 := by rw [hRP]
    have hUBJ : carry u (L-j)=1 := hEtaP
    have hTBJ : carry T (L-j)=0 := hThetaP
    have hRBJ : carry R (L-j)=0 := hPhiP
    have hPoint := actual_low_zero_one_zero_back_one_zero_zero u L j hu hjL
      hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hCover
    have hRows : OddFiveTerminalRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hPoint.1
    obtain ⟨hLower,hUpper⟩ := five_row_range (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows
    obtain ⟨hC1,hC8,hValue⟩ := four_offset (u j) hLower hUpper
    have hMatch := matched_incoming e u E L j 4 (u j-4) he hEL heg heu hj0 hjE
      hPrevious hCurrentLow hValue hC1 hC8
    have hAliases := matched_cases (e j) (carry e (E-j)) (carry e (j+1))
      (u j-4) hEBackJ hMatch.1 hMatch.2
    apply Or.inr
    apply Or.inl
    refine ⟨hUP,hTP,hRP,hQP,hPreviousAt,hOldLow,hULJ,hTLJ,hRLJ,
      hUBJ,hTBJ,hRBJ,hPoint,hMatch.1,hMatch.2,hAliases,?_⟩
    by_cases hEqual : j=selected
    · have hAtExit : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
        simpa only [hEqual] using hExitAt
      have hEleven := five_row_selected (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAtExit
      exact Or.inr ⟨hEqual,hEleven,hAtExit⟩
    · have hBefore := strict_of_le_ne j selected hjLe hEqual
      have hQJ := hPrefixAt j hStart hBefore
      have hTen := five_row_strict (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hQJ
      exact Or.inl ⟨hBefore,hQJ,hTen⟩
  · obtain ⟨hUP,hTP,hRP,hEtaP,hThetaP,hPhiP⟩ := hSix
    have hPreviousAt : e p=5+9*carry e (E-p) := calc
      e p=(u p-1)+9*carry e (E-p) := hOldValue
      _=5+9*carry e (E-p) := by rw [hUP]
    have hPrevious : e (j-1)=5+9*carry e (E-(j-1)) := by
      simpa only [j,predecessor_successor] using hPreviousAt
    have hULJ : carry u j=0 := calc
      carry u j=(u p+1)/10 := hOutU
      _=0 := by rw [hUP]
    have hTLJ : carry T j=1 := calc
      carry T j=T p/10 := hOutTAt
      _=1 := by rw [hTP]
    have hRLJ : carry R j=1 := calc
      carry R j=(R p+1)/10 := hOutRAt
      _=1 := by rw [hRP]
    have hUBJ : carry u (L-j)=1 := hEtaP
    have hTBJ : carry T (L-j)=1 := hThetaP
    have hRBJ : carry R (L-j)=0 := hPhiP
    have hGrowth := growth_identity e E j he heg hj0 hjE
    rw [heu j hjL,hPrevious] at hGrowth
    have hOutput := output_bounded e j
    have hUpper := five_previous_upper (u j) (output e j)
      (carry e (E-(j-1))) (carry e (E-j)) hOutput hEBackJ hGrowth
    have hPoint := actual_low_zero_one_one_back_one_one_zero u L j hu hjL
      hU0 hT0 hR0 hULJ hUBJ hTLJ hTBJ hRLJ hRBJ hUpper hCover
    have hPointCopy := hPoint
    obtain ⟨hNewRows,hNewOutU,hNewOutT,hNewOutR⟩ := hPointCopy
    have hRows : OddSixTerminalRows (u j) (T j) (R j) (Q j)
        (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) := hNewRows
    obtain ⟨hUJ,hTJ,hRJ,hEtaJ,hThetaJ⟩ := six_row_common (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows
    have hAtOutT : carry T (j+1)=(T j+1)/10 := hNewOutT
    have hAtOutR : carry R (j+1)=(R j+1)/10 := hNewOutR
    have hULNext : carry u (j+1)=1 := calc
      carry u (j+1)=u j/10 := hNewOutU
      _=1 := by rw [hUJ]
    have hTLNext : carry T (j+1)=1 := calc
      carry T (j+1)=(T j+1)/10 := hAtOutT
      _=1 := by rw [hTJ]
    have hRLNext : carry R (j+1)=0 := calc
      carry R (j+1)=(R j+1)/10 := hAtOutR
      _=0 := by rw [hRJ]
    have hOldBack := carry_bounded e E he.2.2.1 (E-(j-1)) (Nat.sub_le _ _)
    have hEInner := carry_bounded e E he.2.2.1 (E-(j+1)) (Nat.sub_le _ _)
    have hColumn := column_equation e j
    rw [hCurrentLow] at hColumn
    have hBackEquation := back_equation e E j he hjE
    rw [hUJ] at hGrowth
    obtain ⟨hOldZero,hBackOne,hDigitNine,hENine,hNextZero,hInnerOne⟩ :=
      five_fifteen_mismatch (e j) (carry e (E-(j-1))) (carry e (E-j))
        (carry e (E-(j+1))) (carry e (j+1)) (output e j)
        (he.2.2.1 j hjE) hOldBack hEBackJ hEInner hOutput hGrowth hColumn hBackEquation
    have hOldZeroAt : carry e (E-p)=0 := by
      simpa only [j,predecessor_successor] using hOldZero
    have hEFive : e p=5 := by
      simpa only [hOldZeroAt,Nat.mul_zero,Nat.add_zero] using hPreviousAt
    have hELowZero : carry e j=0 := hOldLow.trans hOldZeroAt
    have hEqual : j=selected := by
      apply Classical.byContradiction
      intro hNotEqual
      have hBefore := strict_of_le_ne j selected hjLe hNotEqual
      let k := j+1
      have hkLe : k≤selected := Nat.succ_le_of_lt hBefore
      have hkE : k<E := Nat.lt_of_le_of_lt hkLe hSelected
      have hkL : k<L := Nat.lt_trans hkE (grown_width_lt E L hEL)
      have hk0 : 0<k := Nat.zero_lt_succ j
      have hPrevNine : e (k-1)=9 := by
        simpa only [k,predecessor_successor] using hENine
      have hPrevBackOne : carry e (E-(k-1))=1 := by
        simpa only [k,predecessor_successor] using hBackOne
      have hNextGrowth := growth_identity e E k he heg hk0 hkE
      rw [heu k hkL,hPrevNine,hPrevBackOne,Nat.mul_one] at hNextGrowth
      have hNextBack := carry_bounded e E he.2.2.1 (E-k) (Nat.sub_le _ _)
      have hSmall := mismatch_nine_upper (u k) (output e k) (carry e (E-k))
        (output_bounded e k) hNextBack hNextGrowth
      have hLarge := ElevenFiveFourMirroredZeroOneOneNoTen.actual_one_low_two_reflected_carries_lower_fourteen
        u L k hu hkL hU0 hULNext hEtaJ hThetaJ
      exact fourteen_not_upper_nine (u k) hLarge hSmall
    have hAtExit : Q j=10 ∨ Q j=11 ∨ Q j=14 := by
      simpa only [hEqual] using hExitAt
    obtain ⟨hQTen,hPhiOne⟩ := six_row_selected (u j) (T j) (R j) (Q j)
      (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1))) hRows hAtExit
    exact Or.inr (Or.inr ⟨hUP,hTP,hRP,hQP,hPreviousAt,hOldLow,hULJ,hTLJ,hRLJ,
      hUBJ,hTBJ,hRBJ,hPoint,hEqual,hQTen,hUJ,hTJ,hRJ,hEtaJ,hThetaJ,hPhiOne,
      hULNext,hTLNext,hRLNext,hEFive,hOldZeroAt,hELowZero,hENine,hDigitNine,
      hBackOne,hInnerOne,hNextZero⟩)

theorem selected_odd_one_ten_terminal_departures
    (e u : Nat → Nat) (E L i selected : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hi : i<E)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) i=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))

    (hFour : u i=4) (hBefore : i<selected) (hSelectedRoom : selected<E)
    (hPrefix : ∀ j, i≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9)
    (hExit : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q selected=10 ∨ Q selected=11 ∨ Q selected=14) :
  (((((let j := i+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    (i<selected ∧ selected<L ∧
      (∀ k, i≤k → k<selected → Q k=9) ∧
      (Q selected=10 ∨ Q selected=11 ∨ Q selected=14)) ∧
    FourFollowing e u E L i ∧
    ((j<selected ∧ Q j=9 ∧
        FourNextStrictRows (u j) (T j) (R j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))) ∨
     (j=selected ∧
        FourNextExitRows (u j) (T j) (R j) (Q j)
          (carry u (L-(j+1))) (carry T (L-(j+1))) (carry R (L-(j+1)))))) ∧
  (u (i+1)=4 → OddFourFourNineProgress e u E L i selected)) ∧
  (u (i+1)=7 → OddSevenFollowing e u E L i selected) ∧
  (i+1<selected → u (i+1)=8 → OddEightFollowing e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected → OddEightNineProgress e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected → OddOneTenCorridor e u E L i selected)) ∧
  (u (i+1)=8 → i+2<selected →
    let m := ((i+1)+1)+1
    ∀ count, OddOneTenStop e u E L m selected count →
      let p := (m+2*count)+1
      p<selected → OddTerminalSuccessor e u E L p selected) := by
  have hParent := selected_odd_eight_one_ten_corridor e u E L i selected
    he hu hEL heg heu hi0 hi hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB
    hPrevious hELow hFour hBefore hSelectedRoom hPrefix hExit
  refine ⟨hParent,?_⟩
  intro _hEight _hNextStrict
  let m := ((i+1)+1)+1
  change ∀ count, OddOneTenStop e u E L m selected count →
    ((m+2*count)+1)<selected →
    OddTerminalSuccessor e u E L ((m+2*count)+1) selected
  intro count hStop hStrict
  let p := (m+2*count)+1
  obtain ⟨_hFrame,_hStopLe,_hStopRoom,hNotNine,hIncoming,_hRecords,_hAllNine,
    _hPosition⟩ := hStop
  have hAtIncoming : OddOneTenIncoming e u E L p := hIncoming
  have hAtNotNine : u p≠9 := hNotNine
  have hStart : i≤p := stop_after_start i m count (original_start_before_m i)
  have hAtPrefix : ∀ j, p≤j → j<selected →
      nextColumns (nextColumns (nextColumns u L) L) L j=9 := by
    intro j hj hBeforeSelected
    exact hPrefix j (Nat.le_trans hStart hj) hBeforeSelected
  exact physical_strict_odd_terminal_successor e u E L p selected
    he hu hEL heg heu hU0 hT0 hR0 hAtIncoming hAtNotNine hStrict hSelectedRoom hAtPrefix hExit


end P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures
