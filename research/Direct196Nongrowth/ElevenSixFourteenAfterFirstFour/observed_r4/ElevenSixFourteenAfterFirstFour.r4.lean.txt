import P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition

/-!
The column after a selected first U-four, on the supplied A/E/U rows.
The seven-case profile keeps the next Q cover as an explicit conditional premise.
The separate no-immediate-NineRunState endpoint needs no next-Q cover or extra room.
The complete first-four state/profile is retained; every cut is an actual carry.
No inverse search, orbit census or native execution is part of this source.
-/
namespace P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction ElevenSixFourteenUniformNineRun ElevenSixFourteenUniformFirstFourTransition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def AfterFourOutgoingProfile (u : Nat → Nat) (L z : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(z+1))
  let theta := carry T (L-(z+1))
  let phi := carry R (L-(z+1))
  (u z=4 ∨ u z=7 ∨ u z=8) ∧ carry u (z+1)=0 ∧
  ((u z=4 ∧ T z=9 ∧ R z=9 ∧ Q z=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ carry T (z+1)=0 ∧ carry R (z+1)=0) ∨
   (u z=7 ∧ T z=14 ∧ R z=9 ∧ Q z=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=0) ∨
   (u z=7 ∧ T z=15 ∧ R z=10 ∧ Q z=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=7 ∧ T z=15 ∧ R z=10 ∧ Q z=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=7 ∧ T z=15 ∧ R z=11 ∧ Q z=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=8 ∧ T z=16 ∧ R z=12 ∧ Q z=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1) ∨
   (u z=8 ∧ T z=17 ∧ R z=14 ∧ Q z=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ carry T (z+1)=1 ∧ carry R (z+1)=1))

def AfterFourEProfile (e u : Nat → Nat) (E z : Nat) : Prop :=
  (u z=4 → e z=9 ∧ carry e (E-z)=0 ∧ carry e (E-(z+1))=0 ∧ carry e (z+1)=1) ∧
  (u z=7 → (e z=2 ∧ carry e (E-z)=0 ∧ carry e (z+1)=0) ∨
    (e z=11 ∧ carry e (E-z)=1 ∧ carry e (z+1)=1)) ∧
  (u z=8 → (e z=3 ∧ carry e (E-z)=0 ∧ carry e (z+1)=0) ∨
    (e z=12 ∧ carry e (E-z)=1 ∧ carry e (z+1)=1))

def AfterFourAProfile (a e u : Nat → Nat) (A i k : Nat) : Prop :=
  let j := i+1
  let z := j+1
  (k=4 →
    (u z=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=0 ∧ carry a (A-(z+1))=1) ∨
    (u z=7 ∧ e z=2 ∧ a z=12 ∧ carry a (z+1)=1) ∨
    (u z=8 ∧ e z=3 ∧ a z=13 ∧ carry a (z+1)=1)) ∧
  (k=5 → a j=9 →
    (u z=4 ∧ e z=9 ∧ a z=0 ∧ carry a (z+1)=0) ∨
    (u z=7 ∧ e z=11 ∧ a z=2 ∧ carry a (z+1)=0) ∨
    (u z=8 ∧ e z=12 ∧ a z=3 ∧ carry a (z+1)=0)) ∧
  (k=5 → a j=18 →
    (carry a (A-z)=0 ∧
      ((u z=4 ∧ e z=9 ∧ a z=0 ∧ carry a (z+1)=0) ∨
       (u z=7 ∧ e z=11 ∧ a z=2 ∧ carry a (z+1)=0) ∨
       (u z=8 ∧ e z=12 ∧ a z=3 ∧ carry a (z+1)=0))) ∨
    (carry a (A-z)=1 ∧
      ((u z=4 ∧ e z=9 ∧ a z=9 ∧ carry a (z+1)=1 ∧ carry a (A-(z+1))=1) ∨
       (u z=7 ∧ e z=11 ∧ a z=11 ∧ carry a (z+1)=1) ∨
       (u z=8 ∧ e z=12 ∧ a z=12 ∧ carry a (z+1)=1))))

private theorem back_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (N-i) = (q i + carry q (N-(i+1))) / 10 := by
  have h := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have he : N-1-i = N-(i+1) := by omega
  simpa only [he] using h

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

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem after_four_scalar
    (x y z q eta theta phi ul tl rl : Nat)
    (_heta : eta ≤ 1) (_htheta : theta ≤ 1) (_hphi : phi ≤ 1)
    (_hx : x ≤ 18) (_hy : y ≤ 18) (_hz : z ≤ 18)
    (_hUB : 0 = (x+eta)/10) (_hTB : 1 = (y+theta)/10)
    (_hRB : 1 = (z+phi)/10)
    (_hUL : ul = x/10) (_hTL : tl = y/10) (_hRL : rl = z/10)
    (_hUT : y+10*ul = 2*x+eta)
    (_hTR : z+10*(tl+1) = 2*y+theta)
    (_hRQ : q+10*(rl+1) = 2*z+phi)
    (hQ : q=0 ∨ q=1 ∨ q=2 ∨ q=4 ∨ q=9) :
    (x=4 ∨ x=7 ∨ x=8) ∧ ul=0 ∧
    ((x=4 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ tl=0 ∧ rl=0) ∨
     (x=7 ∧ y=14 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=1 ∧ phi=1 ∧ tl=1 ∧ rl=0) ∨
     (x=7 ∧ y=15 ∧ z=10 ∧ q=0 ∧ eta=1 ∧ theta=0 ∧ phi=0 ∧ tl=1 ∧ rl=1) ∨
     (x=7 ∧ y=15 ∧ z=10 ∧ q=1 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ tl=1 ∧ rl=1) ∨
     (x=7 ∧ y=15 ∧ z=11 ∧ q=2 ∧ eta=1 ∧ theta=1 ∧ phi=0 ∧ tl=1 ∧ rl=1) ∨
     (x=8 ∧ y=16 ∧ z=12 ∧ q=4 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ tl=1 ∧ rl=1) ∨
     (x=8 ∧ y=17 ∧ z=14 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1 ∧ tl=1 ∧ rl=1)) := by
  have hx9 : x ≤ 9 := by omega
  have hul0 : ul = 0 := by omega
  by_cases hy9 : y ≤ 9
  · have hyEq : y = 9 := by omega
    have htheta1 : theta = 1 := by omega
    have htl0 : tl = 0 := by omega
    have hx4 : x = 4 := by omega
    have heta1 : eta = 1 := by omega
    have hz9 : z = 9 := by omega
    have hphi1 : phi = 1 := by omega
    have hrl0 : rl = 0 := by omega
    have hq9 : q = 9 := by omega
    exact ⟨Or.inl hx4,hul0,Or.inl
      ⟨hx4,hyEq,hz9,hq9,heta1,htheta1,hphi1,htl0,hrl0⟩⟩
  · have htl1 : tl = 1 := by omega
    by_cases hz9 : z ≤ 9
    · have hzEq : z = 9 := by omega
      have hphi1 : phi = 1 := by omega
      have hrl0 : rl = 0 := by omega
      have hy14 : y = 14 := by omega
      have htheta1 : theta = 1 := by omega
      have hx7 : x = 7 := by omega
      have heta0 : eta = 0 := by omega
      have hq9 : q = 9 := by omega
      exact ⟨Or.inr (Or.inl hx7),hul0,Or.inr (Or.inl
        ⟨hx7,hy14,hzEq,hq9,heta0,htheta1,hphi1,htl1,hrl0⟩)⟩
    · have hrl1 : rl = 1 := by omega
      rcases hQ with hq0 | hq1 | hq2 | hq4 | hq9
      · have hz10 : z = 10 := by omega
        have hphi0 : phi = 0 := by omega
        have hy15 : y = 15 := by omega
        have htheta0 : theta = 0 := by omega
        have hx7 : x = 7 := by omega
        have heta1 : eta = 1 := by omega
        exact ⟨Or.inr (Or.inl hx7),hul0,Or.inr (Or.inr (Or.inl
          ⟨hx7,hy15,hz10,hq0,heta1,htheta0,hphi0,htl1,hrl1⟩))⟩
      · have hz10 : z = 10 := by omega
        have hphi1 : phi = 1 := by omega
        have hy15 : y = 15 := by omega
        have htheta0 : theta = 0 := by omega
        have hx7 : x = 7 := by omega
        have heta1 : eta = 1 := by omega
        exact ⟨Or.inr (Or.inl hx7),hul0,Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hx7,hy15,hz10,hq1,heta1,htheta0,hphi1,htl1,hrl1⟩)))⟩
      · have hz11 : z = 11 := by omega
        have hphi0 : phi = 0 := by omega
        have hy15 : y = 15 := by omega
        have htheta1 : theta = 1 := by omega
        have hx7 : x = 7 := by omega
        have heta1 : eta = 1 := by omega
        exact ⟨Or.inr (Or.inl hx7),hul0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hx7,hy15,hz11,hq2,heta1,htheta1,hphi0,htl1,hrl1⟩))))⟩
      · have hz12 : z = 12 := by omega
        have hphi0 : phi = 0 := by omega
        have hy16 : y = 16 := by omega
        have htheta0 : theta = 0 := by omega
        have hx8 : x = 8 := by omega
        have heta0 : eta = 0 := by omega
        exact ⟨Or.inr (Or.inr hx8),hul0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hx8,hy16,hz12,hq4,heta0,htheta0,hphi0,htl1,hrl1⟩)))))⟩
      · have hz14 : z = 14 := by omega
        have hphi1 : phi = 1 := by omega
        have hy17 : y = 17 := by omega
        have htheta0 : theta = 0 := by omega
        have hx8 : x = 8 := by omega
        have heta1 : eta = 1 := by omega
        exact ⟨Or.inr (Or.inr hx8),hul0,Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨hx8,hy17,hz14,hq9,heta1,htheta0,hphi1,htl1,hrl1⟩)))))⟩

private theorem after_four_e_scalar
    (u e el eb ebNext : Nat)
    (_he : e ≤ 18) (_heb : eb ≤ 1) (_hebNext : ebNext ≤ 1)
    (_hback : eb = (e+ebNext)/10)
    (_hlow : el = (e+1)/10)
    (_hout : u = (e+1)%10+4+eb) :
    (u=4 → e=9 ∧ eb=0 ∧ ebNext=0 ∧ el=1) ∧
    (u=7 → (e=2 ∧ eb=0 ∧ el=0) ∨ (e=11 ∧ eb=1 ∧ el=1)) ∧
    (u=8 → (e=3 ∧ eb=0 ∧ el=0) ∨ (e=12 ∧ eb=1 ∧ el=1)) := by
  refine ⟨?_,?_,?_⟩
  · intro h4
    have heb0 : eb = 0 := by omega
    have he9 : e = 9 := by omega
    exact ⟨he9,heb0,by omega,by omega⟩
  · intro h7
    by_cases heb0 : eb = 0
    · exact Or.inl ⟨by omega,heb0,by omega⟩
    · have heb1 : eb = 1 := by omega
      exact Or.inr ⟨by omega,heb1,by omega⟩
  · intro h8
    by_cases heb0 : eb = 0
    · exact Or.inl ⟨by omega,heb0,by omega⟩
    · have heb1 : eb = 1 := by omega
      exact Or.inr ⟨by omega,heb1,by omega⟩

private theorem phase_four_next_scalar
    (u e a al ab : Nat)
    (_ha : a≤18) (_hab : ab≤1)
    (_hBack : 1=(a+ab)/10) (_hLow : al=a/10) (_hOut : e=a%10)
    (hU : u=4 ∨ u=7 ∨ u=8)
    (hE4 : u=4 → e=9) (hE7 : u=7 → e=2 ∨ e=11) (hE8 : u=8 → e=3 ∨ e=12) :
    (u=4 ∧ e=9 ∧ a=9 ∧ al=0 ∧ ab=1) ∨
    (u=7 ∧ e=2 ∧ a=12 ∧ al=1) ∨
    (u=8 ∧ e=3 ∧ a=13 ∧ al=1) := by
  have he9 : e≤9 := by omega
  rcases hU with h4 | h7 | h8
  · have he := hE4 h4
    exact Or.inl ⟨h4,he,by omega,by omega,by omega⟩
  · have he : e=2 := by
      rcases hE7 h7 with he2 | he11 <;> omega
    exact Or.inr (Or.inl ⟨h7,he,by omega,by omega⟩)
  · have he : e=3 := by
      rcases hE8 h8 with he3 | he12 <;> omega
    exact Or.inr (Or.inr ⟨h8,he,by omega,by omega⟩)

private theorem phase_five_nine_next_scalar
    (u e a al ab : Nat)
    (_ha : a≤18) (_hab : ab≤1)
    (_hBack : 0=(a+ab)/10) (_hLow : al=a/10) (_hOut : e=a%10+9)
    (hU : u=4 ∨ u=7 ∨ u=8)
    (hE4 : u=4 → e=9) (hE7 : u=7 → e=2 ∨ e=11) (hE8 : u=8 → e=3 ∨ e=12) :
    (u=4 ∧ e=9 ∧ a=0 ∧ al=0) ∨
    (u=7 ∧ e=11 ∧ a=2 ∧ al=0) ∨
    (u=8 ∧ e=12 ∧ a=3 ∧ al=0) := by
  have he9 : 9≤e := by omega
  have ha9 : a≤9 := by omega
  rcases hU with h4 | h7 | h8
  · have he := hE4 h4
    exact Or.inl ⟨h4,he,by omega,by omega⟩
  · have he : e=11 := by
      rcases hE7 h7 with he2 | he11 <;> omega
    exact Or.inr (Or.inl ⟨h7,he,by omega,by omega⟩)
  · have he : e=12 := by
      rcases hE8 h8 with he3 | he12 <;> omega
    exact Or.inr (Or.inr ⟨h8,he,by omega,by omega⟩)

private theorem phase_five_eighteen_next_scalar
    (u e a al c d : Nat)
    (_ha : a≤18) (_hc : c≤1) (_hd : d≤1)
    (_hBack : c=(a+d)/10) (_hLow : al=(a+1)/10)
    (_hOut : e=(a+1)%10+8+c)
    (hU : u=4 ∨ u=7 ∨ u=8)
    (hE4 : u=4 → e=9) (hE7 : u=7 → e=2 ∨ e=11) (hE8 : u=8 → e=3 ∨ e=12) :
    (c=0 ∧
      ((u=4 ∧ e=9 ∧ a=0 ∧ al=0) ∨
       (u=7 ∧ e=11 ∧ a=2 ∧ al=0) ∨
       (u=8 ∧ e=12 ∧ a=3 ∧ al=0))) ∨
    (c=1 ∧
      ((u=4 ∧ e=9 ∧ a=9 ∧ al=1 ∧ d=1) ∨
       (u=7 ∧ e=11 ∧ a=11 ∧ al=1) ∨
       (u=8 ∧ e=12 ∧ a=12 ∧ al=1))) := by
  have he8 : 8≤e := by omega
  by_cases hc0 : c=0
  · apply Or.inl
    refine ⟨hc0,?_⟩
    have ha9 : a≤9 := by omega
    rcases hU with h4 | h7 | h8
    · have he := hE4 h4
      exact Or.inl ⟨h4,he,by omega,by omega⟩
    · have he : e=11 := by
        rcases hE7 h7 with he2 | he11 <;> omega
      exact Or.inr (Or.inl ⟨h7,he,by omega,by omega⟩)
    · have he : e=12 := by
        rcases hE8 h8 with he3 | he12 <;> omega
      exact Or.inr (Or.inr ⟨h8,he,by omega,by omega⟩)
  · have hc1 : c=1 := by omega
    apply Or.inr
    refine ⟨hc1,?_⟩
    rcases hU with h4 | h7 | h8
    · have he := hE4 h4
      exact Or.inl ⟨h4,he,by omega,by omega,by omega⟩
    · have he : e=11 := by
        rcases hE7 h7 with he2 | he11 <;> omega
      exact Or.inr (Or.inl ⟨h7,he,by omega,by omega⟩)
    · have he : e=12 := by
        rcases hE8 h8 with he3 | he12 <;> omega
      exact Or.inr (Or.inr ⟨h8,he,by omega,by omega⟩)

private theorem outgoing_after_four
    (u : Nat → Nat) (L z : Nat)
    (hu : Admissible L u) (hz : z<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u z=0) (hUB : carry u (L-z)=0)
    (hTL : carry (nextColumns u L) z=0)
    (hTB : carry (nextColumns u L) (L-z)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) z=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-z)=1)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q z=0 ∨ Q z=1 ∨ Q z=2 ∨ Q z=4 ∨ Q z=9) :
    AfterFourOutgoingProfile u L z := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T z=0 at hTL
  change carry T (L-z)=1 at hTB
  change carry R z=0 at hRL
  change carry R (L-z)=1 at hRB
  change Q z=0 ∨ Q z=1 ∨ Q z=2 ∨ Q z=4 ∨ Q z=9 at hCover
  have wU : nextWidth u L=L := by
    unfold nextWidth
    exact if_pos (show carry u L = 0 from hU0)
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have wT : nextWidth T L=L := by
    unfold nextWidth
    exact if_pos (show carry T L = 0 from hT0)
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hEta := carry_bounded u L hu.2.2.1 (L-(z+1)) (Nat.sub_le L (z+1))
  have hTheta := carry_bounded T L hT.2.2.1 (L-(z+1)) (Nat.sub_le L (z+1))
  have hPhi := carry_bounded R L hR.2.2.1 (L-(z+1)) (Nat.sub_le L (z+1))
  have ub := back_equation u L z hu hz
  have tb := back_equation T L z hT hz
  have rb := back_equation R L z hR hz
  rw [hUB] at ub
  rw [hTB] at tb
  rw [hRB] at rb
  have ul : carry u (z+1)=u z/10 := by
    change (u z+carry u z)/10=u z/10
    rw [hUL,Nat.add_zero]
  have tl : carry T (z+1)=T z/10 := by
    change (T z+carry T z)/10=T z/10
    rw [hTL,Nat.add_zero]
  have rl : carry R (z+1)=R z/10 := by
    change (R z+carry R z)/10=R z/10
    rw [hRL,Nat.add_zero]
  have ut := nongrowth_equation u L z hu hz hU0
  change T z+10*(carry u (z+1)+carry u (L-z)) =
    2*u z+carry u z+carry u (L-(z+1)) at ut
  rw [hUL,hUB] at ut
  have ut' : T z+10*carry u (z+1)=2*u z+carry u (L-(z+1)) := by omega
  have tr := nongrowth_equation T L z hT hz hT0
  change R z+10*(carry T (z+1)+carry T (L-z)) =
    2*T z+carry T z+carry T (L-(z+1)) at tr
  rw [hTL,hTB] at tr
  have tr' : R z+10*(carry T (z+1)+1)=2*T z+carry T (L-(z+1)) := by omega
  have rq := nongrowth_equation R L z hR hz hR0
  change Q z+10*(carry R (z+1)+carry R (L-z)) =
    2*R z+carry R z+carry R (L-(z+1)) at rq
  rw [hRL,hRB] at rq
  have rq' : Q z+10*(carry R (z+1)+1)=2*R z+carry R (L-(z+1)) := by omega
  exact after_four_scalar (u z) (T z) (R z) (Q z)
    (carry u (L-(z+1))) (carry T (L-(z+1))) (carry R (L-(z+1)))
    (carry u (z+1)) (carry T (z+1)) (carry R (z+1))
    hEta hTheta hPhi (hu.2.2.1 z hz) (hT.2.2.1 z hz) (hR.2.2.1 z hz)
    ub tb rb ul tl rl ut' tr' rq' hCover

private theorem incoming_e_after_four
    (e u : Nat → Nat) (E L j : Nat)
    (he : Admissible E e) (hEL : L=E+1)
    (heg : carry e E=1)
    (heu : ∀ r, r<L → nextColumns e E r=u r)
    (hroom : j+1<E)
    (hEprev : e j=14) (hELow : carry e (j+1)=1)
    (hEBack : carry e (E-j)=1) :
    AfterFourEProfile e u E (j+1) := by
  have hzL : j+1<L := by omega
  have hPrev : (j+1)-1=j := by omega
  have hGrowth := growth_identity e E (j+1) he heg (by omega) hroom
  rw [hPrev,heu (j+1) hzL,hEprev,hEBack] at hGrowth
  have hOut : u (j+1)=(e (j+1)+1)%10+4+carry e (E-(j+1)) := by
    have hOutput : output e (j+1)=(e (j+1)+1)%10 := by
      change (e (j+1)+carry e (j+1))%10=(e (j+1)+1)%10
      rw [hELow]
    rw [hOutput] at hGrowth
    omega
  have hBack := back_equation e E (j+1) he hroom
  have hLow : carry e ((j+1)+1)=(e (j+1)+1)/10 := by
    change (e (j+1)+carry e (j+1))/10=(e (j+1)+1)/10
    rw [hELow]
  have hEBound := carry_bounded e E he.2.2.1 (E-(j+1)) (Nat.sub_le E (j+1))
  have hENextBound := carry_bounded e E he.2.2.1 (E-((j+1)+1)) (Nat.sub_le E ((j+1)+1))
  exact after_four_e_scalar (u (j+1)) (e (j+1)) (carry e ((j+1)+1))
    (carry e (E-(j+1))) (carry e (E-((j+1)+1)))
    (he.2.2.1 (j+1) hroom) hEBound hENextBound hBack hLow hOut

private theorem incoming_a_after_four
    (a e u : Nat → Nat) (A E i k : Nat)
    (ha : Admissible A a) (hAE : E=A+1)
    (hag : carry a A=1)
    (hae : ∀ r, r<E → nextColumns a A r=e r)
    (hroom : (i+1)+1<A)
    (hFirst : FirstFourPhaseProfile a e A E i k)
    (hU : u ((i+1)+1)=4 ∨ u ((i+1)+1)=7 ∨ u ((i+1)+1)=8)
    (hEP : AfterFourEProfile e u E ((i+1)+1)) :
    AfterFourAProfile a e u A i k := by
  let j := i+1
  let z := j+1
  have hzA : z<A := hroom
  have hzE : z<E := by omega
  have hz0 : 0<z := by dsimp [z,j]; omega
  have hPrev : z-1=j := by dsimp [z]
  have hGrowth := growth_identity a A z ha hag hz0 hzA
  rw [hPrev,hae z hzE] at hGrowth
  have hBack := back_equation a A z ha hzA
  have hLow : carry a (z+1)=(a z+carry a z)/10 := by rfl
  have hABound := ha.2.2.1 z hzA
  have hBackBound := carry_bounded a A ha.2.2.1 (A-z) (Nat.sub_le A z)
  have hNextBackBound := carry_bounded a A ha.2.2.1 (A-(z+1)) (Nat.sub_le A (z+1))
  change u z=4 ∨ u z=7 ∨ u z=8 at hU
  have hE4 : u z=4 → e z=9 := fun h4 => (hEP.1 h4).1
  have hE7 : u z=7 → e z=2 ∨ e z=11 := by
    intro h7
    rcases hEP.2.1 h7 with h2 | h11
    · exact Or.inl h2.1
    · exact Or.inr h11.1
  have hE8 : u z=8 → e z=3 ∨ e z=12 := by
    intro h8
    rcases hEP.2.2 h8 with h3 | h12
    · exact Or.inl h3.1
    · exact Or.inr h12.1
  unfold FirstFourPhaseProfile at hFirst
  obtain ⟨_hE14,_hEL,_hEB,_hEBNext,_hALBound,_hABBound,
    _hALNextBound,_hABNextBound,hCases⟩ := hFirst
  dsimp only [AfterFourAProfile]
  rcases hCases with hFour | hFiveNine | hFiveEighteen
  · obtain ⟨hk4,_hPrevious,haNine,_hLowJ,_hBackPrevious,
      hBackJ,hLowZ,hBackZ,_hNextRoom⟩ := hFour
    change a j=9 at haNine
    change carry a (A-j)=1 at hBackJ
    change carry a z=0 at hLowZ
    change carry a (A-z)=1 at hBackZ
    refine ⟨?_,?_,?_⟩
    · intro _hk
      have hOutput : output a z=a z%10 := by
        change (a z+carry a z)%10=a z%10
        rw [hLowZ,Nat.add_zero]
      have hOut : e z=a z%10 := by
        rw [haNine,hBackJ,hBackZ,hOutput] at hGrowth
        omega
      have hb : 1=(a z+carry a (A-(z+1)))/10 := by
        simpa only [hBackZ] using hBack
      have hl : carry a (z+1)=a z/10 := by
        simpa only [hLowZ,Nat.add_zero] using hLow
      exact phase_four_next_scalar (u z) (e z) (a z)
        (carry a (z+1)) (carry a (A-(z+1)))
        hABound hNextBackBound hb hl hOut hU hE4 hE7 hE8
    · intro hk5 _haNine
      omega
    · intro hk5 _haEighteen
      omega
  · obtain ⟨hk5,_hPrevious,haNine,_hLowJ,_hBackPrevious,
      hBackJ,hLowZ,hBackZ,_hNextRoom⟩ := hFiveNine
    change a j=9 at haNine
    change carry a (A-j)=0 at hBackJ
    change carry a z=0 at hLowZ
    change carry a (A-z)=0 at hBackZ
    refine ⟨?_,?_,?_⟩
    · intro hk4
      omega
    · intro _hk _haNine
      have hOutput : output a z=a z%10 := by
        change (a z+carry a z)%10=a z%10
        rw [hLowZ,Nat.add_zero]
      have hOut : e z=a z%10+9 := by
        rw [haNine,hBackJ,hBackZ,hOutput] at hGrowth
        omega
      have hb : 0=(a z+carry a (A-(z+1)))/10 := by
        simpa only [hBackZ] using hBack
      have hl : carry a (z+1)=a z/10 := by
        simpa only [hLowZ,Nat.add_zero] using hLow
      exact phase_five_nine_next_scalar (u z) (e z) (a z)
        (carry a (z+1)) (carry a (A-(z+1)))
        hABound hNextBackBound hb hl hOut hU hE4 hE7 hE8
    · intro _hk hA18
      change a j=18 at hA18
      omega
  · obtain ⟨hk5,haEighteen,hBackJ,hLowZ,_hPrevious⟩ := hFiveEighteen
    change a j=18 at haEighteen
    change carry a (A-j)=1 at hBackJ
    change carry a z=1 at hLowZ
    refine ⟨?_,?_,?_⟩
    · intro hk4
      omega
    · intro _hk hA9
      change a j=9 at hA9
      omega
    · intro _hk _haEighteen
      have hOutput : output a z=(a z+1)%10 := by
        change (a z+carry a z)%10=(a z+1)%10
        rw [hLowZ]
      have hOut : e z=(a z+1)%10+8+carry a (A-z) := by
        rw [haEighteen,hBackJ,hOutput] at hGrowth
        omega
      have hl : carry a (z+1)=(a z+1)/10 := by
        simpa only [hLowZ] using hLow
      exact phase_five_eighteen_next_scalar (u z) (e z) (a z)
        (carry a (z+1)) (carry a (A-z)) (carry a (A-(z+1)))
        hABound hBackBound hNextBackBound hBack hl hOut hU hE4 hE7 hE8

private theorem one_low_precludes_nine_state
    (a e u : Nat → Nat) (A E L z : Nat)
    (hLow : carry e z=1) :
    ∀ k, ¬ NineRunState a e u A E L z k := by
  intro k hState
  unfold NineRunState at hState
  obtain ⟨_hk,_ha,_hal,hE9,hEL0,_hEB,_hEBNext,_hUL,_hUB,_hTL,_hTB,_hRL,_hRB⟩ := hState
  have hNext : carry e (z+1)=(9+1)/10 := by
    change (e z+carry e z)/10=(9+1)/10
    rw [hE9,hLow]
  have hNextOne : carry e (z+1)=1 := hNext
  have hNe : (0 : Nat)≠1 := by decide
  exact hNe (hEL0.symm.trans hNextOne)

theorem same_rows_after_first_four_with_ordinary_cover
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E = A+1) (hEL : L = E+1)
    (hag : carry a A = 1) (heg : carry e E = 1)
    (hae : ∀ j, j < E → nextColumns a A j = e j)
    (heu : ∀ j, j < L → nextColumns e E j = u j)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hroom : i+1 < A)
    (hstate : NineRunState a e u A E L i k)
    (hFour : u (i+1) = 4)
    (hNextRoom : (i+1)+1<A)
    (hNextQ : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q ((i+1)+1)=0 ∨ Q ((i+1)+1)=1 ∨ Q ((i+1)+1)=2 ∨
      Q ((i+1)+1)=4 ∨ Q ((i+1)+1)=9) :
    (NineRunState a e u A E L i k ∧
    OutgoingNineProfile u L (i+1) ∧
    FirstFourPhaseProfile a e A E i k) ∧
    AfterFourOutgoingProfile u L ((i+1)+1) ∧
    AfterFourEProfile e u E ((i+1)+1) ∧
    AfterFourAProfile a e u A i k := by
  have hzE : (i+1)+1<E := by omega
  have hzL : (i+1)+1<L := by omega
  have hFirst := same_rows_first_four_phase a e u A E L i k
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour
  have hO := hFirst.2.1
  unfold OutgoingNineProfile at hO
  obtain ⟨_hUcover,hUB,_hTnine,hTB,_hRnine,hRB,_hQnine,hTL,hRL,hULcases⟩ := hO
  have hUL : carry u ((i+1)+1)=0 := by
    rcases hULcases with h4 | h9
    · exact h4.2
    · have hNe : (4 : Nat)≠9 := by decide
      exact False.elim (hNe (hFour.symm.trans h9.1))
  have hOut := outgoing_after_four u L ((i+1)+1) hu hzL
    hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hNextQ
  have hEP := incoming_e_after_four e u E L (i+1) he hEL heg heu hzE
    hFirst.2.2.1 hFirst.2.2.2.1 hFirst.2.2.2.2.1
  have hAP := incoming_a_after_four a e u A E i k ha hAE hag hae hNextRoom
    hFirst.2.2 hOut.1 hEP
  exact ⟨hFirst,hOut,hEP,hAP⟩

theorem same_rows_first_four_precludes_immediate_nine_state
    (a e u : Nat → Nat) (A E L i k : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E = A+1) (hEL : L = E+1)
    (hag : carry a A = 1) (heg : carry e E = 1)
    (hae : ∀ j, j < E → nextColumns a A j = e j)
    (heu : ∀ j, j < L → nextColumns e E j = u j)
    (hU0 : carry u L = 0)
    (hT0 : carry (nextColumns u L) L = 0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L = 0)
    (hroom : i+1 < A)
    (hstate : NineRunState a e u A E L i k)
    (hFour : u (i+1) = 4) :
    (NineRunState a e u A E L i k ∧
    OutgoingNineProfile u L (i+1) ∧
    FirstFourPhaseProfile a e A E i k) ∧
    ∀ nextPhase, ¬ NineRunState a e u A E L ((i+1)+1) nextPhase := by
  have hFirst := same_rows_first_four_phase a e u A E L i k
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hroom hstate hFour
  exact ⟨hFirst,one_low_precludes_nine_state a e u A E L ((i+1)+1) hFirst.2.2.2.1⟩

end P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour.same_rows_after_first_four_with_ordinary_cover
#print axioms P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour.same_rows_first_four_precludes_immediate_nine_state
