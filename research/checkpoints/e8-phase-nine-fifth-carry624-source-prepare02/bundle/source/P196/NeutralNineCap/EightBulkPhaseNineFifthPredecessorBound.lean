import P196.NeutralNineCap.EightBulkPhaseNineCarryRefinement

/-! A preceding-edge obstruction for the SAME positive 304*k return.
Under the actual phase-nine suffix [6,10,10,6], the phase-eight terminal
equation and four neighboring even updates bound the fifth-last phase-nine
coefficient by eleven. The accepted Carry relation then bounds it by ten.

The width-five case retains its true complete-row predecessor at index seven.
No phase-eight equality, occurrence, independently selected inlet, or return
existence is assumed. This new source has not been compiled.
-/
namespace NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkEvenTerminalBoundary
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkPhaseNineCarryRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private theorem terminal_eight_pair
    (d l e : Nat) (hd : d≤18) (hl : l≤1)
    (he : e=(d+l)/10) (ht : 1=e+d%10) :
    d=1 ∨ d=10 := by
  by_cases small : d<10
  · have remainder : d%10=d := Nat.mod_eq_of_lt small
    rw [remainder] at ht
    have firstBound : d≤1 := by omega
    have quotient : (d+l)/10=0 := by omega
    rw [quotient] at he
    omega
  · have lower : 10≤d := by omega
    have carryQuotient : (d+l)/10=1 := by omega
    have quotient : d/10=1 := by omega
    have remainder : d%10=d-10 := by omega
    rw [carryQuotient] at he
    rw [remainder] at ht
    omega

private theorem terminal_six_predecessor
    (d p e l h : Nat)
    (hd : d=1 ∨ d=10) (hp : p≤18) (he : e≤1)
    (hl : l=(p+e)/10) (hh : h=d/10)
    (hout : 6=(d+l)%10+(p+h)%10) :
    p=5 ∨ p=14 := by
  have lowBit : l≤1 := by omega
  rcases hd with rfl | rfl
  · have high : h=0 := by omega
    have firstRemainder : (1+l)%10=1+l :=
      Nat.mod_eq_of_lt (by omega)
    rw [high,firstRemainder,Nat.add_zero] at hout
    by_cases small : p<10
    · have remainder : p%10=p := Nat.mod_eq_of_lt small
      rw [remainder] at hout
      have carryQuotient : (p+e)/10=0 := by omega
      rw [carryQuotient] at hl
      omega
    · have lower : 10≤p := by omega
      have carryQuotient : (p+e)/10=1 := by omega
      have quotient : p/10=1 := by omega
      have remainder : p%10=p-10 := by omega
      rw [carryQuotient] at hl
      rw [remainder] at hout
      omega
  · have high : h=1 := by omega
    have firstQuotient : (10+l)/10=1 := by omega
    have firstRemainder : (10+l)%10=0+l := by omega
    rw [high,firstRemainder] at hout
    by_cases small : p≤8
    · have carryQuotient : (p+e)/10=0 := by omega
      have remainder : (p+1)%10=p+1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [carryQuotient] at hl
      rw [remainder] at hout
      omega
    · by_cases boundary : p=9
      · subst p
        change 6=0+l+0 at hout
        omega
      · have lower : 10≤p := by omega
        have carryQuotient : (p+e)/10=1 := by omega
        have quotient : (p+1)/10=1 := by omega
        have remainder : (p+1)%10=p-9 := by omega
        rw [carryQuotient] at hl
        rw [remainder] at hout
        omega

private theorem ten_predecessor
    (x p e l h r : Nat)
    (hx : x=5 ∨ x=14) (hp : p≤18) (he : e≤1) (hr : r≤1)
    (hl : l=(p+e)/10) (hh : h=(x+r)/10)
    (hout : 10=(x+l)%10+(p+h)%10) :
    p=5 ∨ p=14 := by
  have lowBit : l≤1 := by omega
  rcases hx with rfl | rfl
  · have high : h=0 := by omega
    have firstRemainder : (5+l)%10=5+l :=
      Nat.mod_eq_of_lt (by omega)
    rw [high,firstRemainder,Nat.add_zero] at hout
    by_cases small : p<10
    · have remainder : p%10=p := Nat.mod_eq_of_lt small
      rw [remainder] at hout
      have carryQuotient : (p+e)/10=0 := by omega
      rw [carryQuotient] at hl
      omega
    · have lower : 10≤p := by omega
      have carryQuotient : (p+e)/10=1 := by omega
      have quotient : p/10=1 := by omega
      have remainder : p%10=p-10 := by omega
      rw [carryQuotient] at hl
      rw [remainder] at hout
      omega
  · have high : h=1 := by omega
    have firstQuotient : (14+l)/10=1 := by omega
    have firstRemainder : (14+l)%10=4+l := by omega
    rw [high,firstRemainder] at hout
    by_cases small : p≤8
    · have carryQuotient : (p+e)/10=0 := by omega
      have remainder : (p+1)%10=p+1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [carryQuotient] at hl
      rw [remainder] at hout
      omega
    · by_cases boundary : p=9
      · subst p
        change 10=4+l+0 at hout
        omega
      · have lower : 10≤p := by omega
        have carryQuotient : (p+e)/10=1 := by omega
        have quotient : (p+1)/10=1 := by omega
        have remainder : (p+1)%10=p-9 := by omega
        rw [carryQuotient] at hl
        rw [remainder] at hout
        omega

private theorem six_predecessor
    (x p e l h r : Nat)
    (hx : x=5 ∨ x=14) (hp : p≤18) (he : e≤1) (hr : r≤1)
    (hl : l=(p+e)/10) (hh : h=(x+r)/10)
    (hout : 6=(x+l)%10+(p+h)%10) :
    p=1 ∨ p=10 := by
  have lowBit : l≤1 := by omega
  rcases hx with rfl | rfl
  · have high : h=0 := by omega
    have firstRemainder : (5+l)%10=5+l :=
      Nat.mod_eq_of_lt (by omega)
    rw [high,firstRemainder,Nat.add_zero] at hout
    by_cases small : p<10
    · have remainder : p%10=p := Nat.mod_eq_of_lt small
      rw [remainder] at hout
      have carryQuotient : (p+e)/10=0 := by omega
      rw [carryQuotient] at hl
      omega
    · have lower : 10≤p := by omega
      have carryQuotient : (p+e)/10=1 := by omega
      have quotient : p/10=1 := by omega
      have remainder : p%10=p-10 := by omega
      rw [carryQuotient] at hl
      rw [remainder] at hout
      omega
  · have high : h=1 := by omega
    have firstQuotient : (14+l)/10=1 := by omega
    have firstRemainder : (14+l)%10=4+l := by omega
    rw [high,firstRemainder] at hout
    by_cases small : p≤8
    · have carryQuotient : (p+e)/10=0 := by omega
      have remainder : (p+1)%10=p+1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [carryQuotient] at hl
      rw [remainder] at hout
      omega
    · by_cases boundary : p=9
      · subst p
        change 6=4+l+0 at hout
        omega
      · have lower : 10≤p := by omega
        have carryQuotient : (p+e)/10=1 := by omega
        have quotient : (p+1)/10=1 := by omega
        have remainder : (p+1)%10=p-9 := by omega
        rw [carryQuotient] at hl
        rw [remainder] at hout
        omega

private theorem fifth_image_upper
    (z p e l h r y : Nat)
    (hz : z=1 ∨ z=10) (hp : p≤18) (he : e≤1) (hr : r≤1)
    (hl : l=(p+e)/10) (hh : h=(z+r)/10)
    (hy : y=(z+l)%10+(p+h)%10) :
    y≤11 := by
  have lowBit : l≤1 := by omega
  rcases hz with rfl | rfl
  · have high : h=0 := by omega
    have firstRemainder : (1+l)%10=1+l :=
      Nat.mod_eq_of_lt (by omega)
    have lastRemainderBound : (p+0)%10≤9 := by omega
    rw [high,firstRemainder] at hy
    omega
  · have high : h=1 := by omega
    have firstQuotient : (10+l)/10=1 := by omega
    have firstRemainder : (10+l)%10=l := by omega
    have lastRemainderBound : (p+1)%10≤9 := by omega
    rw [high,firstRemainder] at hy
    omega

/-- Five consecutive cells of one actual preceding row; p is its actual
left neighbor and e is the forward carry entering that neighbor. -/
private theorem preceding_even_suffix
    (A B L H : Nat → Nat) (p e : Nat)
    (hA : ∀ i, A i≤18) (hL : ∀ i, L i≤1)
    (hp : p≤18) (he : e≤1)
    (hlow : ∀ i, i≤4 → L (i+1)=(A i+L i)/10)
    (hhigh : ∀ i, i≤4 → H i=(A i+H (i+1))/10)
    (hend : H 5=0)
    (inlet : L 0=(p+e)/10)
    (first : B 0=(A 0+L 0)%10+(p+H 0)%10)
    (step : ∀ i, 1≤i → i≤4 →
      B i=(A i+L i)%10+(A (i-1)+H i)%10)
    (terminal : 1=L 5+A 4%10)
    (h1 : B 1=6) (h2 : B 2=10)
    (h3 : B 3=10) (h4 : B 4=6) :
    (A 4=1 ∨ A 4=10) ∧
    (A 3=5 ∨ A 3=14) ∧
    (A 2=5 ∨ A 2=14) ∧
    (A 1=5 ∨ A 1=14) ∧
    (A 0=1 ∨ A 0=10) ∧ B 0≤11 ∧ (p=0 → B 0=1) := by
  have high4 : H 4=A 4/10 := by
    simpa only [hend,Nat.add_zero] using hhigh 4 (by decide)
  have high4bit : H 4≤1 := by
    have bound := hA 4
    omega
  have high3bit : H 3≤1 := by
    have bound := hA 3
    have eq : H 3=(A 3+H 4)/10 := hhigh 3 (by decide)
    omega
  have high2bit : H 2≤1 := by
    have bound := hA 2
    have eq : H 2=(A 2+H 3)/10 := hhigh 2 (by decide)
    omega
  have high1bit : H 1≤1 := by
    have bound := hA 1
    have eq : H 1=(A 1+H 2)/10 := hhigh 1 (by decide)
    omega
  have d : A 4=1 ∨ A 4=10 :=
    terminal_eight_pair (A 4) (L 4) (L 5)
      (hA 4) (hL 4) (hlow 4 (by decide)) terminal
  have c : A 3=5 ∨ A 3=14 :=
    terminal_six_predecessor (A 4) (A 3) (L 3) (L 4) (H 4)
      d (hA 3) (hL 3) (hlow 3 (by decide)) high4
      (h4.symm.trans (step 4 (by decide) (by decide)))
  have b : A 2=5 ∨ A 2=14 :=
    ten_predecessor (A 3) (A 2) (L 2) (L 3) (H 3) (H 4)
      c (hA 2) (hL 2) high4bit
      (hlow 2 (by decide)) (hhigh 3 (by decide))
      (h3.symm.trans (step 3 (by decide) (by decide)))
  have a : A 1=5 ∨ A 1=14 :=
    ten_predecessor (A 2) (A 1) (L 1) (L 2) (H 2) (H 3)
      b (hA 1) (hL 1) high3bit
      (hlow 1 (by decide)) (hhigh 2 (by decide))
      (h2.symm.trans (step 2 (by decide) (by decide)))
  have z : A 0=1 ∨ A 0=10 :=
    six_predecessor (A 1) (A 0) (L 0) (L 1) (H 1) (H 2)
      a (hA 0) (hL 0) high2bit
      (hlow 0 (by decide)) (hhigh 1 (by decide))
      (h1.symm.trans (step 1 (by decide) (by decide)))
  have upper : B 0≤11 :=
    fifth_image_upper (A 0) p e (L 0) (H 0) (H 1) (B 0)
      z hp he high1bit inlet (hhigh 0 (by decide)) first
  have zero (hp0 : p=0) : B 0=1 := by
    have high0 : H 0=(A 0+H 1)/10 := hhigh 0 (by decide)
    have carryQuotient : (p+e)/10=0 := by omega
    have low0 : L 0=0 := inlet.trans carryQuotient
    rcases z with hz | hz
    · have high : H 0=0 := by omega
      rw [hz,low0,hp0,high] at first
      exact first
    · have high : H 0=1 := by omega
      rw [hz,low0,hp0,high] at first
      exact first
  exact ⟨d,c,b,a,z,upper,zero⟩

/-- A necessary preceding-row description for the same physical suffix.
The three middle alternatives are independent necessities, not an equality
premise or a realization assertion. At width five, the left neighbor used
inside the proof is complete-row index seven, in the actual bulk. -/
theorem returning_phase_nine_suffix_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    (capCell k R 8 1=1 ∨ capCell k R 8 1=10) ∧
    (capCell k R 8 2=5 ∨ capCell k R 8 2=14) ∧
    (capCell k R 8 3=5 ∨ capCell k R 8 3=14) ∧
    (capCell k R 8 4=5 ∨ capCell k R 8 4=14) ∧
    (capCell k R 8 5=1 ∨ capCell k R 8 5=10) ∧
    capCell k R 9 5≤11 ∧
    ((R 0).length=5 →
      capCell k R 9 5=1 ∧ fifthLastLowAtNine k R=1) := by
  let Q := fun u => fullRow k R u
  let j := 3+(R 0).length
  let A := fun u i => cell (Q u) (j+i)
  let L := fun u i => lowAt (Q u) (rightFrameAt u).lowIn (j+i)
  let H := fun u i => highAt (Q u) (rightFrameAt u).highIn (j+i)
  let p := cell (Q 8) (j-1)
  let e := lowAt (Q 8) (rightFrameAt 8).lowIn (j-1)
  have hedge (u : Nat) : Accept (rightFrameAt u) (Q u) (Q (u+1)) :=
    existingPhaseElevenEdge k R hk h u
  have hlen (u : Nat) : (Q u).length=j+5 := by
    have hb8 := (existingPhaseElevenPorts u).1
    have hr := existingPhaseElevenWidth k R hk h u
    simp only [Q,fullRow,List.length_append,hb8,hr,j]
    omega
  have hcap (u i : Nat) (hi : i≤4) : A u i=capCell k R u (5-i) := by
    have hb8 : (word u).length=8 := (existingPhaseElevenPorts u).1
    have hj : j+i=(word u).length+((R 0).length-(5-i)) := by
      rw [hb8]
      dsimp [j]
      omega
    change (word u++periodicRow (304*k) R u).getD (j+i) 0=
      (periodicRow (304*k) R u).getD ((R 0).length-(5-i)) 0
    rw [hj]
    exact existingPhaseElevenAppendGet (word u) (periodicRow (304*k) R u)
      ((R 0).length-(5-i))
  have hA (u i : Nat) : A u i≤18 :=
    existingPhaseElevenCellBound (Q u) (hedge u).1 (j+i)
  have hL (u i : Nat) : L u i≤1 :=
    existingPhaseElevenLowBound (Q u) (hedge u).1 (rightFrameAt u).lowIn
      (j+i) (low_in_le u)
  have hp : p≤18 :=
    existingPhaseElevenCellBound (Q 8) (hedge 8).1 (j-1)
  have he : e≤1 :=
    existingPhaseElevenLowBound (Q 8) (hedge 8).1 (rightFrameAt 8).lowIn
      (j-1) (low_in_le 8)
  have hlow (i : Nat) (hi : i≤4) :
      L 8 (i+1)=(A 8 i+L 8 i)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn (j+i)
      (by rw [hlen]; exact existingCarry06TailLt j 4 i hi)
    simpa only [A,L,Nat.add_assoc] using hh
  have hhigh (i : Nat) (hi : i≤4) :
      H 8 i=(A 8 i+H 8 (i+1))/10 := by
    have hh := existingPhaseElevenHighSucc (Q 8) (rightFrameAt 8).highIn (j+i)
      (by rw [hlen]; exact existingCarry06TailLt j 4 i hi)
    simpa only [A,H,Nat.add_assoc] using hh
  have highEnd : H 8 5=0 := by
    change exitCarry ((Q 8).drop (j+5)).reverse (rightFrameAt 8).highIn=0
    rw [←hlen 8,List.drop_length]
    rfl
  have lowEnd : L 8 5=exitCarry (Q 8) (lowIn 8) := by
    change exitCarry ((Q 8).take (j+5)) (rightFrameAt 8).lowIn=_
    rw [←hlen 8,List.take_length]
    rfl
  have inlet : L 8 0=(p+e)/10 := by
    have hh := existingPhaseElevenLowSucc (Q 8) (rightFrameAt 8).lowIn (j-1)
      (by rw [hlen]; exact existingCarry06PredecessorLt j 5 (by decide))
    have hj : j-1+1=j :=
      existingCarry06PredecessorSucc 3 (R 0).length (by decide)
    simpa only [L,p,e,hj,Nat.add_zero] using hh
  have first : A 9 0=(A 8 0+L 8 0)%10+(p+H 8 0)%10 := by
    have crop : (rightFrameAt 8).targetLeft.length=0 := rfl
    have parity : 8%2=0 := by decide
    have hs := right_cap_interior_step 8 j (Q 8) (Q 9)
      (hedge 8) (existingCarry06AnchorPositive 3 (R 0).length 0 (by decide))
      (by rw [hlen]; exact existingCarry06TailLt j 4 0 (by decide))
      (by rw [crop]; exact Nat.zero_le _)
      (by
        rw [crop,Nat.sub_zero,hlen]
        exact existingCarry06TailLt j 4 0 (by decide))
    simpa only [A,L,H,p,cell,crop,Nat.sub_zero,Nat.add_zero,parity,ite_true] using hs
  have step (i : Nat) (hi : 1≤i) (hi4 : i≤4) :
      A 9 i=(A 8 i+L 8 i)%10+(A 8 (i-1)+H 8 i)%10 := by
    have crop : (rightFrameAt 8).targetLeft.length=0 := rfl
    have parity : 8%2=0 := by decide
    have hj : j+i-1=j+(i-1) := existingCarry06PredecessorIndex j i hi
    have hs := right_cap_interior_step 8 (j+i) (Q 8) (Q 9)
      (hedge 8) (existingCarry06AnchorPositive 3 (R 0).length i (by decide))
      (by rw [hlen]; exact existingCarry06TailLt j 4 i hi4)
      (by rw [crop]; exact Nat.zero_le _)
      (by rw [crop,Nat.sub_zero,hlen]; exact existingCarry06TailLt j 4 i hi4)
    simpa only [A,L,H,cell,crop,Nat.sub_zero,parity,ite_true,hj] using hs
  have last : (Q 8).reverse.headD 0=A 8 4 := by
    exact existingPhaseNineRefinementReverseHead (Q 8) (j+4)
      (by rw [hlen]; omega)
  have terminal : 1=L 8 5+A 8 4%10 := by
    have ht := even_edge_last_output 8 (periodicRow (304*k) R 8) (Q 9)
      (by rw [existingPhaseElevenWidth k R hk h 8]; omega)
      (hedge 8) (by rfl) (by rfl)
      (by change (Q 8).length=(Q 9).length; rw [hlen,hlen])
    change 5=4+exitCarry (Q 8) (lowIn 8)+((Q 8).reverse.headD 0+0)%10 at ht
    rw [←lowEnd,last,Nat.add_zero] at ht
    omega
  have h1 : A 9 1=6 := (hcap 9 1 (by decide)).trans ha
  have h2 : A 9 2=10 := (hcap 9 2 (by decide)).trans hb
  have h3 : A 9 3=10 := (hcap 9 3 (by decide)).trans hc
  have h4 : A 9 4=6 := (hcap 9 4 (by decide)).trans hd
  have result := preceding_even_suffix (A 8) (A 9) (L 8) (H 8) p e
    (hA 8) (hL 8) hp he hlow hhigh highEnd inlet first step terminal h1 h2 h3 h4
  have c80 : A 8 0=capCell k R 8 5 := hcap 8 0 (by decide)
  have c81 : A 8 1=capCell k R 8 4 := hcap 8 1 (by decide)
  have c82 : A 8 2=capCell k R 8 3 := hcap 8 2 (by decide)
  have c83 : A 8 3=capCell k R 8 2 := hcap 8 3 (by decide)
  have c84 : A 8 4=capCell k R 8 1 := hcap 8 4 (by decide)
  have c90 : A 9 0=capCell k R 9 5 := hcap 9 0 (by decide)
  have widthFive (hwidth : (R 0).length=5) :
      capCell k R 9 5=1 ∧ fifthLastLowAtNine k R=1 := by
    have zero : p=0 := by
      dsimp [p,j,Q,fullRow,cell]
      rw [hwidth]
      rfl
    have hy : A 9 0=1 := result.2.2.2.2.2.2 zero
    refine ⟨c90.symm.trans hy,?_⟩
    unfold fifthLastLowAtNine
    rw [hwidth]
    rfl
  refine ⟨?_,?_,?_,?_,?_,?_,widthFive⟩
  · simpa only [c84] using result.1
  · simpa only [c83] using result.2.1
  · simpa only [c82] using result.2.2.1
  · simpa only [c81] using result.2.2.2.1
  · simpa only [c80] using result.2.2.2.2.1
  · simpa only [c90] using result.2.2.2.2.2.1

/-- The actual preceding phase eliminates both upper alternatives fourteen
and fifteen left by the later-edge relation. This does not supply the
assumed phase-nine suffix or exclude every returning history. -/
theorem returning_phase_nine_fifth_last_le_ten
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 5≤(R 0).length)
    (ha : capCell k R 9 4=6)
    (hb : capCell k R 9 3=10)
    (hc : capCell k R 9 2=10)
    (hd : capCell k R 9 1=6) :
    capCell k R 9 5≤10 := by
  have preceding := returning_phase_nine_suffix_predecessor k R hk h hw ha hb hc hd
  have upper : capCell k R 9 5≤11 := preceding.2.2.2.2.2.1
  have relation := returning_phase_nine_fifth_last_late_twenty_relation
    k R hk h hw ha hb hc hd
  rcases relation with h0 | h1 <;> omega

#print axioms returning_phase_nine_suffix_predecessor
#print axioms returning_phase_nine_fifth_last_le_ten
end NeutralNineCap.EightBulkPhaseNineFifthPredecessorBound
