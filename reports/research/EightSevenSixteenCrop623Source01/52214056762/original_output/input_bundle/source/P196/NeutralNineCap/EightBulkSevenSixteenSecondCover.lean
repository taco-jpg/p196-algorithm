import P196.NeutralNineCap.EightBulkLeftBoundaryCropClock

/-!
SOURCE ONLY, UNCOMPILED.
A SAME positive304*k return with width at least two and phase8 head7
or16 has a restricted actual second coefficient. No later cap coefficient,
eighteen interval, independent carry choice, or occurrence is assumed.
Current source cells are8 and9; at width two, successor scan10 is terminal.
The reverse inlet is always rightFrameAt.highIn.
-/
namespace NeutralNineCap.EightBulkSevenSixteenSecondCover

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkLeftBoundaryCropClock

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingSevenSixteenPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))

macro "existingSevenSixteenWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))

macro "existingSevenSixteenFrameHigh" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.frame_high_bound))

macro "existingSevenSixteenCellBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.cell_bound))

macro "existingSevenSixteenHighBound" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_bound))

macro "existingSevenSixteenLowSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.low_succ))

macro "existingSevenSixteenHighSucc" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.high_succ))

macro "existingSevenSixteenTenQuotientOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkLeftBoundaryCropClock
    `NeutralNineCap.EightBulkLeftBoundaryCropClock.repair02_ten_quotient_one))

private structure TwoCellTrace (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ u j, A u j≤18
  high_bits : ∀ u j, H u j≤1
  low : ∀ u j, 8≤j → j≤9 → L u (j+1)=(A u j+L u j)/10
  high : ∀ u j, 8≤j → j≤9 → H u j=(A u j+H u (j+1))/10
  step : ∀ u, 8≤u → u≤14 → ∀ j, 8≤j → j≤9 →
    A (u+1) j=if u%2=0 then
      (A u j+L u j)%10+(A u (j-1)+H u j)%10
    else (A u j+L u j)%10+(A u j+H u (j+1))%10
  left_low : ∀ u, 8≤u → u≤14 → L u 8=u%2
  even_bulk : ∀ u, (u=8 ∨ u=10 ∨ u=12 ∨ u=14) → A u 7=0

private theorem actual_two_cell_trace
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length) :
    TwoCellTrace
      (fun u j => cell (fullRow k R u) j)
      (fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j)
      (fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j) := by
  have length (u : Nat) : (fullRow k R u).length=8+(R 0).length := by
    have bulk := (existingSevenSixteenPorts u).1
    have cap := existingSevenSixteenWidth k R hk h u
    simp only [fullRow,List.length_append,bulk,cap]
  refine { bounds := ?_, high_bits := ?_, low := ?_, high := ?_,
    step := ?_, left_low := ?_, even_bulk := ?_ }
  · intro u j
    exact existingSevenSixteenCellBound (fullRow k R u)
      (existingLocalColumnEdge k R hk h u).1 j
  · intro u j
    exact existingSevenSixteenHighBound (fullRow k R u)
      (existingLocalColumnEdge k R hk h u).1
      (rightFrameAt u).highIn j (existingSevenSixteenFrameHigh u)
  · intro u j _hj0 hj1
    exact existingSevenSixteenLowSucc (fullRow k R u)
      (rightFrameAt u).lowIn j (by rw [length]; omega)
  · intro u j _hj0 hj1
    exact existingSevenSixteenHighSucc (fullRow k R u)
      (rightFrameAt u).highIn j (by rw [length]; omega)
  · intro u hu0 hu1 j hj0 hj1
    have crop : (rightFrameAt u).targetLeft.length=0 := by
      have clocks : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
      rcases clocks with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have edge := right_cap_interior_step u j
      (fullRow k R u) (fullRow k R (u+1))
      (existingLocalColumnEdge k R hk h u)
      (by omega) (by rw [length]; omega)
      (by rw [crop]; omega)
      (by rw [crop,Nat.sub_zero,length]; omega)
    simpa only [cell,crop,Nat.sub_zero] using edge
  · intro u hu0 hu1
    have clocks : u=8 ∨ u=9 ∨ u=10 ∨ u=11 ∨ u=12 ∨ u=13 ∨ u=14 := by omega
    rcases clocks with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro u hu
    rcases hu with rfl | rfl | rfl | rfl <;> rfl

private theorem even_first_to_seven
    (A L H : Nat → Nat → Nat) (tr : TwoCellTrace A L H)
    (u : Nat) (hu : u=8 ∨ u=10 ∨ u=12 ∨ u=14)
    (ha : A u 8=7 ∨ A u 8=16) : A (u+1) 8=7 := by
  have lo : 8≤u := by rcases hu with rfl | rfl | rfl | rfl <;> omega
  have hi : u≤14 := by rcases hu with rfl | rfl | rfl | rfl <;> omega
  have even : u%2=0 := by rcases hu with rfl | rfl | rfl | rfl <;> decide
  have left : L u 8=0 := by simpa only [even] using tr.left_low u lo hi
  have bulk : A u 7=0 := tr.even_bulk u hu
  have bit := tr.high_bits u 9
  have small : H u 8<10 := by have hb := tr.high_bits u 8; omega
  have scan : H u 8=(A u 8+H u 9)/10 :=
    tr.high u 8 (by decide) (by decide)
  have edge := tr.step u lo hi 8 (by decide) (by decide)
  have eq : A (u+1) 8=A u 8%10+H u 8 := by
    simpa only [even,ite_true,left,bulk,Nat.add_zero,Nat.zero_add,
      Nat.mod_eq_of_lt small] using edge
  rw [scan] at eq
  rcases ha with h7 | h16
  · have quotient : (7+H u 9)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [h7,quotient] at eq
    exact eq
  · have quotient : (16+H u 9)/10=1 :=
      existingSevenSixteenTenQuotientOne (16+H u 9) (by omega) (by omega)
    rw [h16,quotient] at eq
    exact eq

private theorem odd_first_to_sixteen
    (A L H : Nat → Nat → Nat) (tr : TwoCellTrace A L H)
    (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13)
    (ha : A u 8=7) (hh : H u 9=1) : A (u+1) 8=16 := by
  have lo : 8≤u := by rcases hu with rfl | rfl | rfl <;> omega
  have hi : u≤14 := by rcases hu with rfl | rfl | rfl <;> omega
  have odd : ¬u%2=0 := by rcases hu with rfl | rfl | rfl <;> decide
  have parity : u%2=1 := by omega
  have left : L u 8=1 := by simpa only [parity] using tr.left_low u lo hi
  have edge := tr.step u lo hi 8 (by decide) (by decide)
  simpa only [odd,ite_false,left,ha,hh] using edge

private def PairStep (x t z : Nat) : Prop :=
  (22≤2*x+t ∧ 2*x+t≤28 ∧ z+13=2*x+t) ∨
  (31≤2*x+t ∧ 2*x+t≤37 ∧ z+22=2*x+t)

private theorem odd_even_high_certificate :
    ∀ (x : Fin 19) (t s r : Fin 2),
      let y := x.val%10+(x.val+t.val)%10
      let z := (y+1)%10+6+(y+s.val)/10
      10≤x.val+t.val → 10≤z+r.val → PairStep x.val t.val z := by
  decide

private theorem odd_even_high_linear
    (x t s r y z : Nat) (hx : x≤18)
    (ht : t≤1) (hs : s≤1) (hr : r≤1)
    (hin : 10≤x+t) (hout : 10≤z+r)
    (hy : y=x%10+(x+t)%10)
    (hz : z=(y+1)%10+6+(y+s)/10) :
    PairStep x t z := by
  subst y
  subst z
  exact odd_even_high_certificate
    ⟨x,by omega⟩ ⟨t,by omega⟩ ⟨s,by omega⟩ ⟨r,by omega⟩ hin hout

private theorem actual_second_pair_step
    (A L H : Nat → Nat → Nat) (tr : TwoCellTrace A L H)
    (u : Nat) (hu : u=9 ∨ u=11 ∨ u=13)
    (head : A u 8=7) (middle : A (u+1) 8=16)
    (enter : H u 9=1) (nextEnter : H (u+2) 9=1) :
    PairStep (A u 9) (H u 10) (A (u+2) 9) := by
  have lo : 8≤u := by rcases hu with rfl | rfl | rfl <;> omega
  have hi : u+1≤14 := by rcases hu with rfl | rfl | rfl <;> omega
  have odd : ¬u%2=0 := by rcases hu with rfl | rfl | rfl <;> decide
  have parity : u%2=1 := by omega
  have even : (u+1)%2=0 := by omega
  have leftOdd : L u 8=1 := by
    simpa only [parity] using tr.left_low u lo (by omega)
  have leftEven : L (u+1) 8=0 := by
    simpa only [even] using tr.left_low (u+1) (by omega) hi
  have lowOdd : L u 9=0 := by
    have eq := tr.low u 8 (by decide) (by decide)
    simpa only [head,leftOdd] using eq
  have lowEven : L (u+1) 9=1 := by
    have eq := tr.low (u+1) 8 (by decide) (by decide)
    simpa only [middle,leftEven] using eq
  have oddEdge := tr.step u lo (by omega) 9 (by decide) (by decide)
  have eqOdd : A (u+1) 9=A u 9%10+(A u 9+H u 10)%10 := by
    simpa only [odd,ite_false,lowOdd,Nat.add_zero] using oddEdge
  have evenEdge := tr.step (u+1) (by omega) hi 9 (by decide) (by decide)
  have middleBit := tr.high_bits (u+1) 9
  have middleMod : (16+H (u+1) 9)%10=6+H (u+1) 9 := by
    have quotient : (16+H (u+1) 9)/10=1 :=
      existingSevenSixteenTenQuotientOne (16+H (u+1) 9) (by omega) (by omega)
    have split := Nat.mod_add_div (16+H (u+1) 9) 10
    simp only [quotient,Nat.mul_one,Nat.one_mul] at split
    omega
  have middleHigh : H (u+1) 9=(A (u+1) 9+H (u+1) 10)/10 :=
    tr.high (u+1) 9 (by decide) (by decide)
  have eqEven : A (u+2) 9=
      (A (u+1) 9+1)%10+6+(A (u+1) 9+H (u+1) 10)/10 := by
    have eq : A (u+2) 9=
        (A (u+1) 9+1)%10+(16+H (u+1) 9)%10 := by
      simpa only [even,ite_true,lowEven,middle] using evenEdge
    rw [middleMod,middleHigh] at eq
    simpa only [Nat.add_assoc] using eq
  have inScan : H u 9=(A u 9+H u 10)/10 :=
    tr.high u 9 (by decide) (by decide)
  have outScan : H (u+2) 9=(A (u+2) 9+H (u+2) 10)/10 :=
    tr.high (u+2) 9 (by decide) (by decide)
  have inLarge : 10≤A u 9+H u 10 := by
    by_contra small
    have quotient : (A u 9+H u 10)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [enter,quotient] at inScan
    omega
  have outLarge : 10≤A (u+2) 9+H (u+2) 10 := by
    by_contra small
    have quotient : (A (u+2) 9+H (u+2) 10)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [nextEnter,quotient] at outScan
    omega
  exact odd_even_high_linear
    (A u 9) (H u 10) (H (u+1) 10) (H (u+2) 10)
    (A (u+1) 9) (A (u+2) 9)
    (tr.bounds u 9) (tr.high_bits u 10) (tr.high_bits (u+1) 10)
    (tr.high_bits (u+2) 10) inLarge outLarge eqOdd eqEven

private theorem three_pair_cover
    (x0 x1 x2 x3 t0 t1 t2 : Nat)
    (h0 : t0≤1) (h1 : t1≤1) (h2 : t2≤1)
    (p0 : PairStep x0 t0 x1)
    (p1 : PairStep x1 t1 x2)
    (p2 : PairStep x2 t2 x3) :
    (x0=12 ∧ t0=1) ∨ x0=13 ∨ x0=17 ∨ (x0=18 ∧ t0=0) := by
  unfold PairStep at p0 p1 p2
  rcases p0 with p0 | p0 <;>
    rcases p1 with p1 | p1 <;>
    rcases p2 with p2 | p2 <;> omega

private theorem even_eight_preimage_certificate :
    ∀ (large : Bool) (b : Fin 19) (t : Fin 2),
      let a := if large then 16 else 7
      let x := (b.val+a/10)%10+(a+(b.val+t.val)/10)%10
      (x=12 ∨ x=13 ∨ x=17 ∨ x=18) →
      ((b.val=5 ∨ b.val=14) ∧ x=12) ∨
      ((b.val=6 ∨ b.val=15) ∧ x=13) ∨
      (a=7 ∧ b.val=9 ∧ t.val=1 ∧ x=17) := by
  decide

private theorem even_eight_preimage
    (a b t x f : Nat) (ha : a=7 ∨ a=16)
    (hb : b≤18) (ht : t≤1)
    (eq : x=(b+a/10)%10+(a+(b+t)/10)%10)
    (cover : (x=12 ∧ f=1) ∨ x=13 ∨ x=17 ∨ (x=18 ∧ f=0)) :
    ((b=5 ∨ b=14) ∧ x=12 ∧ f=1) ∨
    ((b=6 ∨ b=15) ∧ x=13) ∨
    (a=7 ∧ b=9 ∧ t=1 ∧ x=17) := by
  have values : x=12 ∨ x=13 ∨ x=17 ∨ x=18 := by
    rcases cover with c12 | c13 | c17 | c18 <;> omega
  have pre : ((b=5 ∨ b=14) ∧ x=12) ∨
      ((b=6 ∨ b=15) ∧ x=13) ∨
      (a=7 ∧ b=9 ∧ t=1 ∧ x=17) := by
    rcases ha with rfl | rfl
    · rw [eq] at values ⊢
      exact even_eight_preimage_certificate false ⟨b,by omega⟩ ⟨t,by omega⟩ values
    · rw [eq] at values ⊢
      exact even_eight_preimage_certificate true ⟨b,by omega⟩ ⟨t,by omega⟩ values
  rcases pre with c12 | c13 | c17
  · have f1 : f=1 := by
      rcases cover with h12 | h13 | h17 | h18 <;> omega
    exact Or.inl ⟨c12.1,c12.2,f1⟩
  · exact Or.inr (Or.inl c13)
  · exact Or.inr (Or.inr c17)

/-- The actual second-cell alternatives retain the same successor scans.
No third cap cell or later eighteen interval is assumed. -/
theorem returning_phase_eight_seven_sixteen_second_profile
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length)
    (head : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=16) :
    (((cell (fullRow k R 8) 9=5 ∨ cell (fullRow k R 8) 9=14) ∧
      cell (fullRow k R 9) 9=12 ∧
      highAt (fullRow k R 9) (rightFrameAt 9).highIn 10=1) ∨
     ((cell (fullRow k R 8) 9=6 ∨ cell (fullRow k R 8) 9=15) ∧
      cell (fullRow k R 9) 9=13) ∨
     (cell (fullRow k R 8) 8=7 ∧ cell (fullRow k R 8) 9=9 ∧
      highAt (fullRow k R 8) (rightFrameAt 8).highIn 10=1 ∧
      cell (fullRow k R 9) 9=17)) := by
  let A := fun u j => cell (fullRow k R u) j
  let L := fun u j => lowAt (fullRow k R u) (rightFrameAt u).lowIn j
  let H := fun u j => highAt (fullRow k R u) (rightFrameAt u).highIn j
  have tr : TwoCellTrace A L H := actual_two_cell_trace k R hk h hw
  have a8 : A 8 8=7 ∨ A 8 8=16 := head
  have a9 : A 9 8=7 := even_first_to_seven A L H tr 8 (Or.inl rfl) a8
  have range9 : (A 9 8≤3 ∧ H 9 9=0) ∨
      (4≤A 9 8 ∧ A 9 8≤7 ∧ H 9 9=1) :=
    (returning_phase_eight_first_cap_range k R hk h (by omega)).2
  have h9 : H 9 9=1 := by rcases range9 with h0 | h1 <;> omega
  have a10 : A 10 8=16 :=
    odd_first_to_sixteen A L H tr 9 (Or.inl rfl) a9 h9
  have a11 : A 11 8=7 :=
    even_first_to_seven A L H tr 10 (Or.inr (Or.inl rfl)) (Or.inr a10)
  have crop := returning_first_cap_before_crop_profile k R hk h (by omega)
  have profile11 :
      (A 11 8=1 ∧ H 11 9=0) ∨ (A 11 8=3 ∧ H 11 9=0) ∨
      (A 11 8=5 ∧ H 11 9=1) ∨ (A 11 8=7 ∧ H 11 9=1) :=
    crop.2.2.2.2.2
  have h11 : H 11 9=1 := by
    rcases profile11 with h1 | h3 | h5 | h7 <;> omega
  have a12 : A 12 8=16 :=
    odd_first_to_sixteen A L H tr 11 (Or.inr (Or.inl rfl)) a11 h11
  have a13 : A 13 8=7 :=
    even_first_to_seven A L H tr 12 (Or.inr (Or.inr (Or.inl rfl))) (Or.inr a12)
  have profile13 : (A 13 8=3 ∧ H 13 9=0) ∨ (A 13 8=7 ∧ H 13 9=1) :=
    crop.2.2.2.1
  have h13 : H 13 9=1 := by rcases profile13 with h3 | h7 <;> omega
  have a14 : A 14 8=16 :=
    odd_first_to_sixteen A L H tr 13 (Or.inr (Or.inr rfl)) a13 h13
  have h15 : H 15 9=1 := crop.2.1
  have p0 : PairStep (A 9 9) (H 9 10) (A 11 9) :=
    actual_second_pair_step A L H tr 9 (Or.inl rfl) a9 a10 h9 h11
  have p1 : PairStep (A 11 9) (H 11 10) (A 13 9) :=
    actual_second_pair_step A L H tr 11 (Or.inr (Or.inl rfl)) a11 a12 h11 h13
  have p2 : PairStep (A 13 9) (H 13 10) (A 15 9) :=
    actual_second_pair_step A L H tr 13 (Or.inr (Or.inr rfl)) a13 a14 h13 h15
  have cover := three_pair_cover
    (A 9 9) (A 11 9) (A 13 9) (A 15 9)
    (H 9 10) (H 11 10) (H 13 10)
    (tr.high_bits 9 10) (tr.high_bits 11 10) (tr.high_bits 13 10) p0 p1 p2
  have left8 : L 8 8=0 := tr.left_low 8 (by decide) (by decide)
  have low8 : L 8 9=A 8 8/10 := by
    have eq := tr.low 8 8 (by decide) (by decide)
    simpa only [left8,Nat.add_zero] using eq
  have high8 : H 8 9=(A 8 9+H 8 10)/10 :=
    tr.high 8 9 (by decide) (by decide)
  have step8 := tr.step 8 (by decide) (by decide) 9 (by decide) (by decide)
  have even8 : 8%2=0 := by decide
  have preimage : A 9 9=(A 8 9+A 8 8/10)%10+
      (A 8 8+(A 8 9+H 8 10)/10)%10 := by
    simpa only [even8,ite_true,low8,high8] using step8
  exact even_eight_preimage (A 8 8) (A 8 9) (H 8 10) (A 9 9) (H 9 10)
    a8 (tr.bounds 8 9) (tr.high_bits 8 10) preimage cover

/-- A width-two necessary cover, with the head16 arm excluding second9. -/
theorem returning_phase_eight_seven_sixteen_second_cover
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (hw : 2≤(R 0).length)
    (head : cell (fullRow k R 8) 8=7 ∨ cell (fullRow k R 8) 8=16) :
    (cell (fullRow k R 8) 9=5 ∨ cell (fullRow k R 8) 9=6 ∨
      cell (fullRow k R 8) 9=9 ∨ cell (fullRow k R 8) 9=14 ∨
      cell (fullRow k R 8) 9=15) ∧
    (cell (fullRow k R 8) 8=16 → cell (fullRow k R 8) 9≠9) := by
  have profile :=
    returning_phase_eight_seven_sixteen_second_profile k R hk h hw head
  rcases profile with p12 | p13 | p17 <;> omega

#print axioms returning_phase_eight_seven_sixteen_second_profile
#print axioms returning_phase_eight_seven_sixteen_second_cover
end NeutralNineCap.EightBulkSevenSixteenSecondCover
