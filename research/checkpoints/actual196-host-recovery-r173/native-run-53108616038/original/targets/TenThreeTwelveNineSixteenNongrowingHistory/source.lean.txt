import Lean.PrivateName
import P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingSixthSelection
import P196.Actual196NongrowthAdjacency.C01FinalRowLocal

/-! SOURCE_ONLY_UNCOMPILED. Retain the supplied SAME nongrowing predecessors
at current sixth16, then refine the SAME growing fifth history at its B=0
boundary. Original NgCell, the accepted eighteen/one/zero boundary and the
accepted zero-balance scalar are reused. No inverse table is evaluated. -/
namespace P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingHistory
open P196.Actual196NongrowthAdjacency.TwoTenSeventeenElevenTenGrowingHistory
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "sixteenCell[" n:ident "]" : term => do
  let supplier := `P196.Direct196Overflow.BTenEighteenZeroNineReturn
  let owner := `Direct196Overflow.BTenEighteenZeroNineReturn
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (owner ++ n.getId))).raw⟩

macro "sixteenPrior[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.TenThreeTwelveNineNongrowingSixthSelection
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

macro "sixteenBoundary[" n:ident "]" : term => do
  let supplier := `P196.Actual196NongrowthAdjacency.C01FinalRowLocal
  return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier (supplier ++ n.getId))).raw⟩

private theorem one_zero_eighteen_from_original
    (x low far : Nat) (cell : sixteenCell[NgCell] x 1 0 18 low far) :
    x=8 ∧ low=0 ∧ far=1 := by
  obtain ⟨xBound,_lowBit,farBit,forward,reverse,balance⟩ := cell
  have lowDivision := Nat.mod_add_div (x+1) 10
  have highDivision := Nat.mod_add_div (x+far) 10
  rw [← forward] at lowDivision
  rw [← reverse] at highDivision
  have reversePort : SevenColumn.carry x far=0 := reverse.symm
  have emission : 18=SevenColumn.lowDigit x 1+SevenColumn.lowDigit x far := by
    change 18=(x+1)%10+(x+far)%10
    omega
  obtain ⟨value,farOne,nextLow⟩ :=
    sixteenBoundary[eighteen_one_zero_ports] x far (by omega)
      (by omega) reversePort emission
  exact ⟨value,forward.trans nextLow,farOne⟩

private theorem growing_eight_boundary_ports
    (q : Nat → Nat) (K r : Nat)
    (ad : Admissible K q) (room : 6≤K) (rbit : r≤1)
    (mode : DecimalDigits.carry q K=1)
    (previous : q 4=8+9*r)
    (low : DecimalDigits.carry q 5=r)
    (output : nextColumns q K 5=8) :
    ∃ z n, z≤1 ∧ n≤1 ∧
      q 5=9*z ∧ DecimalDigits.carry q 6=z ∧
      DecimalDigits.carry q (K-5)=z ∧
      DecimalDigits.carry q (K-6)=n ∧ z≤r ∧ z≤n := by
  let z := DecimalDigits.carry q (K-5)
  let n := DecimalDigits.carry q (K-6)
  have zbit : z≤1 :=
    DecimalDigits.carry_bounded q K ad.2.2.1 (K-5) (by omega)
  have nbit : n≤1 :=
    DecimalDigits.carry_bounded q K ad.2.2.1 (K-6) (by omega)
  have emitted := sixteenCell[growing_emission]
    q K 5 ad (by decide) (by omega) mode
  rw [output,previous,low] at emitted
  change 8=(q 5+r)%10+(8+9*r+z)%10 at emitted
  have shifted : (8+9*r+z)%10=4+(4+9*r+z)%10 := by
    rcases (show r=0 ∨ r=1 by omega) with rZero | rOne
    · rcases (show z=0 ∨ z=1 by omega) with zZero | zOne
      · rw [rZero,zZero] <;> decide
      · rw [rZero,zOne] <;> decide
    · rcases (show z=0 ∨ z=1 by omega) with zZero | zOne
      · rw [rOne,zZero] <;> decide
      · rw [rOne,zOne] <;> decide
  have reduced : 4*1=(q 5+r)%10+(4+9*r+z)%10 := by
    rw [shifted] at emitted
    omega
  have reverse : z=(q 5+n)/10 := by
    have physical := (folded_carry_transition q K 5 (by omega) ad.2.2.2.1).2
    simpa only [show K-1-5=K-6 by omega] using physical
  obtain ⟨_one,value,zr,zn,next⟩ :=
    sixteenCell[growing_five_nine_last] (q 5) r z n 1
      (ad.2.2.1 5 (by omega)) (by omega) (by omega) (by omega)
      (by decide) reduced reverse
  have nextLow : DecimalDigits.carry q 6=z := by
    change (q 5+DecimalDigits.carry q 5)/10=z
    rw [low]
    exact next
  exact ⟨z,n,zbit,nbit,value,nextLow,rfl,rfl,zr,zn⟩

def GrowingEightBoundaryHistory (t W : Nat) (d : Nat → Nat) : Prop :=
  GrowingFifthHistory t W d ∧
  ∃ g K h N a b c r z n,
    PreviousColumnRow t W d g K 1 ∧
    PreviousColumnRow (t-1) K g h N 0 ∧
    a≤1 ∧ b≤1 ∧ c≤1 ∧ r≤1 ∧ z≤1 ∧ n≤1 ∧
    (b=0 → a=0 ∧ c=0) ∧ a=0 ∧
    wordPrefix (columnSum g K) 5=[11,8+9*a,9+9*b,2+9*c,8+9*r] ∧
    wordPrefix (DecimalDigits.carry (columnSum g K)) 6=[0,1,a,b,c,r] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 5=[1,a,b,c,r] ∧
    OverflowTail [10,17,11,10] (segment (columnSum g K) 1 4) 11 1 1 ∧
    K+1=W ∧ 5≤K ∧
    wordPrefix (columnSum g K) 6=[11,8,9+9*b,2+9*c,8+9*r,9*z] ∧
    wordPrefix (DecimalDigits.carry (columnSum g K)) 7=[0,1,0,b,c,r,z] ∧
    wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 7=[1,0,b,c,r,z,n] ∧
    z≤r ∧ z≤n ∧ 6≤K

theorem refine_supplied_growing_eight_boundary
    (t W : Nat) (d : Nat → Nat) (room : 6≤W)
    (word : wordPrefix (columnSum d W) 6=[2,10,17,11,10,8])
    (history : GrowingFifthHistory t W d) :
    GrowingEightBoundaryHistory t W d := by
  have retained := history
  obtain ⟨g,K,h,N,a,b,c,r,oldG,oldH,abit,bbit,cbit,rbit,coupled,aZero,
    source,lower,upper,tail,oneMore,oldRoom⟩ := history
  have wide := sixteenPrior[two_ten_room_seven] W 8 d room word
  let q := columnSum g K
  have ad : Admissible K q := canonical_admissible _ _ _ oldG.1
  have q4 : q 4=8+9*r :=
    congrArg (fun xs : List Nat => xs.getD 4 0) source
  have low5 : DecimalDigits.carry q 5=r :=
    congrArg (fun xs : List Nat => xs.getD 5 0) lower
  have sixth : nextColumns q K 5=8 :=
    (oldG.2.2.1 5 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 5 0) word)
  obtain ⟨z,n,zbit,nbit,value,nextLow,nextHigh,farHigh,zr,zn⟩ :=
    growing_eight_boundary_ports q K r ad (by omega) rbit oldG.2.2.2
      q4 low5 sixth
  have source6 : wordPrefix (columnSum g K) 6=
      [11,8,9+9*b,2+9*c,8+9*r,9*z] := by
    change wordPrefix q 5 ++ [q 5]=[11,8,9+9*b,2+9*c,8+9*r,9*z]
    rw [source,value,aZero] <;> rfl
  have lower7 : wordPrefix (DecimalDigits.carry (columnSum g K)) 7=
      [0,1,0,b,c,r,z] := by
    change wordPrefix (DecimalDigits.carry q) 6 ++ [DecimalDigits.carry q 6]=
      [0,1,0,b,c,r,z]
    rw [lower,nextLow,aZero] <;> rfl
  have upper7 : wordPrefix (fun i => DecimalDigits.carry (columnSum g K) (K-i)) 7=
      [1,0,b,c,r,z,n] := by
    change (wordPrefix (fun i => DecimalDigits.carry q (K-i)) 5 ++
      [DecimalDigits.carry q (K-5)]) ++ [DecimalDigits.carry q (K-6)]=
      [1,0,b,c,r,z,n]
    rw [upper,nextHigh,farHigh,aZero] <;> rfl
  exact ⟨retained,g,K,h,N,a,b,c,r,z,n,oldG,oldH,abit,bbit,cbit,rbit,
    zbit,nbit,coupled,aZero,source,lower,upper,tail,oneMore,oldRoom,
    source6,lower7,upper7,zr,zn,by omega⟩

def SameNongrowingSixteenHistory
    (t W : Nat) (d e f : Nat → Nat) : Prop :=
  PreviousColumnRow t W d e W 0 ∧
  PreviousColumnRow (t-1) W e f W 0 ∧
  wordPrefix (columnSum e W) 5=[5,1,16,4,1] ∧
  wordPrefix (columnSum f W) 5=[2,10,17,11,10] ∧
  GrowingFifthHistory (t-2) W f ∧
  wordPrefix (columnSum e W) 6=[5,1,16,4,1,18] ∧
  wordPrefix (columnSum f W) 6=[2,10,17,11,10,8] ∧
  DecimalDigits.carry (columnSum e W) 5=0 ∧
  DecimalDigits.carry (columnSum e W) (W-5)=1 ∧
  DecimalDigits.carry (columnSum e W) 6=1 ∧
  DecimalDigits.carry (columnSum e W) (W-6)=0 ∧
  DecimalDigits.carry (columnSum f W) 5=1 ∧
  DecimalDigits.carry (columnSum f W) (W-5)=0 ∧
  DecimalDigits.carry (columnSum f W) 6=0 ∧
  DecimalDigits.carry (columnSum f W) (W-6)=1 ∧
  GrowingEightBoundaryHistory (t-2) W f

theorem refine_same_actual_nongrowing_sixteen_source
    (t W K : Nat) (d e : Nat → Nat) (room : 6≤W)
    (word : wordPrefix (columnSum d W) 6=[10,3,12,9,3,16])
    (canE : Canonical (orbit 196 (t-1)) e K)
    (widthE : nextWidth (columnSum e K) K=W)
    (columnsE : ∀ i, i<W →
      nextColumns (columnSum e K) K i=columnSum d W i)
    (modeE : DecimalDigits.carry (columnSum e K) K=0) :
    K=W ∧ ∃ f, SameNongrowingSixteenHistory t W d e f := by
  have short := congrArg (fun xs : List Nat => xs.take 5) word
  change wordPrefix (columnSum d W) 5=[10,3,12,9,3] at short
  obtain ⟨same,sourceE,f,canF,widthF,columnsF,modeF,sourceF⟩ :=
    refine_same_actual_nongrowing_source
      t W K d e room short canE widthE columnsE modeE
  subst K
  let qE := columnSum e W
  let qF := columnSum f W
  have adE : Admissible W qE := canonical_admissible _ _ _ canE
  have adF : Admissible W qF := canonical_admissible _ _ _ canF
  have oldE : PreviousColumnRow t W d e W 0 :=
    ⟨canE,widthE,columnsE,modeE⟩
  have oldF : PreviousColumnRow (t-1) W e f W 0 := by
    refine ⟨?_,widthF,columnsF,modeF⟩
    simpa only [Nat.sub_sub] using canF
  have fifthE : nextColumns qE W 4=3 :=
    (columnsE 4 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 4 0) word)
  have fifthF : nextColumns qF W 4=1 :=
    (columnsF 4 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 4 0) sourceE)
  obtain ⟨lowE,highE⟩ :=
    sixteenPrior[first_fifth_ports] qE W adE (by omega) modeE sourceE fifthE
  obtain ⟨lowF,highF⟩ :=
    sixteenPrior[second_fifth_ports] qF W adF (by omega) modeF sourceF fifthF
  have sixthE : nextColumns qE W 5=16 :=
    (columnsE 5 (by omega)).trans
      (congrArg (fun xs : List Nat => xs.getD 5 0) word)
  have cellE := sixteenCell[ng_cell] qE W 5 0 1 16
    adE (by omega) modeE lowE highE sixthE
  have inverseE : qE 5=18 ∧ DecimalDigits.carry qE (W-6)=0 ∧
      DecimalDigits.carry qE 6=1 :=
    sixteenCell[ng_old_inverse] _ _ _ _ _ _ cellE
      (by decide) (by decide) (by decide) (by decide)
  have sixthF : nextColumns qF W 5=18 :=
    (columnsF 5 (by omega)).trans inverseE.1
  have cellF := sixteenCell[ng_cell] qF W 5 1 0 18
    adF (by omega) modeF lowF highF sixthF
  obtain ⟨fEight,nextF,farF⟩ :=
    one_zero_eighteen_from_original (qF 5) (DecimalDigits.carry qF 6)
      (DecimalDigits.carry qF (W-6)) cellF
  have fullE : wordPrefix (columnSum e W) 6=[5,1,16,4,1,18] := by
    change wordPrefix qE 5 ++ [qE 5]=[5,1,16,4,1,18]
    rw [sourceE,inverseE.1] <;> rfl
  have fullF : wordPrefix (columnSum f W) 6=[2,10,17,11,10,8] := by
    change wordPrefix qF 5 ++ [qF 5]=[2,10,17,11,10,8]
    rw [sourceF,fEight] <;> rfl
  have growingF := actual_two_ten_seventeen_eleven_ten_history
    (t-2) W f (by omega) canF sourceF
  have boundaryF := refine_supplied_growing_eight_boundary
    (t-2) W f room fullF growingF
  exact ⟨rfl,f,oldE,oldF,sourceE,sourceF,growingF,fullE,fullF,
    lowE,highE,inverseE.2.2,inverseE.2.1,
    lowF,highF,nextF,farF,boundaryF⟩

#print axioms refine_supplied_growing_eight_boundary
#print axioms refine_same_actual_nongrowing_sixteen_source
end P196.Actual196NongrowthAdjacency.TenThreeTwelveNineSixteenNongrowingHistory
