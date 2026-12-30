import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Algebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveFourClosed
open Terminal56SixSixteenTwelveHigh61 Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem four_port : ∀ a b c d e f : Fin 2,
    ((row57 4 a b).getD 5 0+c.val)/10+
      ((row59 4 a b c d).getD 5 0+e.val)/10=1 →
    (((row57 4 a b).getD 5 0+c.val)/10=0 ∨
      ((row60 4 a b c d e).getD 5 0+f.val)/10=0) →
    row61 4 a b c d e f=[7,6,8,16,18] := by
  decide +kernel

theorem eight_one_same57 : ∀ b : Fin 2, row57 8 1 b=row57 4 0 b := by
  decide +kernel

theorem eight_one_port (b c d e f : Fin 2)
    (sum : ((row57 8 1 b).getD 5 0+c.val)/10+
      ((row59 8 1 b c d).getD 5 0+e.val)/10=1)
    (corner : ((row57 8 1 b).getD 5 0+c.val)/10=0 ∨
      ((row60 8 1 b c d e).getD 5 0+f.val)/10=0) :
    row61 8 1 b c d e f=[7,6,8,16,18] := by
  have same57 := eight_one_same57 b
  have same58 : row58 8 1 b c=row58 4 0 b c :=
    congrArg (fun q => (step 57 q c.val).take 6) same57
  have same59 : row59 8 1 b c d=row59 4 0 b c d :=
    congrArg (fun q => (step 58 q d.val).take 6) same58
  have same60 : row60 8 1 b c d e=row60 4 0 b c d e :=
    congrArg (fun q => (step 59 q e.val).take 6) same59
  have same61 : row61 8 1 b c d e f=row61 4 0 b c d e f :=
    congrArg (fun q => (step 60 q f.val).take 5) same60
  have sumFour : ((row57 4 0 b).getD 5 0+c.val)/10+
      ((row59 4 0 b c d).getD 5 0+e.val)/10=1 := by
    simpa only [same57,same59] using sum
  have cornerFour : ((row57 4 0 b).getD 5 0+c.val)/10=0 ∨
      ((row60 4 0 b c d e).getD 5 0+f.val)/10=0 := by
    simpa only [same57,same60] using corner
  exact same61.trans (four_port 0 b c d e f sumFour cornerFour)

#print axioms four_port
#print axioms eight_one_same57
#print axioms eight_one_port
end W20ScalarT240.Terminal56SixSixteenTwelveFourClosed
