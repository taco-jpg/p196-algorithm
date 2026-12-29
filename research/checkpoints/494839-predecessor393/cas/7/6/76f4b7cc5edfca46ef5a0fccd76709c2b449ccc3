import P196.W20ScalarT240.Terminal56SixSixteenTwelveHigh61Algebra

namespace W20ScalarT240.Terminal56SixSixteenTwelveSevenClosed
open Terminal56SixSixteenTwelveHigh61 Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem seven_range : ∀ a b c d e f : Fin 2,
    ((row57 7 a b).getD 5 0+c.val)/10+
      ((row59 7 a b c d).getD 5 0+e.val)/10=1 →
    (row61 7 a b c d e f).getD 4 0∈[8,9,10,12,13] := by
  decide +kernel

theorem three_zero_same57 : ∀ b : Fin 2,
    row57 3 0 b=row57 7 1 b := by
  decide +kernel

theorem three_zero_range (b c d e f : Fin 2)
    (sum : ((row57 3 0 b).getD 5 0+c.val)/10+
      ((row59 3 0 b c d).getD 5 0+e.val)/10=1) :
    (row61 3 0 b c d e f).getD 4 0∈[8,9,10,12,13] := by
  have same57 := three_zero_same57 b
  have same58 : row58 3 0 b c=row58 7 1 b c :=
    congrArg (fun q => (step 57 q c.val).take 6) same57
  have same59 : row59 3 0 b c d=row59 7 1 b c d :=
    congrArg (fun q => (step 58 q d.val).take 6) same58
  have same60 : row60 3 0 b c d e=row60 7 1 b c d e :=
    congrArg (fun q => (step 59 q e.val).take 6) same59
  have same61 : row61 3 0 b c d e f=row61 7 1 b c d e f :=
    congrArg (fun q => (step 60 q f.val).take 5) same60
  have sumSeven : ((row57 7 1 b).getD 5 0+c.val)/10+
      ((row59 7 1 b c d).getD 5 0+e.val)/10=1 := by
    simpa only [same57,same59] using sum
  rw [same61]
  exact seven_range 1 b c d e f sumSeven

theorem three_one_row57 : ∀ b : Fin 2,
    row57 3 1 b=[8,9,7,8,10,10] := by
  decide +kernel

theorem eight_zero_row57 : ∀ b : Fin 2,
    row57 8 0 b=[8,9,7,8,10,10] := by
  decide +kernel

#print axioms seven_range
#print axioms three_zero_same57
#print axioms three_zero_range
#print axioms three_one_row57
#print axioms eight_zero_row57
end W20ScalarT240.Terminal56SixSixteenTwelveSevenClosed
