import P196.PeriodicCapReturn.LeftFiveCheck

namespace PeriodicCapReturn.LeftFiveCheck
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem b0 : block 0 18 0=true := by decide +kernel
private theorem b1 : block 0 18 1=true := by decide +kernel
private theorem b2 : block 0 18 2=true := by decide +kernel
private theorem b3 : block 0 18 3=true := by decide +kernel
private theorem b4 : block 0 18 4=true := by decide +kernel
private theorem b5 : block 0 18 5=true := by decide +kernel
private theorem b6 : block 0 18 6=true := by decide +kernel
private theorem b7 : block 0 18 7=true := by decide +kernel
private theorem b8 : block 0 18 8=true := by decide +kernel
private theorem b9 : block 0 18 9=true := by decide +kernel
private theorem b10 : block 0 18 10=true := by decide +kernel
private theorem b11 : block 0 18 11=true := by decide +kernel
private theorem b12 : block 0 18 12=true := by decide +kernel
private theorem b13 : block 0 18 13=true := by decide +kernel
private theorem b14 : block 0 18 14=true := by decide +kernel
private theorem b15 : block 0 18 15=true := by decide +kernel
private theorem b16 : block 0 18 16=true := by decide +kernel
private theorem b17 : block 0 18 17=true := by decide +kernel
private theorem b18 : block 0 18 18=true := by decide +kernel

theorem checked_s0_h18 : certificate 0 18=true := by
  have hr : List.range 19=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18] := rfl
  simp only [certificate,hr,List.all_cons,List.all_nil,
    b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14,b15,b16,b17,b18,Bool.and_self]

#print axioms checked_s0_h18
end PeriodicCapReturn.LeftFiveCheck
