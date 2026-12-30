import P196.W20ScalarT240.Terminal73TwelveFourthPortsAlgebra

namespace W20ScalarT240.Terminal73TwelveNextPorts
open Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

theorem row74_nine :
    Terminal73TwelveFourthPorts.row74 ⟨9,by decide⟩ ⟨0,by decide⟩=[4,6,5,9] := by
  decide +kernel

theorem row74_four :
    Terminal73TwelveFourthPorts.row74 ⟨4,by decide⟩ ⟨0,by decide⟩=[4,6,5,8] := by
  decide +kernel

theorem nine_low_impossible (x p q a b c : Nat)
    (source : (x+a)/10=0) (middle : (p+b)/10=0) (target : (q+c)/10=0)
    (image74 : p=((step 73 [11,12,12,9,x] a).take 5).getD 4 0)
    (image75 : q=((step 74 [4,6,5,9,p] b).take 5).getD 4 0) : False := by
  change p=(x+1)%10+(x+a)%10 at image74
  change q=p%10+(9+(p+b)/10)%10 at image75
  rw [middle] at image75
  change q=p%10+9 at image75
  have smallX : x+a<10 := by omega
  have smallP : p<10 := by omega
  rw [Nat.mod_eq_of_lt smallX] at image74
  rw [Nat.mod_eq_of_lt smallP] at image75
  have positive : 1≤p := by
    by_cases last : x=9
    · subst x
      omega
    · have smallLow : x+1<10 := by omega
      rw [Nat.mod_eq_of_lt smallLow] at image74
      omega
  omega

theorem four_low_fifth_zero (x p q a b c : Nat)
    (source : (x+a)/10=0) (middle : (p+b)/10=0) (target : (q+c)/10=0)
    (image74 : p=((step 73 [11,12,12,4,x] a).take 5).getD 4 0)
    (image75 : q=((step 74 [4,6,5,8,p] b).take 5).getD 4 0) : x=0 := by
  change p=x%10+(x+a)%10 at image74
  change q=p%10+(8+(p+b)/10)%10 at image75
  rw [middle] at image75
  change q=p%10+8 at image75
  have smallX : x<10 := by omega
  have smallXA : x+a<10 := by omega
  have smallP : p<10 := by omega
  rw [Nat.mod_eq_of_lt smallX,Nat.mod_eq_of_lt smallXA] at image74
  rw [Nat.mod_eq_of_lt smallP] at image75
  omega

#print axioms row74_nine
#print axioms row74_four
#print axioms nine_low_impossible
#print axioms four_low_fifth_zero
end W20ScalarT240.Terminal73TwelveNextPorts
