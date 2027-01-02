import P196.Foundations.LychrelDigitSums

/-! Literal finite FGGFF inner-insertion examples and the conditional
two-insertion obstruction. The complete finite carry-graph gate is
checked separately; this file does not claim a general physical adapter
or an all-time Lychrel witness. -/
namespace Fusion196.FGGFFInnerInsertion
open Lychrel196
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def raw (n L : Nat) : List Nat :=
  (List.range (L/2)).map (fun i => (n/10^i)%10+(n/10^(L-1-i))%10)
def trueWidth (n L : Nat) : Prop := 10^(L-1)≤n ∧ n<10^L
def gate (v d : Nat) : Prop :=
  (v=3 ∧ (d=2 ∨ d=6)) ∨ (v=9 ∧ (d=6 ∨ d=10))

theorem no_two_gates (v d e : Nat) (h : gate v d) (h' : gate d e) : False := by
  unfold gate at h h'
  omega

theorem literal_2 :
    raw 4780040090970983990 19=[4,16,17,3,8,13,0,7,18] ∧
    raw 289114703909406421882 21=[4,16,17,2,3,8,13,0,7,18] ∧
    (2*(4780040090970983990/10^9%10)=0) ∧
    (2*(289114703909406421882/10^10%10)=0) ∧
    trueWidth 4780040090970983990 19 ∧
    trueWidth 5773930881871384864 19 ∧
    trueWidth 10458762663751778639 20 ∧
    trueWidth 104146478400378564040 21 ∧
    trueWidth 144612351405253205441 21 ∧
    trueWidth 289114703909406421882 21 ∧
    step 4780040090970983990=5773930881871384864 ∧
    step 5773930881871384864=10458762663751778639 ∧
    step 10458762663751778639=104146478400378564040 ∧
    step 104146478400378564040=144612351405253205441 ∧
    step 144612351405253205441=289114703909406421882 ∧
    ¬Palindrome 4780040090970983990 ∧
    ¬Palindrome 5773930881871384864 ∧
    ¬Palindrome 10458762663751778639 ∧
    ¬Palindrome 104146478400378564040 ∧
    ¬Palindrome 144612351405253205441 ∧
    ¬Palindrome 289114703909406421882 := by
  unfold raw trueWidth Lychrel196.Palindrome
  decide

#print axioms literal_2

theorem literal_6 :
    raw 47804009097093990 17=[4,16,17,3,13,0,7,18] ∧
    raw 2893170390940623882 19=[4,16,17,6,3,13,0,7,18] ∧
    (2*(47804009097093990/10^8%10)=0) ∧
    (2*(2893170390940623882/10^9%10)=0) ∧
    trueWidth 47804009097093990 17 ∧
    trueWidth 57743088187134864 17 ∧
    trueWidth 104586266375169639 18 ∧
    trueWidth 1041547840037855040 19 ∧
    trueWidth 1447135140525306441 19 ∧
    trueWidth 2893170390940623882 19 ∧
    step 47804009097093990=57743088187134864 ∧
    step 57743088187134864=104586266375169639 ∧
    step 104586266375169639=1041547840037855040 ∧
    step 1041547840037855040=1447135140525306441 ∧
    step 1447135140525306441=2893170390940623882 ∧
    ¬Palindrome 47804009097093990 ∧
    ¬Palindrome 57743088187134864 ∧
    ¬Palindrome 104586266375169639 ∧
    ¬Palindrome 1041547840037855040 ∧
    ¬Palindrome 1447135140525306441 ∧
    ¬Palindrome 2893170390940623882 := by
  unfold raw trueWidth Lychrel196.Palindrome
  decide

#print axioms literal_6

theorem literal_10 :
    raw 478000917011999689990 21=[4,16,17,9,8,6,18,10,16,1] ∧
    raw 28959439581108593405882 23=[4,16,17,10,9,8,6,18,10,16,1] ∧
    (2*(478000917011999689990/10^10%10)=2) ∧
    (2*(28959439581108593405882/10^11%10)=2) ∧
    trueWidth 478000917011999689990 21 ∧
    trueWidth 577987916122718690864 21 ∧
    trueWidth 1046084733344338480639 22 ∧
    trueWidth 10406933067777713287040 23 ∧
    trueWidth 14485164845553747247441 23 ∧
    trueWidth 28959439581108593405882 23 ∧
    step 478000917011999689990=577987916122718690864 ∧
    step 577987916122718690864=1046084733344338480639 ∧
    step 1046084733344338480639=10406933067777713287040 ∧
    step 10406933067777713287040=14485164845553747247441 ∧
    step 14485164845553747247441=28959439581108593405882 ∧
    ¬Palindrome 478000917011999689990 ∧
    ¬Palindrome 577987916122718690864 ∧
    ¬Palindrome 1046084733344338480639 ∧
    ¬Palindrome 10406933067777713287040 ∧
    ¬Palindrome 14485164845553747247441 ∧
    ¬Palindrome 28959439581108593405882 := by
  unfold raw trueWidth Lychrel196.Palindrome
  decide

#print axioms literal_10
#print axioms no_two_gates
end Fusion196.FGGFFInnerInsertion
