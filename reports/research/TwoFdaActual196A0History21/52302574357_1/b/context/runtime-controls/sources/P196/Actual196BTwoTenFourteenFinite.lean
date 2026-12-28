import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Two conditional twelve-row obstructions in the retained nongrowing B history.
The oldest overflowing prefix is [11,8,6] or [11,8,15]. The next rows
start [2,10,14], [5,1,9], [10,3,9] and retain the complete B tail.
Only output column1=11 and zero columns2..4 are used; no return or centre
condition is assumed. All eight literal certificates preserve every
possible shared-cell successor. Actual canonical lifting is separate.
No compilation or performance claim is made.
-/
namespace Actual196BTwoTenFourteenFinite

open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

local instance certificateDecidable (rs : List Spec) (i wanted : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (Certificate rs i wanted s next) := by
  unfold Certificate
  infer_instance

attribute [local irreducible] Certificate

def specWith (c : Nat) : List Spec :=
  [⟨1,[11,8,c]⟩,⟨0,[2,10,14]⟩,⟨0,[5,1,9]⟩,⟨1,[10,3,9]⟩,
   ⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,
   ⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def initialFourteen : List Cell := [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]

private def sixLevel0 : List (List Cell) := [initialFourteen]

private def sixLevel1 : List (List Cell) := [[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def sixLevel2 : List (List Cell) := [[⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def sixLevel3 : List (List Cell) := []

private theorem sixRow1_0 :
    Certificate (specWith 6) 1 11
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] sixLevel1 := by
  decide +kernel

private theorem sixStep1 (s : List Cell)
    (hs : s∈sixLevel0) :
    Certificate (specWith 6) 1 11 s sixLevel1 := by
  change s∈[initialFourteen] at hs
  have he : s=initialFourteen := List.mem_singleton.mp hs
  subst s
  exact sixRow1_0

private theorem sixRow2_0 :
    Certificate (specWith 6) 2 0
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] sixLevel2 := by
  decide +kernel

private theorem sixStep2 (s : List Cell)
    (hs : s∈sixLevel1) :
    Certificate (specWith 6) 2 0 s sixLevel2 := by
  simp only [sixLevel1,List.mem_singleton] at hs
  subst s
  exact sixRow2_0

private theorem sixRow3_0 :
    Certificate (specWith 6) 3 0
      [⟨6,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] sixLevel3 := by
  decide +kernel

private theorem sixStep3 (s : List Cell)
    (hs : s∈sixLevel2) :
    Certificate (specWith 6) 3 0 s sixLevel3 := by
  simp only [sixLevel2,List.mem_singleton] at hs
  subst s
  exact sixRow3_0

theorem eleven_eight_six_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFourteen)
    (h1 : Next (specWith 6) 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤3 → Next (specWith 6) i 0 (f i) (f (i+1))) : False := by
  have hm0 : f 1∈sixLevel0 := by
    change f 1∈[initialFourteen]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (specWith 6) 1 11 (f 1) (f 2) sixLevel1
    (sixStep1 (f 1) hm0) h1
  have hm2 := certificate_mem (specWith 6) 2 0 (f 2) (f 3) sixLevel2
    (sixStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem (specWith 6) 3 0 (f 3) (f 4) sixLevel3
    (sixStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  change f 4∈[] at hm3
  cases hm3

private def fifteenLevel0 : List (List Cell) := [initialFourteen]

private def fifteenLevel1 : List (List Cell) := [[⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]]

private def fifteenLevel2 : List (List Cell) := [[⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]]

private def fifteenLevel3 : List (List Cell) := [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩]]

private def fifteenLevel4 : List (List Cell) := []

private theorem fifteenRow1_0 :
    Certificate (specWith 15) 1 11
      [⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] fifteenLevel1 := by
  decide +kernel

private theorem fifteenStep1 (s : List Cell)
    (hs : s∈fifteenLevel0) :
    Certificate (specWith 15) 1 11 s fifteenLevel1 := by
  change s∈[initialFourteen] at hs
  have he : s=initialFourteen := List.mem_singleton.mp hs
  subst s
  exact fifteenRow1_0

private theorem fifteenRow2_0 :
    Certificate (specWith 15) 2 0
      [⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩] fifteenLevel2 := by
  decide +kernel

private theorem fifteenStep2 (s : List Cell)
    (hs : s∈fifteenLevel1) :
    Certificate (specWith 15) 2 0 s fifteenLevel2 := by
  simp only [fifteenLevel1,List.mem_singleton] at hs
  subst s
  exact fifteenRow2_0

private theorem fifteenRow3_0 :
    Certificate (specWith 15) 3 0
      [⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fifteenLevel3 := by
  decide +kernel

private theorem fifteenStep3 (s : List Cell)
    (hs : s∈fifteenLevel2) :
    Certificate (specWith 15) 3 0 s fifteenLevel3 := by
  simp only [fifteenLevel2,List.mem_singleton] at hs
  subst s
  exact fifteenRow3_0

private theorem fifteenRow4_0 :
    Certificate (specWith 15) 4 0
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩] fifteenLevel4 := by
  decide +kernel

private theorem fifteenRow4_1 :
    Certificate (specWith 15) 4 0
      [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨2,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨9,0,1⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] fifteenLevel4 := by
  decide +kernel

private theorem fifteenStep4 (s : List Cell)
    (hs : s∈fifteenLevel3) :
    Certificate (specWith 15) 4 0 s fifteenLevel4 := by
  simp only [fifteenLevel3,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl
  · exact fifteenRow4_0
  · exact fifteenRow4_1

theorem eleven_eight_fifteen_impossible (f : Nat → List Cell)
    (h0 : f 1=initialFourteen)
    (h1 : Next (specWith 15) 1 11 (f 1) (f 2))
    (hz : ∀ i, 2≤i → i≤4 → Next (specWith 15) i 0 (f i) (f (i+1))) : False := by
  have hm0 : f 1∈fifteenLevel0 := by
    change f 1∈[initialFourteen]
    exact List.mem_singleton.mpr h0
  have hm1 := certificate_mem (specWith 15) 1 11 (f 1) (f 2) fifteenLevel1
    (fifteenStep1 (f 1) hm0) h1
  have hm2 := certificate_mem (specWith 15) 2 0 (f 2) (f 3) fifteenLevel2
    (fifteenStep2 (f 2) hm1) (hz 2 (by decide) (by decide))
  have hm3 := certificate_mem (specWith 15) 3 0 (f 3) (f 4) fifteenLevel3
    (fifteenStep3 (f 3) hm2) (hz 3 (by decide) (by decide))
  have hm4 := certificate_mem (specWith 15) 4 0 (f 4) (f 5) fifteenLevel4
    (fifteenStep4 (f 4) hm3) (hz 4 (by decide) (by decide))
  change f 5∈[] at hm4
  cases hm4

#print axioms eleven_eight_six_impossible
#print axioms eleven_eight_fifteen_impossible

end Actual196BTwoTenFourteenFinite
