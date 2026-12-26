import P196.Actual196AZeroTagTwoFourteenInterface

/-!
A concrete surviving twenty-column carry path for the second B gap4
nongrowing [1,5,8] case with older growing [10,4,4]. This certifies a
limitation of the unrestricted binary-column extension test. It is not
an actual196 orbit, a complete decimal word, or a palindrome witness.
The twenty transitions are selected from saved two-model records.
Independent review and strict compilation pending.
-/
namespace Actual196BSecondNongrowingColumnWitness
open Actual196AZeroTagTwoFourteenClock
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def specs : List Spec := [⟨1,[10,4,4]⟩,⟨0,[1,5,8]⟩,⟨0,[2,10,16]⟩,⟨0,[5,1,14]⟩,⟨1,[10,3,9]⟩,⟨0,[1,4,12]⟩,⟨0,[2,9,5]⟩,⟨0,[4,18,10]⟩,⟨1,[9,17,1]⟩,⟨1,[10,7,9]⟩,⟨0,[1,8,17]⟩,⟨0,[2,17,14]⟩,⟨0,[5,15,9]⟩]

def frame0 : List Cell := [⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩]
def frame1 : List Cell := [⟨4,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨7,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,1⟩]
def frame2 : List Cell := [⟨4,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame3 : List Cell := [⟨3,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame4 : List Cell := [⟨2,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨6,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame5 : List Cell := [⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame6 : List Cell := [⟨2,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨11,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩]
def frame7 : List Cell := [⟨9,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨16,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩]
def frame8 : List Cell := [⟨4,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨10,1,1⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩]
def frame9 : List Cell := [⟨7,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨17,1,1⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame10 : List Cell := [⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,1,1⟩,⟨4,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨15,1,1⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame11 : List Cell := [⟨16,1,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame12 : List Cell := [⟨18,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨15,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame13 : List Cell := [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨16,1,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨3,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame14 : List Cell := [⟨5,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨5,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame15 : List Cell := [⟨1,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame16 : List Cell := [⟨6,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩,⟨10,1,1⟩,⟨4,0,0⟩,⟨0,1,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame17 : List Cell := [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩,⟨12,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨8,0,0⟩,⟨9,0,1⟩,⟨0,1,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame18 : List Cell := [⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨9,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩,⟨6,0,0⟩,⟨14,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame19 : List Cell := [⟨11,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨12,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨12,1,1⟩,⟨9,1,0⟩,⟨0,0,1⟩,⟨0,1,0⟩,⟨0,1,1⟩]
def frame20 : List Cell := [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨3,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩]

theorem step1 :
    (11,frame1) ∈ follow specs frame0 1 4 := by
  decide +kernel

theorem step2 :
    (0,frame2) ∈ follow specs frame1 2 4 := by
  decide +kernel

theorem step3 :
    (0,frame3) ∈ follow specs frame2 3 3 := by
  decide +kernel

theorem step4 :
    (0,frame4) ∈ follow specs frame3 4 2 := by
  decide +kernel

theorem step5 :
    (0,frame5) ∈ follow specs frame4 5 6 := by
  decide +kernel

theorem step6 :
    (11,frame6) ∈ follow specs frame5 6 2 := by
  decide +kernel

theorem step7 :
    (11,frame7) ∈ follow specs frame6 7 9 := by
  decide +kernel

theorem step8 :
    (11,frame8) ∈ follow specs frame7 8 4 := by
  decide +kernel

theorem step9 :
    (11,frame9) ∈ follow specs frame8 9 7 := by
  decide +kernel

theorem step10 :
    (0,frame10) ∈ follow specs frame9 10 9 := by
  decide +kernel

theorem step11 :
    (0,frame11) ∈ follow specs frame10 11 16 := by
  decide +kernel

theorem step12 :
    (0,frame12) ∈ follow specs frame11 12 18 := by
  decide +kernel

theorem step13 :
    (0,frame13) ∈ follow specs frame12 13 9 := by
  decide +kernel

theorem step14 :
    (0,frame14) ∈ follow specs frame13 14 5 := by
  decide +kernel

theorem step15 :
    (0,frame15) ∈ follow specs frame14 15 1 := by
  decide +kernel

theorem step16 :
    (0,frame16) ∈ follow specs frame15 16 6 := by
  decide +kernel

theorem step17 :
    (0,frame17) ∈ follow specs frame16 17 0 := by
  decide +kernel

theorem step18 :
    (0,frame18) ∈ follow specs frame17 18 2 := by
  decide +kernel

theorem step19 :
    (0,frame19) ∈ follow specs frame18 19 11 := by
  decide +kernel

theorem step20 :
    (11,frame20) ∈ follow specs frame19 20 9 := by
  decide +kernel

/-- All twenty local transitions coexist with the same linked carry frames. -/
theorem twenty_columns_survive :
    Next specs 1 11 frame0 frame1 ∧
    Next specs 2 0 frame1 frame2 ∧
    Next specs 3 0 frame2 frame3 ∧
    Next specs 4 0 frame3 frame4 ∧
    Next specs 5 0 frame4 frame5 ∧
    Next specs 6 11 frame5 frame6 ∧
    Next specs 7 11 frame6 frame7 ∧
    Next specs 8 11 frame7 frame8 ∧
    Next specs 9 11 frame8 frame9 ∧
    Next specs 10 0 frame9 frame10 ∧
    Next specs 11 0 frame10 frame11 ∧
    Next specs 12 0 frame11 frame12 ∧
    Next specs 13 0 frame12 frame13 ∧
    Next specs 14 0 frame13 frame14 ∧
    Next specs 15 0 frame14 frame15 ∧
    Next specs 16 0 frame15 frame16 ∧
    Next specs 17 0 frame16 frame17 ∧
    Next specs 18 0 frame17 frame18 ∧
    Next specs 19 0 frame18 frame19 ∧
    Next specs 20 11 frame19 frame20 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact ⟨⟨4,by decide⟩,step1⟩
  · exact ⟨⟨4,by decide⟩,step2⟩
  · exact ⟨⟨3,by decide⟩,step3⟩
  · exact ⟨⟨2,by decide⟩,step4⟩
  · exact ⟨⟨6,by decide⟩,step5⟩
  · exact ⟨⟨2,by decide⟩,step6⟩
  · exact ⟨⟨9,by decide⟩,step7⟩
  · exact ⟨⟨4,by decide⟩,step8⟩
  · exact ⟨⟨7,by decide⟩,step9⟩
  · exact ⟨⟨9,by decide⟩,step10⟩
  · exact ⟨⟨16,by decide⟩,step11⟩
  · exact ⟨⟨18,by decide⟩,step12⟩
  · exact ⟨⟨9,by decide⟩,step13⟩
  · exact ⟨⟨5,by decide⟩,step14⟩
  · exact ⟨⟨1,by decide⟩,step15⟩
  · exact ⟨⟨6,by decide⟩,step16⟩
  · exact ⟨⟨0,by decide⟩,step17⟩
  · exact ⟨⟨2,by decide⟩,step18⟩
  · exact ⟨⟨11,by decide⟩,step19⟩
  · exact ⟨⟨9,by decide⟩,step20⟩

#print axioms twenty_columns_survive
end Actual196BSecondNongrowingColumnWitness
