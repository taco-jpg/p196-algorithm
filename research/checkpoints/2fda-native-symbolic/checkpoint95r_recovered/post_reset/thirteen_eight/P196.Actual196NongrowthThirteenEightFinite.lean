import P196.Actual196AZeroTagTwoFourteenInterface

/-!
Recovery version of the lost ThirteenEight finite obstruction.
The original computed-only source had blob78b34aa53bfeade2cda61013d7260e1e7e5c20a8.
This replacement preserves its twelve physical rows and three inspected columns,
with frontier sizes2,2,21,0. It is not assigned the lost source identity.
The bounded certificate adapter reuses Certificate and certificate_mem.
Defining interface APIs are rebound to the accepted source; strict compilation,
replay, and dependency verification remain pending.
-/
namespace Actual196NongrowthThirteenEightFinite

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

private def SmallCertificate (rs : List Spec) (i : Nat)
    (s : List Cell) (next : List (List Cell)) : Prop :=
  ∀ wanted : Fin 10, Certificate rs i wanted.val s next

local instance smallCertificateDecidable (rs : List Spec) (i : Nat)
    (s : List Cell) (next : List (List Cell)) :
    Decidable (SmallCertificate rs i s next) := by
  unfold SmallCertificate
  infer_instance

attribute [local irreducible] SmallCertificate

private theorem small_certificate_mem (rs : List Spec) (i wanted : Nat)
    (s t : List Cell) (next : List (List Cell))
    (hc : SmallCertificate rs i s next) (hw : wanted≤9)
    (hn : Next rs i wanted s t) : t∈next := by
  unfold SmallCertificate at hc
  have hbounded : Certificate rs i wanted s next := hc ⟨wanted,by omega⟩
  exact certificate_mem rs i wanted s t next hbounded hn

def spec : List Spec := [⟨1,[12,13,9]⟩,⟨0,[3,7,3]⟩,⟨0,[6,14]⟩,⟨1,[13,8]⟩,⟨0,[4,12]⟩,⟨0,[9,5]⟩,⟨1,[18,10]⟩,⟨1,[9,10]⟩,⟨1,[10,0]⟩,⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[4]⟩]

def initial0 : List Cell := [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩]

def initial1 : List Cell := [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]

def initials : List (List Cell) := [initial0,initial1]

private def level0 : List (List Cell) := initials

private def level1 : List (List Cell) := [[⟨13,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩],[⟨13,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]

private def level2 : List (List Cell) := [[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,1⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩],[⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,1⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩],[⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩]]

private def level3 : List (List Cell) := []

private theorem row1_0 :
    SmallCertificate spec 1 [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] level1 := by
  decide +kernel

private theorem row1_1 :
    SmallCertificate spec 1 [⟨12,1,1⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨13,1,1⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨9,0,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] level1 := by
  decide +kernel

private theorem step1 (s : List Cell) (hs : s∈level0) :
    SmallCertificate spec 1 s level1 := by
  simp only [level0,initials,initial0,initial1,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact row1_0
  · exact row1_1

private theorem row2_0 :
    SmallCertificate spec 2 [⟨13,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] level2 := by
  decide +kernel

private theorem row2_1 :
    SmallCertificate spec 2 [⟨13,1,1⟩,⟨0,0,0⟩,⟨0,1,0⟩,⟨8,0,0⟩,⟨0,1,1⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] level2 := by
  decide +kernel

private theorem step2 (s : List Cell) (hs : s∈level1) :
    SmallCertificate spec 2 s level2 := by
  simp only [level1,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact row2_0
  · exact row2_1

private theorem row3_0 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,0⟩] level3 := by
  decide +kernel

private theorem row3_1 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,1,1⟩] level3 := by
  decide +kernel

private theorem row3_2 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,0⟩] level3 := by
  decide +kernel

private theorem row3_3 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,1,1⟩] level3 := by
  decide +kernel

private theorem row3_4 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩] level3 := by
  decide +kernel

private theorem row3_5 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨13,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨3,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] level3 := by
  decide +kernel

private theorem row3_6 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] level3 := by
  decide +kernel

private theorem row3_7 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] level3 := by
  decide +kernel

private theorem row3_8 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩] level3 := by
  decide +kernel

private theorem row3_9 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] level3 := by
  decide +kernel

private theorem row3_10 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,0⟩] level3 := by
  decide +kernel

private theorem row3_11 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,0,1⟩] level3 := by
  decide +kernel

private theorem row3_12 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,0⟩] level3 := by
  decide +kernel

private theorem row3_13 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩] level3 := by
  decide +kernel

private theorem row3_14 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,1⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] level3 := by
  decide +kernel

private theorem row3_15 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨14,1,1⟩,⟨0,1,1⟩,⟨0,0,1⟩,⟨17,1,1⟩,⟨9,1,1⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] level3 := by
  decide +kernel

private theorem row3_16 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩] level3 := by
  decide +kernel

private theorem row3_17 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,0⟩] level3 := by
  decide +kernel

private theorem row3_18 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨0,1,1⟩] level3 := by
  decide +kernel

private theorem row3_19 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,0⟩] level3 := by
  decide +kernel

private theorem row3_20 :
    SmallCertificate spec 3 [⟨9,1,0⟩,⟨0,0,1⟩,⟨0,0,0⟩,⟨15,1,1⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨18,1,1⟩,⟨10,1,1⟩,⟨2,0,0⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨0,1,1⟩] level3 := by
  decide +kernel

private theorem step3 (s : List Cell) (hs : s∈level2) :
    SmallCertificate spec 3 s level3 := by
  simp only [level2,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row3_0
  · exact row3_1
  · exact row3_2
  · exact row3_3
  · exact row3_4
  · exact row3_5
  · exact row3_6
  · exact row3_7
  · exact row3_8
  · exact row3_9
  · exact row3_10
  · exact row3_11
  · exact row3_12
  · exact row3_13
  · exact row3_14
  · exact row3_15
  · exact row3_16
  · exact row3_17
  · exact row3_18
  · exact row3_19
  · exact row3_20

/-- The complete same-cell twelve-row path cannot have three small output columns. -/
theorem three_small_columns_impossible (f : Nat → List Cell) (out : Nat → Nat)
    (h0 : f 1∈initials)
    (hnext : ∀ i, 1≤i → i≤3 → Next spec i (out i) (f i) (f (i+1)))
    (hsmall : ∀ i, 1≤i → i≤3 → out i≤9) : False := by
  have hm0 : f 1∈level0 := h0
  have hm1 := small_certificate_mem spec 1 (out 1) (f 1) (f 2) level1
    (step1 (f 1) hm0) (hsmall 1 (by decide) (by decide))
    (hnext 1 (by decide) (by decide))
  have hm2 := small_certificate_mem spec 2 (out 2) (f 2) (f 3) level2
    (step2 (f 2) hm1) (hsmall 2 (by decide) (by decide))
    (hnext 2 (by decide) (by decide))
  have hm3 := small_certificate_mem spec 3 (out 3) (f 3) (f 4) level3
    (step3 (f 3) hm2) (hsmall 3 (by decide) (by decide))
    (hnext 3 (by decide) (by decide))
  change f 4∈[] at hm3
  cases hm3

#print axioms three_small_columns_impossible

end Actual196NongrowthThirteenEightFinite
