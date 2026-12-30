import P196.W20ScalarT240.Terminal17SixteenSixthFutureAlgebra

namespace W20ScalarT240.Terminal17ElevenSixth
open ExceptionalPrefix Terminal76Boundary Terminal17HighSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

def elevenX (i : Fin 2) : Fin 19 := if i.val=0 then 10 else 15
def elevenA (i : Fin 2) : Fin 2 := if i.val=0 then 1 else 0

/-- Only the two new early choices and the actual phase18 suffix are checked.
The right side is a closed scalar representative, not another actual row. -/
theorem row19_coalesces : ∀ i b : Fin 2,
    row19 1 (elevenX i) (elevenA i) b=row19 4 0 1 0 := by
  decide +kernel

theorem row20_coalesces (i b c : Fin 2) :
    row20 1 (elevenX i) (elevenA i) b c=row20 4 0 1 0 c := by
  exact congrArg (fun q : List Nat => (step 19 q c.val).take 6)
    (row19_coalesces i b)

theorem row21_coalesces (i b c d : Fin 2) :
    row21 1 (elevenX i) (elevenA i) b c d=row21 4 0 1 0 c d := by
  exact congrArg (fun q : List Nat => (step 20 q d.val).take 5)
    (row20_coalesces i b c)

theorem row22_coalesces (i b c d e : Fin 2) :
    row22 1 (elevenX i) (elevenA i) b c d e=row22 4 0 1 0 c d e := by
  exact congrArg (fun q : List Nat => (step 21 q e.val).take 5)
    (row21_coalesces i b c d)

def Profile (i b c d e f : Fin 2) : Prop :=
  c.val=0 ∧ e.val=0 ∧ f.val=0 ∧
  row19 1 (elevenX i) (elevenA i) b=[6,7,14,11,7,6] ∧
  row20 1 (elevenX i) (elevenA i) b c=[12,15,9,3,15,12] ∧
  row21 1 (elevenX i) (elevenA i) b c d=[9,5,13,9,9] ∧
  row22 1 (elevenX i) (elevenA i) b c d e=[18,11,6,9,9]

theorem coalesced_profile (i b c d e f : Fin 2)
    (h21 : Terminal21ThirteenLowFourth.FourthCover
      ((row21 1 (elevenX i) (elevenA i) b c d).getD 3 0)
      (((row21 1 (elevenX i) (elevenA i) b c d).getD 4 0+e.val)/10))
    (h22 : ((row21 1 (elevenX i) (elevenA i) b c d).getD 3 0=4 ∨
      (row21 1 (elevenX i) (elevenA i) b c d).getD 3 0=9) →
      ((row22 1 (elevenX i) (elevenA i) b c d e).getD 4 0+f.val)/10=0) :
    Profile i b c d e f := by
  have r := Terminal17SixteenSixthFuture.certificate (0 : Fin 2) (0 : Fin 2) c d e f
    (by simpa only [row21_coalesces] using h21)
    (by simpa only [row21_coalesces,row22_coalesces] using h22)
  exact ⟨r.1,r.2.1,r.2.2.1,
    (row19_coalesces i b).trans r.2.2.2.1,
    (row20_coalesces i b c).trans r.2.2.2.2.1,
    (row21_coalesces i b c d).trans r.2.2.2.2.2.1,
    (row22_coalesces i b c d e).trans r.2.2.2.2.2.2⟩

theorem index_eleven : ∀ j : Fin 5, sourceFifth j=11 → j=1 := by
  decide +kernel

theorem cover_eleven_large (x a : Nat) (h : SixthCover 11 x a) (hx : 10≤x) :
    (x=10 ∧ a=1) ∨ (x=15 ∧ a=0) := by
  simp only [SixthCover,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

theorem cover_eleven_small_cut (x a : Nat) (h : SixthCover 11 x a) (hx : x≤9) :
    (x+a)/10=0 := by
  simp only [SixthCover,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  omega

#print axioms row19_coalesces
#print axioms coalesced_profile
#print axioms index_eleven
#print axioms cover_eleven_large
#print axioms cover_eleven_small_cut
end W20ScalarT240.Terminal17ElevenSixth
