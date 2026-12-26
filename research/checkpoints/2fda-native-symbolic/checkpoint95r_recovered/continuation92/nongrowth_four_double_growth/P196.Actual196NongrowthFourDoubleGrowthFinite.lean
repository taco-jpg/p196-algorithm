import P196.Actual196AZeroTagTwoFourteenInterface

/-!
A conditional five-row obstruction for a four-addition nongrowth window.
Both inspected output columns are bounded by nine. No other output
coefficient, centre condition, or orbit occurrence is assumed here.
The actual canonical transport is supplied by a separate consumer.
-/
namespace Actual196NongrowthFourDoubleGrowthFinite

open Actual196AZeroTagTwoFourteenClock

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def spec : List Spec :=
  [⟨0,[5,0,9]⟩,⟨1,[10,0]⟩,⟨0,[1]⟩,⟨0,[2]⟩,⟨0,[4]⟩]

def initial (b : Nat) : List Cell :=
  [⟨0,0,0⟩,⟨10,1,1⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,b⟩]

def starts : List (List Cell) := [initial 0,initial 1]

private def middle : List (List Cell) :=
  [[⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩],
   [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩]]

private def SmallCertificate (i : Nat) (s : List Cell)
    (next : List (List Cell)) : Prop :=
  ∀ a : Fin 19, ∀ z ∈ follow spec s i a.val,
    z.1 ≤ 9 → z.2 ∈ next

private theorem small_certificate_mem (i y : Nat)
    (s t : List Cell) (next : List (List Cell))
    (hc : SmallCertificate i s next) (hy : y ≤ 9)
    (hn : Next spec i y s t) : t ∈ next := by
  obtain ⟨a,ha⟩ := hn
  exact hc a (y,t) ha hy

private theorem first_zero : SmallCertificate 1 (initial 0) middle := by
  unfold SmallCertificate
  decide +kernel

private theorem first_one : SmallCertificate 1 (initial 1) middle := by
  unfold SmallCertificate
  decide +kernel

private theorem second_zero :
    SmallCertificate 2
      [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩] [] := by
  unfold SmallCertificate
  decide +kernel

private theorem second_one :
    SmallCertificate 2
      [⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,1⟩] [] := by
  unfold SmallCertificate
  decide +kernel

attribute [local irreducible] SmallCertificate

private theorem first (s : List Cell) (hs : s ∈ starts) :
    SmallCertificate 1 s middle := by
  simp only [starts,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact first_zero
  · exact first_one

private theorem second (s : List Cell) (hs : s ∈ middle) :
    SmallCertificate 2 s [] := by
  simp only [middle,List.mem_cons,List.mem_singleton] at hs
  rcases hs with rfl | rfl
  · exact second_zero
  · exact second_one

/-- This exact five-row profile cannot emit two consecutive small columns.
The bound is imposed only on the two actual outputs at positions one and two. -/
theorem no_two_small_columns (s1 s2 s3 : List Cell) (y1 y2 : Nat)
    (hinit : s1 ∈ starts) (hy1 : y1 ≤ 9) (hy2 : y2 ≤ 9)
    (h1 : Next spec 1 y1 s1 s2) (h2 : Next spec 2 y2 s2 s3) : False := by
  have hs2 := small_certificate_mem 1 y1 s1 s2 middle (first s1 hinit) hy1 h1
  have hbad := small_certificate_mem 2 y2 s2 s3 [] (second s2 hs2) hy2 h2
  exact List.not_mem_nil hbad

#print axioms no_two_small_columns

end Actual196NongrowthFourDoubleGrowthFinite
