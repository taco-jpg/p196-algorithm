import P196.W20ScalarT240.Terminal57FiveSeventeenSixthNineAlgebra
import P196.W20ScalarT240.Terminal57FiveHighMiddleAlgebra
import P196.W20ScalarT240.Terminal61EightFourthAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeen
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by
  omega

theorem fifth_seventeen_source (u b : Nat) (hb : b≤1)
    (range : u=9 ∨ (11≤u ∧ u≤18))
    (image : Terminal55SevenSixth.fifth57 7 u b=17) :
    u=9 ∧ b=1 := by
  rcases range with nine | large
  · refine ⟨nine,?_⟩
    rcases bit_cases b hb with zero | one
    · have impossible : (16:Nat)=17 := by
        simpa only [nine,zero,Terminal55SevenSixth.fifth57] using image
      exact False.elim ((by decide : ¬ ((16:Nat)=17)) impossible)
    · exact one
  · have quotient : (u+b)/10=1 := by omega
    have remainder : u%10=u-10 := by omega
    simp only [Terminal55SevenSixth.fifth57,quotient,remainder] at image
    omega

theorem high_cut_equal_one (s beta k gamma : Nat)
    (hs : s≤18) (hb : beta≤1) (hg : gamma≤1)
    (source : (s+beta)/10=1)
    (image : k=s%10)
    (target : (k+gamma)/10=1) :
    s=9 ∧ beta=1 ∧ gamma=1 := by
  by_cases small : s<10
  · have remainder : s%10=s := Nat.mod_eq_of_lt small
    rw [remainder] at image
    omega
  · have remainder : s%10=s-10 := by omega
    rw [remainder] at image
    omega

theorem row59_seventeen_zero (x : Fin 19) (a b : Fin 2)
    (hx : x.val=17) (ha : a.val=0) :
    Terminal57FiveHighFifth.row59 17 x a b=[15,16,11,8,12] := by
  have xx : x=⟨17,by decide⟩ := Fin.ext hx
  have aa : a=⟨0,by decide⟩ := Fin.ext ha
  subst x
  subst a
  have literal : ∀ b : Fin 2,
      Terminal57FiveHighFifth.row59 17 ⟨17,by decide⟩ ⟨0,by decide⟩ b =
        [15,16,11,8,12] := by
    decide +kernel
  exact literal b

theorem middle_twelve (c z r : Nat)
    (selected : Terminal57FiveHighMiddle.Selection 12 c z r) :
    c=1 ∧ z=12 ∧ r=14 := by
  simpa [Terminal57FiveHighMiddle.Selection] using selected

theorem row61_twelve_one (v : Fin 19) (c d : Fin 2)
    (hv : v.val=12) (hc : c.val=1) :
    Terminal57FiveHighMiddle.row61 v c d=[7,8,12,14] := by
  have vv : v=⟨12,by decide⟩ := Fin.ext hv
  have cc : c=⟨1,by decide⟩ := Fin.ext hc
  subst v
  subst c
  have literal : ∀ d : Fin 2,
      Terminal57FiveHighMiddle.row61 ⟨12,by decide⟩ ⟨1,by decide⟩ d =
        [7,8,12,14] := by
    decide +kernel
  exact literal d

theorem fourteen_selection (a c d r : Nat)
    (selected : Terminal61EightFourth.Selection 12 14 a c d r) :
    a=1 ∧ r=11+c := by
  simpa [Terminal61EightFourth.Selection,Terminal61EightFourth.TwelveLow,
    Terminal61EightFourth.TwelveHigh] using selected

theorem fourteen_second (v : Nat)
    (entry : Terminal61EightFourth.SourceEntry 12 ((14+1)/10) v) : v=17 := by
  simpa [Terminal61EightFourth.SourceEntry] using entry

#print axioms fifth_seventeen_source
#print axioms high_cut_equal_one
#print axioms row59_seventeen_zero
#print axioms middle_twelve
#print axioms row61_twelve_one
#print axioms fourteen_selection
#print axioms fourteen_second
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeen
