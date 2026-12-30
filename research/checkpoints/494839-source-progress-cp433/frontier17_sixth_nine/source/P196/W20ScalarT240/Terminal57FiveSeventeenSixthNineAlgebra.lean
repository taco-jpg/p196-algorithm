import P196.W20ScalarT240.Terminal55SevenSeventhAlgebra
import P196.W20ScalarT240.Terminal57FiveHighSixthForwardAlgebra

namespace W20ScalarT240.Terminal57FiveSeventeenSixthNine
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem binary (b : Nat) (hb : b≤1) : b=0 ∨ b=1 := by
  omega

private theorem lower_nine (r : Nat) (h : 9≤r+5) : 4≤r := by
  omega

theorem nine_source (z a : Nat) (lower : 5≤z) (upper : z≤9)
    (ha : a≤1) (gate : (z+a)/10=0)
    (image : Terminal55SevenSixth.sixth56 z a=9) :
    z=9 ∧ a=0 := by
  have za : z+a≤9 := by omega
  by_cases nine : z=9
  · exact ⟨nine,by omega⟩
  · have z8 : z≤8 := by omega
    have low : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have high : (z+a)%10=z+a := Nat.mod_eq_of_lt (by omega)
    simp only [Terminal55SevenSixth.sixth56,low,high] at image
    omega

theorem nine_low_image (r alpha s beta k : Nat)
    (ha : alpha≤1) (hb : beta≤1) (lower : 4≤r)
    (source : (r+alpha)/10=0)
    (image : s=Terminal55SevenSeventh.seventh56 9 r alpha)
    (target : (s+beta)/10=0)
    (last : k=(s+9/10)%10+(9+0)%10) :
    s=9 ∧ k=18 := by
  have ra : r+alpha≤9 := by omega
  have sUpper : s≤9 := by omega
  have high : (r+alpha)%10=r+alpha := Nat.mod_eq_of_lt (by omega)
  change s=(r+1)%10+(r+alpha)%10 at image
  rw [high] at image
  have s9 : s=9 := by
    by_cases nine : r=9
    · have alpha0 : alpha=0 := by omega
      simpa only [nine,alpha0] using image
    · have r8 : r≤8 := by omega
      have low : (r+1)%10=r+1 := Nat.mod_eq_of_lt (by omega)
      rw [low] at image
      omega
  refine ⟨s9,?_⟩
  simpa only [s9] using last

theorem sixteen_eighteen_excluded :
    ¬ Terminal57FiveHighSixthForward.Allowed 17 16 18 := by
  simp [Terminal57FiveHighSixthForward.Allowed,Terminal57FiveHighSixthForward.table17]

theorem nine_carry (z a r alpha u s beta b k : Nat)
    (lower : 5≤z) (upper : z≤9)
    (ha : a≤1) (halpha : alpha≤1) (hbeta : beta≤1) (hb : b≤1)
    (source5 : (z+a)/10=0)
    (uImage : u=Terminal55SevenSixth.sixth56 z a)
    (incoming : z≤r+5)
    (source6 : (r+alpha)/10=a)
    (sImage : s=Terminal55SevenSeventh.seventh56 z r alpha)
    (target6 : (s+beta)/10=b)
    (kImage : k=(s+u/10)%10+(u+b)%10)
    (allowed : Terminal57FiveHighSixthForward.Allowed 17
      (Terminal55SevenSixth.fifth57 7 u b) k)
    (nine : u=9) :
    b=1 ∧ Terminal55SevenSixth.fifth57 7 u b=17 := by
  have scalar : Terminal55SevenSixth.sixth56 z a=9 := uImage.symm.trans nine
  obtain ⟨z9,a0⟩ := nine_source z a lower upper ha source5 scalar
  have r4 : 4≤r := lower_nine r (by simpa only [z9] using incoming)
  rcases binary b hb with b0 | b1
  · have cut55 : (r+alpha)/10=0 := by simpa only [a0] using source6
    have source : s=Terminal55SevenSeventh.seventh56 9 r alpha := by
      simpa only [z9] using sImage
    have cut56 : (s+beta)/10=0 := by simpa only [b0] using target6
    have last : k=(s+9/10)%10+(9+0)%10 := by
      simpa only [nine,b0] using kImage
    obtain ⟨s9,k18⟩ := nine_low_image r alpha s beta k halpha hbeta r4 cut55 source cut56 last
    have impossible : Terminal57FiveHighSixthForward.Allowed 17 16 18 := by
      simpa only [nine,b0,k18,Terminal55SevenSixth.fifth57] using allowed
    exact False.elim (sixteen_eighteen_excluded impossible)
  · refine ⟨b1,?_⟩
    simpa only [nine,b1] using (show Terminal55SevenSixth.fifth57 7 9 1=17 from rfl)

theorem sixteen_requires_eighteen (u b : Nat) (hb : b≤1)
    (range : u=9 ∨ (11≤u ∧ u≤18))
    (nine : u=9 → b=1)
    (image : Terminal55SevenSixth.fifth57 7 u b=16) : u=18 := by
  rcases range with u9 | large
  · have b1 := nine u9
    have impossible : (17:Nat)=16 := by
      simpa only [u9,b1,Terminal55SevenSixth.fifth57] using image
    exact False.elim ((by decide : ¬ ((17:Nat)=16)) impossible)
  · have quotient : (u+b)/10=1 := by omega
    have remainder : u%10=u-10 := by omega
    simp only [Terminal55SevenSixth.fifth57,quotient,remainder] at image
    omega

theorem eighteen_source (z a : Nat) (lower : 5≤z) (upper : z≤9)
    (ha : a≤1) (gate : (z+a)/10=0)
    (image : Terminal55SevenSixth.sixth56 z a=18) :
    z=8 ∧ a=1 := by
  have za : z+a≤9 := by omega
  by_cases nine : z=9
  · have a0 : a=0 := by omega
    have impossible : (9:Nat)=18 := by
      simpa only [nine,a0,Terminal55SevenSixth.sixth56] using image
    exact False.elim ((by decide : ¬ ((9:Nat)=18)) impossible)
  · have z8 : z≤8 := by omega
    have low : (z+1)%10=z+1 := Nat.mod_eq_of_lt (by omega)
    have high : (z+a)%10=z+a := Nat.mod_eq_of_lt (by omega)
    simp only [Terminal55SevenSixth.sixth56,low,high] at image
    omega

theorem sixteen_seventh_bounds (r alpha : Nat) (ha : alpha≤1)
    (gate : (r+alpha)/10=1) (upper : r≤8+4) : 9≤r ∧ r≤12 := by
  omega

#print axioms nine_source
#print axioms nine_low_image
#print axioms sixteen_eighteen_excluded
#print axioms nine_carry
#print axioms sixteen_requires_eighteen
#print axioms eighteen_source
#print axioms sixteen_seventh_bounds
end W20ScalarT240.Terminal57FiveSeventeenSixthNine
