import P196.Actual196NongrowthAdjacency.PZeroAZeroFourthRefinement
import P196.Actual196TwoFourteenPZeroWidthBoundary

/-! SOURCE_ONLY_UNCOMPILED.
Append the accepted CP153 nongrowing predecessor to the SAME M226 witness.
The fourth coefficient avoids nine, so its nongrowing source is uniquely
selected, including the retained eighteen boundary. All three b/u arms remain.
The accepted mode classifier and width-four exclusion are not reproved. -/

namespace P196.Actual196NongrowthAdjacency.PZeroAZeroFifthFourthProfile
open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196FourteenSourceEighteenZeroReturn
open Actual196TwoFourteenPZeroEndpointNext
open P196.Actual196NongrowthAdjacency.PZeroAZeroFourthRefinement

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 400000

private theorem last_fourth_window
    (b V h w : Nat) (hb : b < 2) (hh : h < 2)
    (_hlow : 9+2*b ≤ V) (_hhigh : V ≤ 16+2*b)
    (_hform : w = V-8-b+9*h) (heighteen : V = 18 → h = 1) :
    1+b ≤ w ∧ w ≤ 17+b ∧ w ≠ 9 := by
  have hb01 : b = 0 ∨ b = 1 := by omega
  have hh01 : h = 0 ∨ h = 1 := by omega
  rcases hb01 with rfl | rfl <;> rcases hh01 with rfl | rfl <;>
    refine ⟨by omega,by omega,?_⟩
  all_goals
    intro bad
    have hv18 : V = 18 := by omega
    have hcarry := heighteen hv18
    omega

private theorem zero_inlet_fourth_source
    (w D v j : Nat) (hw : 1 ≤ w) (hw18 : w ≤ 18) (hw9 : w ≠ 9)
    (hD : D < 19) (hv : v < 2)
    (hcut : SevenColumn.carry D v = j)
    (he : w = SevenColumn.lowDigit D 0 + SevenColumn.lowDigit D v) :
    D = 10*j+w/2 ∧ v = w%2 := by
  by_cases hw17 : w ≤ 17
  · obtain ⟨hsource,hport,_hlow⟩ :=
      Actual196BSecondNongrowingRootOneNongrowingUniqueness.nongrowing_inverse_unique
        w D 0 j v hw hw17 hw9 hD (by decide) hv hcut he
    exact ⟨by simpa only [Nat.sub_zero] using hsource,
      by simpa only [Nat.sub_zero] using hport⟩
  · have hwEq : w = 18 := by omega
    rw [hwEq] at he ⊢
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl
    · have hD9 : D = 9 := by
        simp only [SevenColumn.lowDigit,Nat.add_zero] at he
        omega
      subst D
      have hj0 : j = 0 := hcut.symm
      subst j
      exact ⟨rfl,rfl⟩
    · simp only [SevenColumn.lowDigit,Nat.add_zero] at he
      omega

private theorem five_nine_fourth_windows
    (b u w D : Nat) (_hb : b < 2) (_hu : u < 2) (_hbu : b ≤ u)
    (_hlow : 1+b ≤ w) (_hhigh : w ≤ 17+b)
    (_hform : D = 10*(u-b)+w/2) :
    (u = 0 → b = 0 ∧ D ≤ 8) ∧
    (b = 0 ∧ u = 1 → 10 ≤ D ∧ D ≤ 18) ∧
    (b = 1 → u = 1 ∧ 1 ≤ D ∧ D ≤ 9) := by
  refine ⟨?_,?_,?_⟩
  · intro hu0
    constructor <;> omega
  · intro hbits
    obtain ⟨hb0,hu1⟩ := hbits
    constructor <;> omega
  · intro hb1
    refine ⟨by omega,?_,?_⟩ <;> omega

theorem pzero_azero_fifth_fourth_profile
    (t L J7 z r b c n7 : Nat) (e7 : Nat → Nat)
    (history : PZeroActualSource t L J7 z r 0 b c n7 e7) :
    PZeroActualSource t L J7 z r 0 b c n7 e7 ∧
    ∃ e K,
      SameNongrowingFourStep (t-7) J7 e7 e K
        [12,7,4+2*z+9*b,2+3*z+2*r+9*c]
        [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] ∧
      ∃ f J Y g Q V,
        SameNongrowingFourStep ((t-7)-1) K e f J
          [6,3,12+z+4*b,10*b+(1+3*z+2*r+9*c)/2] [3,1,16+2*b,Y] ∧
        SameNongrowingFourStep (((t-7)-1)-1) J f g Q
          [3,1,16+2*b,Y] [1,10,17+b,V] ∧
        OneTenHighGrowingPrevious ((((t-7)-1)-1)-1) Q b V g ∧
        0 < 10*b+(1+3*z+2*r+9*c)/2 ∧
        1 ≤ z+r+b+c ∧
        Y = 10*z+((10*b+(1+3*z+2*r+9*c)/2)-1)/2 ∧
        V = 9+(Y+1)/2 ∧
        9+2*b ≤ V ∧ V ≤ 16+2*b ∧
        ∃ h H, Canonical (orbit 196 (((((t-7)-1)-1)-1)-1)) h H ∧
          H+1 = Q ∧ 4 ≤ H ∧
          nextWidth (columnSum h H) H = Q ∧
          (∀ i, i < Q → nextColumns (columnSum h H) H i = columnSum g Q i) ∧
          carry (columnSum h H) H = 1 ∧
          ∃ u w, u < 2 ∧ b ≤ u ∧
            wordPrefix (columnSum h H) 4 = [10,18,8+b+9*u,w] ∧
            SevenColumn.OverflowTail [10,17+b,V]
              (segment (columnSum h H) 1 3) 10 1 1 ∧
            carry (columnSum h H) 3 = u ∧
            carry (columnSum h H) (H-3) < 2 ∧
            carry (columnSum h H) (H-3) =
              (w+carry (columnSum h H) (H-4))/10 ∧
            w = V-8-b+9*carry (columnSum h H) (H-3) ∧
            carry (columnSum h H) 4 = carry (columnSum h H) (H-3) ∧
            (V = 18 → carry (columnSum h H) (H-3) = 1) ∧
            5 ≤ H ∧ 1+b ≤ w ∧ w ≤ 17+b ∧ w ≠ 9 ∧
            ∃ p P D v,
              SameNongrowingFourStep (((((t-7)-1)-1)-1)-1) H h p P
                [10,18,8+b+9*u,w] [5,9,4+4*u+b,D] ∧
              D < 19 ∧ v < 2 ∧
              SevenColumn.carry D v = u-b ∧
              w = SevenColumn.lowDigit D 0 + SevenColumn.lowDigit D v ∧
              D = 10*(u-b)+w/2 ∧ v = w%2 ∧
              (u = 0 → b = 0 ∧ D ≤ 8) ∧
              (b = 0 ∧ u = 1 → 10 ≤ D ∧ D ≤ 18) ∧
              (b = 1 → u = 1 ∧ 1 ≤ D ∧ D ≤ 9) := by
  have hb : b < 2 := by
    obtain ⟨_he7,_hJL,_hJ,_hz,_hr,hports,_hc4,_hp7⟩ := history
    exact hports.2.1
  obtain ⟨keep,e,K,hstep,f,J,Y,g,Q,V,hs1,hs2,hgrow,
    hpositive,hnonzero,hY,hV,hVlow,hVhigh,
    h,H,hcanon,hHQ,hH4,hwidth,hjoin,hmode,u,w,
    hubit,hbu,hprefix,htail,hl3,hupperbit,huppercut,hform,hl4,heighteen⟩ :=
    P196.Actual196NongrowthAdjacency.PZeroAZeroFourthRefinement.pzero_azero_fourth_refinement
      t L J7 z r b c n7 e7 history
  have hH5 := Actual196TwoFourteenPZeroWidthBoundary.actual_ten_eighteen_width_at_least_five
    (((((t-7)-1)-1)-1)-1) H (8+b+9*u) w h hH4 hcanon hprefix
  have hwindow := last_fourth_window b V (carry (columnSum h H) (H-3)) w
    hb hupperbit hVlow hVhigh hform heighteen
  obtain ⟨p,P,D,v,hstep5,hD,hv,hcut,hem⟩ :=
    Actual196TwoFourteenPZeroEndpointNext.actual_ten_eighteen_azero_predecessor
      (((((t-7)-1)-1)-1)-1) H b u w h hH5 hb hubit hbu hcanon hprefix
  have hw1 : 1 ≤ w := Nat.le_trans (Nat.le_add_right 1 b) hwindow.1
  have hw18 : w ≤ 18 :=
    Nat.le_trans hwindow.2.1 (Nat.add_le_add_left (Nat.le_of_lt_succ hb) 17)
  obtain ⟨hDform,hvform⟩ := zero_inlet_fourth_source w D v (u-b)
    hw1 hw18 hwindow.2.2 hD hv hcut hem
  have hcases := five_nine_fourth_windows b u w D hb hubit hbu
    hwindow.1 hwindow.2.1 hDform
  exact ⟨keep,e,K,hstep,f,J,Y,g,Q,V,hs1,hs2,hgrow,
    hpositive,hnonzero,hY,hV,hVlow,hVhigh,
    h,H,hcanon,hHQ,hH4,hwidth,hjoin,hmode,u,w,
    hubit,hbu,hprefix,htail,hl3,hupperbit,huppercut,hform,hl4,heighteen,
    hH5,hwindow.1,hwindow.2.1,hwindow.2.2,
    p,P,D,v,hstep5,hD,hv,hcut,hem,hDform,hvform,hcases.1,hcases.2.1,hcases.2.2⟩

#print axioms P196.Actual196NongrowthAdjacency.PZeroAZeroFifthFourthProfile.pzero_azero_fifth_fourth_profile

end P196.Actual196NongrowthAdjacency.PZeroAZeroFifthFourthProfile
