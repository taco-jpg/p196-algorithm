import P196.Actual196NongrowthAdjacency.PZeroAZeroFifthFourthProfile

open DecimalDigits FoldedDecimal Lychrel196 SevenColumnProjection
open Actual196TwoFourteenOuterDescent
open Actual196TwoFourteenPZeroAZeroGrowing
open Actual196FourteenSourceEighteenZeroReturn

set_option autoImplicit false
set_option Elab.async false
set_option pp.all true

example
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
  exact P196.Actual196NongrowthAdjacency.PZeroAZeroFifthFourthProfile.pzero_azero_fifth_fourth_profile t L J7 z r b c n7 e7 history

#check @P196.Actual196NongrowthAdjacency.PZeroAZeroFifthFourthProfile.pzero_azero_fifth_fourth_profile
#print axioms P196.Actual196NongrowthAdjacency.PZeroAZeroFifthFourthProfile.pzero_azero_fifth_fourth_profile
