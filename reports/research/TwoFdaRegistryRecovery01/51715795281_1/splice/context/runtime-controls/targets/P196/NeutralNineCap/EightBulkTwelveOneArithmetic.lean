import P196.NeutralNineCap.EightBulkTwelveOneClosingArithmetic
import P196.NeutralNineCap.EightBulkTwelveOneOpeningArithmetic

/-! Preserve the public API while compiling the closing and opening
certificates as separate new modules. The original failed source is retained. -/
namespace NeutralNineCap.EightBulkTwelveOneArithmetic
open N76RootSuffixObstruction
set_option Elab.async false

theorem closing_twelve_fourth_ge_nine
    (a b c d l A B C m x : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hl : l≤1)
    (hA : A≤18) (hB : B≤18) (hC : C≤18) (hm : m≤1)
    (he : evenTail [a,b,c,d] l 1 0=[A,B,C,2])
    (ho : oddTail [A,B,C] m 2=[x,12,1,4]) : 9≤x := by
  exact EightBulkTwelveOneClosingArithmetic.closing_twelve_fourth_ge_nine a b c d l A B C m x ha hb hc hd hl hA hB hC hm he ho

theorem opening_twelve_scalar_min
    (x c0 L c1 z c2 U V c3 K H c4 A c5 : Nat)
    (hx : x≤18) (hc0 : c0≤1) (hc1 : c1≤1) (hc2 : c2≤1)
    (hc3 : c3≤1) (hc4 : c4≤1) (hc5 : c5≤1) (hKb : K≤18)
    (hL : L=2+(x+c0)/10+(x+1)%10)
    (hz : z=(L+c1)%10+L%10)
    (hU : U=(8+(L+c1)/10+(z+c2)/10)%10+
      (z+(9+(L+c1)/10)/10)%10)
    (hV : V=(10+(8+(L+c1)/10+(z+c2)/10)/10)%10+
      (9+(L+c1)/10)%10)
    (hK : K=(U+c3)%10+(U+V/10)%10)
    (hH : H=(V+(U+c3)/10)%10+V%10)
    (hA : A=(H+(K+c4)/10)%10+(K+H/10)%10)
    (hborder3 : (V+(U+c3)/10)/10=0)
    (hborder4 : 4+(H+(K+c4)/10)/10+H%10=5)
    (hborder5 : (A+c5)/10=0) : 10≤L := by
  exact EightBulkTwelveOneOpeningArithmetic.opening_twelve_scalar_min x c0 L c1 z c2 U V c3 K H c4 A c5 hx hc0 hc1 hc2 hc3 hc4 hc5 hKb hL hz hU hV hK hH hA hborder3 hborder4 hborder5

theorem closing_opening_twelve_options (x c L : Nat)
    (hx : x≤18) (hc : c≤1) (hclose : 9≤x)
    (hL : L=2+(x+c)/10+(x+1)%10) (hopen : 10≤L) :
    x=16 ∨ x=17 ∨ x=18 := by
  exact EightBulkTwelveOneOpeningArithmetic.closing_opening_twelve_options x c L hx hc hclose hL hopen

#print axioms closing_twelve_fourth_ge_nine
#print axioms opening_twelve_scalar_min
#print axioms closing_opening_twelve_options
end NeutralNineCap.EightBulkTwelveOneArithmetic
