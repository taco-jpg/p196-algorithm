import P196.NeutralNineCap.EightBulkClosingThirdTen

/-! The opening arithmetic is isolated from the closing proof for a fresh
strict compilation after the original unexplained process kill. -/
namespace NeutralNineCap.EightBulkTwelveOneOpeningArithmetic
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Scalar consequence of the actual opening windows0 through5.
All carries are supplied by those same physical prefixes in the caller. -/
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
  have hLhi : L≤12 := by omega
  have hq : (L+c1)/10≤1 := by omega
  have hzhi : z≤18 := by omega
  have hp : (z+c2)/10≤1 := by omega
  have hkp : (K+c4)/10≤1 := by omega
  have hq1 : (L+c1)/10=1 := by
    by_cases hq0 : (L+c1)/10=0
    · have hv9 : V=9 := by omega
      have hq3 : (U+c3)/10=0 := by omega
      have hh18 : H=18 := by omega
      omega
    · omega
  have hLlo : 9≤L := by omega
  have hL9 : L≠9 := by
    intro he9
    have hc11 : c1=1 := by omega
    have hz9 : z=9 := by omega
    have hc2cases : c2=0 ∨ c2=1 := by omega
    rcases hc2cases with hc20|hc21
    · have hu9 : U=9 := by omega
      have hv0 : V=0 := by omega
      have hh : H=c3 := by omega
      have hc31 : c3=1 := by omega
      have hk9 : K=9 := by omega
      have ha : A=10+c4 := by omega
      omega
    · have hu0 : U=0 := by omega
      have hv1 : V=1 := by omega
      have hk : K=c3 := by omega
      have hh2 : H=2 := by omega
      omega
  omega

/-- The lower bound comes from the actual closing pair, while L comes
from the actual first opening image. Their intersection is only16/17/18. -/
theorem closing_opening_twelve_options (x c L : Nat)
    (hx : x≤18) (hc : c≤1) (hclose : 9≤x)
    (hL : L=2+(x+c)/10+(x+1)%10) (hopen : 10≤L) :
    x=16 ∨ x=17 ∨ x=18 := by
  omega

#print axioms opening_twelve_scalar_min
#print axioms closing_opening_twelve_options
end NeutralNineCap.EightBulkTwelveOneOpeningArithmetic
