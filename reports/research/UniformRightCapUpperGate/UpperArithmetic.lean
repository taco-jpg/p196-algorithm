import P196.UniformRightCapCorner.UpperControl
import Lean.Elab.Tactic.Omega

/-! The original flat bound and upper composition, after the guided control module. -/
namespace N76UniformRightCapCorner
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

private theorem even_flat_upper (D q s k x : Nat)
    (hDlo : 5≤D) (hDhi : D≤8) (hqlow : D≤q+1)
    (hq : q≤18) (hs : s≤18) (hk : k≤1)
    (hslope : 9≤q → s+D≤q+10)
    (hx : (q+1)%10+(q+(s+k)/10)%10=x)
    (heven : x%2=0) :
    (s+(q+1)/10)%10+(s+k)%10+2*D≤x+20 := by
  have hz : (s+(q+1)/10)%10+(s+k)%10≤18 := by omega
  by_cases hlarge : 2*D≤x+2
  · omega
  have hcarryBound : (s+k)/10≤1 := by omega
  -- Establish the inner carry before using any quotient order at q=9.
  have hcarry : (s+k)/10=1 := by omega
  have hq9 : 9≤q := by omega
  have hleft : (q+1)/10=1 := by omega
  have hxrel : x+18=2*q := by omega
  have hsq := hslope hq9
  by_cases hs9 : s=9
  · subst s
    omega
  · have hs10 : 10≤s := by omega
    omega

/-- For uniform digit D>=5, an even final head bounds the final second
coefficient after a shifted edge followed by a flat edge. -/
theorem parametric_even_corner_upper (D C a b e k0 q s k1 x z : Nat)
    (hDlo : 5≤D) (hDhi : D≤8) (hC : C≤1)
    (ha : a≤18) (hb : b≤18) (he : e≤18) (hk0 : k0≤1) (hk1 : k1≤1)
    (hp : (a+C)%10+(D+9*C+(a+(b+(e+k0)/10)/10)/10)%10=2*D)
    (hq : (b+(a+C)/10)%10+(a+(b+(e+k0)/10)/10)%10=q)
    (hs : (e+(b+(a+C)/10)/10)%10+(b+(e+k0)/10)%10=s)
    (hx : (q+(2*D)/10)%10+(q+(s+k1)/10)%10=x)
    (hz : (s+(q+(2*D)/10)/10)%10+(s+k1)%10=z)
    (heven : x%2=0) :
    z+2*D≤x+20 := by
  have hq18 : q≤18 := by omega
  have hs18 : s≤18 := by omega
  have hflat : (2*D)/10=1 := by omega
  have hm := parametric_shifted_middle_control D C a b e k0 q s
    hDlo hDhi hC ha hb he hk0 hp hq hs
  have hh := even_flat_upper D q s k1 x hDlo hDhi hm.1 hq18 hs18 hk1 hm.2
    (by simpa only [hflat] using hx) heven
  have hz1 : (s+(q+1)/10)%10+(s+k1)%10=z := by simpa only [hflat] using hz
  rw [hz1] at hh
  exact hh

#print axioms parametric_shifted_middle_control
#print axioms parametric_even_corner_upper
end N76UniformRightCapCorner
