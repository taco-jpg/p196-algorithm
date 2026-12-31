import CompactCheck
import CompactSpatialTwelveRing

/-! A local obstruction to one proposed meeting input.
This concerns exactly donor cut19 and ring site2, with two SAME Links.
It does not exclude other meeting profiles or longer finite caps. -/
namespace Rec0Rotation.CompactDonorNineteenRingMeeting
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactSpatialTwelveRing
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem donor_ports :
    donorPort 19 0 = (⟨0,1,3⟩ : Port) ∧
    donorPort 19 1 = (⟨1,1,0⟩ : Port) := by
  decide +kernel

private theorem ring_ports :
    ringProfile 2 (0 : Time) = (⟨0,1,2⟩ : Port) ∧
    ringProfile 2 (1 : Time) = (⟨0,0,0⟩ : Port) ∧
    ringProfile 2 (2 : Time) = (⟨1,1,5⟩ : Port) := by
  decide +kernel

private theorem local_clash (r0 r1 r2 : Port)
    (x0 x1 x2 y0 y1 y2 y3 : Nat)
    (h0 : Step 0 ⟨0,1,3⟩ x0 x1 r0)
    (h1 : Step 1 ⟨1,1,0⟩ x1 x2 r1)
    (k0 : Step 0 r0 y0 y1 ⟨0,1,2⟩)
    (k1 : Step 1 r1 y1 y2 ⟨0,0,0⟩)
    (k2 : Step 2 r2 y2 y3 ⟨1,1,5⟩) : False := by
  rcases k2 with ⟨v2,hy2,hy3,l2,h2,e2,b2⟩
  have lr2 : r2.lo≤1 := v2.1
  change (y2+r2.lo)/10=1 at l2
  change 5=(y2+1)%10 at b2
  have ey2 : y2=14 := by omega
  rcases k1 with ⟨v1,hy1,hy2',l1,h1',e1,b1⟩
  have lr1 : r1.lo≤1 := v1.1
  change (y1+r1.lo)/10=0 at l1
  change y1/10=r1.hi at h1'
  change (y1+r1.lo)%10+y1%10=y2 at e1
  have ey1 : y1=7 := by omega
  have er1 : r1.hi=0 := by omega
  rcases k0 with ⟨v0,hy0,hy1',l0,h0',e0,b0⟩
  have lr0 : r0.lo≤1 := v0.1
  change (y0+r0.lo)/10=0 at l0
  change (y0+1)/10=r0.hi at h0'
  change (y0+r0.lo)%10=r0.delay at e0
  change (y0+1)%10+2=y1 at b0
  have ey0 : y0=4 := by omega
  have er0 : r0.hi=0 := by omega
  have ed0 : r0.delay=4+r0.lo := by omega
  rcases h0 with ⟨vp0,hx0,hx1,lp0,hp0,ep0,bp0⟩
  change x0/10=r0.lo at lp0
  change (x0+r0.hi)/10=1 at hp0
  change x0%10=3 at ep0
  change (x0+r0.hi)%10+r0.delay=x1 at bp0
  have ex0 : x0=13 := by omega
  have el0 : r0.lo=1 := by omega
  have ex1 : x1=8 := by omega
  have hp1 := h1.2.2.2.2.1
  change (x1+r1.hi)/10=1 at hp1
  omega

/-- No two original spatial edges join this exact full donor profile to
this exact full ring profile. Both columns and the intermediate profile
are the SAME ones in the two supplied Links. -/
theorem donor_nineteen_ring_two_no_two_links
    (r : Profile) (x y : Column)
    (hleft : Link (fun i : Time => donorPort 19 i.val) x r)
    (hright : Link r y (ringProfile 2)) : False := by
  have h0 := hleft (0 : Time)
  have h1 := hleft (1 : Time)
  have k0 := hright (0 : Time)
  have k1 := hright (1 : Time)
  have k2 := hright (2 : Time)
  change Step 0 (donorPort 19 0) (x 0) (x 1) (r 0) at h0
  change Step 1 (donorPort 19 1) (x 1) (x 2) (r 1) at h1
  change Step 0 (r 0) (y 0) (y 1) (ringProfile 2 0) at k0
  change Step 1 (r 1) (y 1) (y 2) (ringProfile 2 1) at k1
  change Step 2 (r 2) (y 2) (y 3) (ringProfile 2 2) at k2
  rcases donor_ports with ⟨hp0,hp1⟩
  rcases ring_ports with ⟨hq0,hq1,hq2⟩
  rw [hp0] at h0
  rw [hp1] at h1
  rw [hq0] at k0
  rw [hq1] at k1
  rw [hq2] at k2
  exact local_clash (r 0) (r 1) (r 2)
    (x 0) (x 1) (x 2) (y 0) (y 1) (y 2) (y 3) h0 h1 k0 k1 k2

#print axioms Rec0Rotation.CompactDonorNineteenRingMeeting.donor_nineteen_ring_two_no_two_links
end Rec0Rotation.CompactDonorNineteenRingMeeting
