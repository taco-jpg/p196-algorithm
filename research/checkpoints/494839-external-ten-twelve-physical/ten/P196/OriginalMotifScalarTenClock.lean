import P196.OriginalMotifScalarTenMembership
import P196.OriginalMotifScalarFiniteReturn

/-! SOURCE_ONLY_UNCOMPILED. Compose the existing finite graph
certificates with the exact original physical port coverage.
No cap-width bound, palindrome-safety hypothesis or actual196
ancestry is imposed on a legal ten-clock scalar cap return. -/
namespace P196.OriginalMotifScalarTenClock
open P196.OriginalMotifScalarBoundaryLift
open P196.OriginalMotifScalarTenGraph
open P196.OriginalMotifScalarTenCalendar
open P196.OriginalMotifScalarTenPhysicalPorts
open P196.OriginalMotifScalarTenMembership
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 10000000

private theorem representative_growth_last :
    ∀ m∈representatives, bit10 m 9=1 := by decide

/-- An exact closed legal scalar boundary calendar cannot have ten
clocks, irrespective of the positive common cap width. -/
theorem scalar_legal_ten_return_impossible
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ t, LegalScalarBoundary S (x t) (y t) (d t)
      (x (t+1)) (y (t+1)) (d (t+1)) (g t))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0) : False := by
  obtain ⟨j,hrep,hr⟩ := ten_legal_return_representative S x y d g hS h hx hy hd
  let xr := fun t => x ((t+j.val)%10)
  let yr := fun t => y ((t+j.val)%10)
  let dr := fun t => d ((t+j.val)%10)
  let gr := fun t => g ((t+j.val)%10)
  have hr' : ∀ t, LegalScalarBoundary S (xr t) (yr t) (dr t)
      (xr (t+1)) (yr (t+1)) (dr (t+1)) (gr t) := hr
  have hindex : (10+j.val)%10=(0+j.val)%10 := by omega
  have hxr : xr 10=xr 0 := congrArg x hindex
  have hyr : yr 10=yr 0 := congrArg y hindex
  have hdr : dr 10=dr 0 := congrArg d hindex
  let m := mask10 gr
  have hm : m∈representatives := hrep
  have hlast : bit10 m 9=1 := representative_growth_last m hm
  let M := grownMiddle gr 7
  let W := fun t => S+M t+S
  let e := fun t => scalarPackedDigits S (M t) (xr t) (yr t) (dr t)
  let s := fun i => physicalPort10 m e W i
  have endpoints := packed_legal_ten_ports S xr yr dr gr hS hr'
  change s 0=initialPort10 m ∧ s (S+1)=terminalPort10 m (dr 0) at endpoints
  have edges : ∀ i, i<S+1 →
      s (i+1)∈tenForward m (s i) := by
    intro i hi
    exact packed_ten_spatial_membership S xr yr dr gr hS hr'
      hxr hyr hdr hlast i (by omega)
  have hvalid : dr 0=3 ∨ dr 0=6 := (ten_phase_digits S xr yr dr gr hr').1
  change m∈tenCases.map TenCase.mask at hm
  obtain ⟨c,hc,hcm⟩ := List.mem_map.mp hm
  have ec := ten_graph_endpoint_codes c hc
  have hstart : s 0=c.initial := by rw [endpoints.1,←hcm,ec.1]
  have bad := ten_forward_graph_obstruction c hc s (S+1) hstart
    (fun i hi => by rw [hcm]; exact edges i hi)
  rcases hvalid with h3|h6
  · apply bad.1
    rw [endpoints.2,←hcm,h3,ec.2.1]
  · apply bad.2
    rw [endpoints.2,←hcm,h6,ec.2.2]

/-- Explicit finite-return consumer. Reuses Root's existing endpoint
extension; the original finite growth clock and physical cap seam are
not silently replaced by an all-clock hypothesis. -/
theorem scalar_legal_finite_ten_return_impossible
    (S : Nat) (x y d g : Nat → Nat) (hS : 0<S)
    (h : ∀ j, j<10 → LegalScalarBoundary S (x j) (y j) (d j)
      (x (j+1)) (y (j+1)) (d (j+1)) (g j))
    (hx : x 10=x 0) (hy : y 10=y 0) (hd : d 10=d 0) : False := by
  have he := P196.OriginalMotifScalarFiniteReturn.scalar_legal_finite_return_periodic
    S 10 x y d g (by decide) h hx hy hd
  exact scalar_legal_ten_return_impossible S
    (fun j => x (j%10)) (fun j => y (j%10))
    (fun j => d (j%10)) (fun j => g (j%10)) hS he
    (by rfl) (by rfl) (by rfl)

#print axioms scalar_legal_ten_return_impossible
#print axioms scalar_legal_finite_ten_return_impossible
end P196.OriginalMotifScalarTenClock
