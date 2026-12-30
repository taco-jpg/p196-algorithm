import CompactFiveFlagBoundary
import Lean.PrivateName

/-! A local obstruction to the stored free-odd common-root interface.
The first spatial column is the head of the SAME original compactRun.
The root below is the four-phase common loop root, not its terminal tail.
Only original Link/Step equations at times 0, 1 and 2 are used.
No longer spatial path, scalar-center realization or positive cycle is excluded. -/
namespace Rec0Rotation.CompactFreeOddRootBridge
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

/-- The complete original zero-cut donor profile, with no time rephasing. -/
def zeroDonorProfile : W20Spatial.Profile :=
  fun i => donorPort 0 i.val

/-- The original temporal head column; spatial and temporal order are unchanged. -/
def compactHeadColumn (C : List Nat) : W20Spatial.Column :=
  fun i => gv (compactRun 0 C i.val).1 0

/-- The common root stored in mixed-candidate.json, lifted by phase modulo 4.
This is deliberately distinct from the stored terminal inward profile. -/
def storedLoopRoot : W20Spatial.Profile :=
  fun i =>
    if i.val % 4 = 0 then ⟨1,0,1⟩
    else if i.val % 4 = 1 then ⟨0,1,0⟩
    else if i.val % 4 = 2 then ⟨1,0,9⟩
    else ⟨0,1,0⟩

macro "rootBridgeBoundaryPortZero" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_zero))

macro "rootBridgeBoundaryPortOne" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_one))

macro "rootBridgeBoundaryPortTwo" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactFiveFlagBoundary
    `Rec0Rotation.CompactFiveFlagBoundary.first_port_two))

private theorem two_column_conflict
    (p0 p1 p2 : W20Spatial.Port) (a b c d : Nat)
    (h00 : W20Spatial.Step 0 ⟨1,1,8⟩ 17 11 p0)
    (h01 : W20Spatial.Step 0 p0 a b ⟨1,0,1⟩)
    (h10 : W20Spatial.Step 1 ⟨1,1,0⟩ 11 3 p1)
    (h11 : W20Spatial.Step 1 p1 b c ⟨0,1,0⟩)
    (h20 : W20Spatial.Step 2 ⟨0,0,6⟩ 3 9 p2)
    (h21 : W20Spatial.Step 2 p2 c d ⟨1,0,9⟩) : False := by
  rcases h00 with ⟨_,_,_,hl00,_,_,hb00⟩
  rcases h01 with ⟨hv01,ha,_,hl01,hh01,he01,hb01⟩
  rcases h10 with ⟨_,_,_,hl10,_,_,_⟩
  rcases h11 with ⟨_,_,_,_,_,he11,_⟩
  rcases h20 with ⟨_,_,_,hl20,_,_,_⟩
  rcases h21 with ⟨_,_,_,hl21,_,_,_⟩
  have hp0 : p0.lo = 1 := by
    change (17+1)/10 = p0.lo at hl00
    omega
  have hhi0 : p0.hi ≤ 1 := hv01.2.1
  change (17+p0.hi)%10 + p0.delay = 11 at hb00
  change (a+p0.lo)/10 = 1 at hl01
  change (a+0)/10 = p0.hi at hh01
  change (a+p0.lo)%10 = p0.delay at he01
  change (a+0)%10 + 1 = b at hb01
  have hab : a = 12 ∧ b = 3 := by
    dsimp only at *
    omega
  rcases hab with ⟨ha12,hb3⟩
  have hp1 : p1.lo = 1 := by
    change (11+1)/10 = p1.lo at hl10
    omega
  change (b+p1.lo)%10 + (b+1)%10 = c at he11
  have hc : c = 8 := by omega
  have hp2 : p2.lo = 0 := by
    change (3+0)/10 = p2.lo at hl20
    omega
  change (c+p2.lo)/10 = 1 at hl21
  omega

/-- Neither one nor two original spatial Link edges can join the zero-cut
donor to this common root when the first column is the actual original
compact head column and the first five compatibility flags hold.
No full temporal return is assumed, and no longer bridge is ruled out. -/
theorem compact_zero_first_five_flags_no_short_root_bridge
    (C : List Nat) (hs : C.reverse = C) (hb : ∀ a ∈ C, a ≤ 18)
    (hl : 4 ≤ C.length) (hf : (compactRun 0 C 5).2 = true) :
    ¬ W20Spatial.Link zeroDonorProfile (compactHeadColumn C) storedLoopRoot ∧
    ∀ (middle : W20Spatial.Profile) (second : W20Spatial.Column),
      ¬ (W20Spatial.Link zeroDonorProfile (compactHeadColumn C) middle ∧
        W20Spatial.Link middle second storedLoopRoot) := by
  have hh := (CompactFiveFlagBoundary.compact_zero_five_flags_force_boundary
    C hs hb hl hf).1
  simp only [List.cons.injEq] at hh
  have h0 : gv C 0 = 17 := hh.1
  have h1 : gv (compactRun 0 C 1).1 0 = 11 := hh.2.1
  have h2 : gv (compactRun 0 C 2).1 0 = 3 := hh.2.2.1
  have h3 : gv (compactRun 0 C 3).1 0 = 9 := hh.2.2.2.1
  have dp0 : donorPort 0 0 = (⟨1,1,8⟩ : W20Spatial.Port) :=
    rootBridgeBoundaryPortZero
  have dp1 : donorPort 0 1 = (⟨1,1,0⟩ : W20Spatial.Port) :=
    rootBridgeBoundaryPortOne
  have dp2 : donorPort 0 2 = (⟨0,0,6⟩ : W20Spatial.Port) :=
    rootBridgeBoundaryPortTwo
  constructor
  · intro h
    have he := h (0 : W20Spatial.Time)
    change W20Spatial.Step 0 (donorPort 0 0) (gv C 0)
      (gv (compactRun 0 C 1).1 0) ⟨1,0,1⟩ at he
    rw [dp0,h0,h1] at he
    have hbind := he.2.2.2.2.2.2
    change (17+0)%10 + 1 = 11 at hbind
    omega
  · intro middle second h
    have h00 := h.1 (0 : W20Spatial.Time)
    have h01 := h.2 (0 : W20Spatial.Time)
    have h10 := h.1 (1 : W20Spatial.Time)
    have h11 := h.2 (1 : W20Spatial.Time)
    have h20 := h.1 (2 : W20Spatial.Time)
    have h21 := h.2 (2 : W20Spatial.Time)
    change W20Spatial.Step 0 (donorPort 0 0) (gv C 0)
      (gv (compactRun 0 C 1).1 0) (middle 0) at h00
    change W20Spatial.Step 0 (middle 0) (second 0) (second 1) ⟨1,0,1⟩ at h01
    change W20Spatial.Step 1 (donorPort 0 1)
      (gv (compactRun 0 C 1).1 0) (gv (compactRun 0 C 2).1 0)
      (middle 1) at h10
    change W20Spatial.Step 1 (middle 1) (second 1) (second 2) ⟨0,1,0⟩ at h11
    change W20Spatial.Step 2 (donorPort 0 2)
      (gv (compactRun 0 C 2).1 0) (gv (compactRun 0 C 3).1 0)
      (middle 2) at h20
    change W20Spatial.Step 2 (middle 2) (second 2) (second 3) ⟨1,0,9⟩ at h21
    rw [dp0,h0,h1] at h00
    rw [dp1,h1,h2] at h10
    rw [dp2,h2,h3] at h20
    exact two_column_conflict (middle 0) (middle 1) (middle 2)
      (second 0) (second 1) (second 2) (second 3) h00 h01 h10 h11 h20 h21

#print axioms compact_zero_first_five_flags_no_short_root_bridge
end Rec0Rotation.CompactFreeOddRootBridge
