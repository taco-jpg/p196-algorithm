import P196.W20ScalarT240.Terminal17ElevenSeventhActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal17ElevenWidth
open ColumnNormalization Terminal17ElevenSeventh
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤19) : base+t<240 := by
  omega

private theorem source_scalar_incompatible
    (base k z a u : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (p : SourceCases k z a u)
    (hz : z=scalar (base+17)) (hu : u=scalar (base+19)) : False := by
  rcases hb with rfl | rfl | rfl
  · change z=4 at hz
    change u=16 at hu
    unfold SourceCases at p
    omega
  · change z=16 at hz
    change u=10 at hu
    unfold SourceCases at p
    omega
  · change z=10 at hz
    change u=4 at hu
    unfold SourceCases at p
    omega

private theorem width_seven_of_not_eight (width : Nat)
    (lower : 7≤width) (upper : ¬8≤width) : width=7 := by
  omega

theorem caps_low11_high13_eleven_width_seven_excluded
    (rows : List (List Nat)) (hc : capsB 7 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) : False := by
  obtain ⟨k,z,u,v,a,b,c,d,p⟩ :=
    caps_low11_high13_eleven_seventh_profile
      7 rows hc base hb k11 hentry h13one hv
  have tail17 := caps_scalar_tail 7 rows hc (base+17)
    (phase_lt base 17 hb (by decide))
  have tail19 := caps_scalar_tail 7 rows hc (base+19)
    (phase_lt base 19 hb (by decide))
  change (rows.getD (base+17) []).getD 6 0=scalar (base+17) at tail17
  change (rows.getD (base+19) []).getD 6 0=scalar (base+19) at tail19
  exact source_scalar_incompatible base k.val z.val a.val u.val hb p.sources
    (p.zval.trans tail17) (p.uval.trans tail19)

theorem caps_low11_high13_eleven_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) : 8≤width := by
  have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
    width rows hc base hb k11 hentry h13one
  by_cases hw8 : 8≤width
  · exact hw8
  · have eq7 := width_seven_of_not_eight width hw7 hw8
    subst width
    exact False.elim (caps_low11_high13_eleven_width_seven_excluded
      rows hc base hb k11 hentry h13one hv)

#print axioms caps_low11_high13_eleven_width_seven_excluded
#print axioms caps_low11_high13_eleven_width_eight
end W20ScalarT240.Terminal17ElevenWidth
