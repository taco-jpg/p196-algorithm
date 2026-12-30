import P196.W20ScalarT240.Terminal11LowWidthBoundary
import P196.W20ScalarT240.Terminal13LowFifthRefined

namespace W20ScalarT240.Terminal11LowWidthExtension
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_twelve_lt (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) : base+12<240 := by
  omega

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem scalar_of_sixth_prefix
    (rows : List (List Nat)) (hc : capsB 6 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k j v : Nat)
    (hp : (rows.getD (base+12) []).take 6=
      Terminal11LowSixth.prefix12 k j ++ [v]) :
    scalar (base+12)=v := by
  have tail := caps_scalar_tail 6 rows hc (base+12) (phase_twelve_lt base hb)
  change (rows.getD (base+12) []).getD 5 0=scalar (base+12) at tail
  have cell : ((rows.getD (base+12) []).take 6).getD 5 0=
      (Terminal11LowSixth.prefix12 k j ++ [v]).getD 5 0 :=
    congrArg (fun q : List Nat => q.getD 5 0) hp
  rw [take_getD _ 6 5 (by decide)] at cell
  change (rows.getD (base+12) []).getD 5 0=v at cell
  exact tail.symm.trans cell

private theorem scalar_twelve_ne_nine_eighteen
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    scalar (base+12)≠9 ∧ scalar (base+12)≠18 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem six_or_seven (width : Nat) (hw : 6≤width) :
    width=6 ∨ 7≤width := by
  omega

theorem caps_low11_high13_width_six_excluded
    (rows : List (List Nat)) (hc : capsB 6 rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    False := by
  obtain ⟨j,z,a,b,c,_q11,_zz,_aa,_ba,_ca,p⟩ :=
    Terminal11LowSixth.caps_low11_sixth_high_profile
      6 rows hc base hb (by decide) k hentry h13one
  rcases p.2 with low | middle | high
  · have bad := scalar_of_sixth_prefix rows hc base hb k.val j.val 9 low.1
    exact (scalar_twelve_ne_nine_eighteen base hb).1 bad
  · have bad := scalar_of_sixth_prefix rows hc base hb k.val j.val 9 middle.1
    exact (scalar_twelve_ne_nine_eighteen base hb).1 bad
  · have bad := scalar_of_sixth_prefix rows hc base hb k.val j.val 18 high.1
    exact (scalar_twelve_ne_nine_eighteen base hb).2 bad

theorem caps_low11_high13_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1) :
    7≤width := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k hentry
  rcases six_or_seven width hw with rfl | hseven
  · exact False.elim (caps_low11_high13_width_six_excluded rows hc base hb k hentry h13one)
  · exact hseven

theorem caps_low11_phase13_nine_cover
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k.val]) :
    Terminal13LowFifthRefined.NineCover
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4)
      ((rows.getD (base+13) []).getD 4 0)
      (highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 5) := by
  exact Terminal13LowFifthRefined.caps_phase13_nine_cover
    width rows hc base hb
    (Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k hentry)
    k hentry

#print axioms caps_low11_high13_width_six_excluded
#print axioms caps_low11_high13_width_seven
#print axioms caps_low11_phase13_nine_cover
end W20ScalarT240.Terminal11LowWidthExtension
