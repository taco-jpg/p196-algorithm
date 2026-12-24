import Mass

/-! Concrete nine-track consumer for the original240-row mass law.
This is the fixed physical instance, not a new generic recurrence API. -/
namespace W20ScalarT240
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def massTrack (r : Nat) : Nat → Nat
  | 0 => r%9
  | n+1 => (2*massTrack r n+massCredit n+9-massDebit n%9)%9

/-- The single actual root residue chooses every actual row, including row240=0. -/
theorem caps_mass_track (width : Nat) (rows : List (List Nat))
    (h : capsB width rows=true) (n : Nat) (hn : n≤240) :
    (rows.getD (n%240) []).sum%9 =
      massTrack ((rows.getD 0 []).sum%9) n := by
  induction n with
  | zero => simp only [Nat.zero_mod,massTrack,Nat.mod_mod]
  | succ n ih =>
    have ht : n<240 := by omega
    have hp := ih (by omega)
    rw [Nat.mod_eq_of_lt ht] at hp
    have he := caps_mass_mod9 width rows h n ht
    rw [massTrack]
    omega

/-- The exact nine possible residue tracks all close at the physical period. -/
theorem mass_tracks_close : ∀ r : Fin 9, massTrack r.val 240=r.val := by
  decide +kernel

#print axioms caps_mass_track
#print axioms mass_tracks_close
#eval ((List.range 240).map massDebit) :: ((List.range 240).map massCredit) ::
  (List.range 9).map (fun r => (List.range 241).map (massTrack r))
end W20ScalarT240

