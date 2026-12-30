import CompactCheck

/-! Compatibility-only transport for the original Rec0 compact computation.
The existing donor induction is retained, with the returned core as target.
No equality between the initial and final compact cores is assumed. -/
namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

private theorem run_core_orbit_compatible {u k : Nat} {C : List Nat} (hu : u ≤ 19) (hk : k < 10)
    (h : ∀ t : Fin 80, coreTimeOK u t.val (coreOrbit u C t.val)) (i : Nat) (hi : i ≤ 8) :
    run (replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k))) i =
      replaceCore (place (k+1) i+u) (run periodicDonor i) (coreOrbit u C (8*k+i)) := by
  induction i with
  | zero =>
    simp only [run,Nat.add_zero]
    have ha : offset (k+1)+u ≤ periodicDonor.length := by
      rw [periodicDonor,frame_length]
      unfold offset
      simp only [List.length_nil]
      omega
    rw [show place (k+1) 0+u=20*1+(offset (k+1)+u) by unfold place; omega,
      replace_frame 1 _ ha]
  | succ i ih =>
    have ht : 8*k+i<80 := by omega
    have he := h ⟨8*k+i,ht⟩
    change coreCompatible ((8*k+i)%8) (place ((8*k+i)/8+1) ((8*k+i)%8)+u)
      (run periodicDonor ((8*k+i)%8)) (coreOrbit u C (8*k+i)) at he
    rw [show (8*k+i)%8 = i by omega,show (8*k+i)/8=k by omega] at he
    have hp : place (k+1) i+u < (run periodicDonor i).length := by
      rw [run_length,periodicDonor,frame_length]
      unfold place offset
      simp only [List.length_nil]
      omega
    rw [run,ih (by omega),run,place_step,
      show place (k+1) i+moveAt i+u=place (k+1) i+u+moveAt i by omega,
      show 8*k+(i+1)=(8*k+i)+1 by omega,coreOrbit,coreTimeStep,
      show (8*k+i)%8=i by omega,show (8*k+i)/8=k by omega]
    exact replace_inside (by unfold place; omega) hp he

private theorem periodic_core_edge_compatible {u k : Nat} {C : List Nat} (hu : u ≤ 19) (hk : k < 10)
    (h : ∀ t : Fin 80, coreTimeOK u t.val (coreOrbit u C t.val)) :
    run (replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k))) 8 =
      frame (1+gain (k+1))
        (replaceCore (offset (k+2)+u) periodicDonor (coreOrbit u C (8*(k+1)))) := by
  rw [run_core_orbit_compatible hu hk h 8 (by decide)]
  have ho := periodic_outer_all hk hu
  unfold OuterMatch at ho
  have he : replaceCore (place (k+1) 8+u) (run periodicDonor 8) (coreOrbit u C (8*k+8)) =
      replaceCore (place (k+1) 8+u) (frame (1+gain (k+1)) periodicDonor) (coreOrbit u C (8*k+8)) := by
    unfold replaceCore
    rw [ho.1,ho.2]
  rw [he,place_end,
    show 20*(1+gain (k+1))+offset (k+1+1)+u = 20*(1+gain (k+1))+(offset (k+2)+u) by
      rw [Nat.add_assoc],
    show 8*k+8=8*(k+1) by omega,replace_frame]
  rw [periodicDonor,frame_length]
  unfold offset
  simp only [List.length_nil]
  omega

/-- Eighty compatible original compact steps give an original lap to the
actual returned core, without requiring that core to equal the input. -/
theorem compactRun_compatible_lap {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : (compactRun u C 80).2 = true) :
    Lap (replaceCore u periodicDonor C)
      (replaceCore u periodicDonor (compactRun u C 80).1) := by
  have hc : ∀ t : Fin 80, coreTimeOK u t.val (coreOrbit u C t.val) :=
    fun t => ((compactRun_snd u C 80).mp h) t.val t.isLt
  rw [compactRun_fst]
  let R (k : Nat) := replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k))
  have h0 : R 0 = replaceCore u periodicDonor C := by
    simp only [R,show offset (0+1)=0 by decide,Nat.zero_add,Nat.mul_zero,coreOrbit]
  have h10 : R 10 = replaceCore u periodicDonor (coreOrbit u C 80) := by
    change replaceCore (offset (10+1)+u) periodicDonor (coreOrbit u C (8*10)) = _
    rw [show offset (10+1)=0 by decide,Nat.zero_add,show (8:Nat)*10=80 by decide]
  have hs (k : Nat) (hk : k ≤ 10) : sweep (R 0) k = (R k,true) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sweep,ih (by omega)]
      have he := periodic_core_edge_compatible (k:=k) hu (by omega) hc
      change run (R k) 8 = frame (1+gain (k+1)) (R (k+1)) at he
      rw [he,strip_frame]
      simp
  unfold Lap
  rw [← h0,hs 10 (by decide),h10]

/-- An incoming lap supplies the bounded source required by the existing
physical transport theorem. The returned compact core is kept unchanged. -/
theorem compactRun_actual_of_incoming_lap
    {u : Nat} {C D : List Nat} (hu : u ≤ 19)
    (h : (compactRun u C 80).2 = true)
    (hin : Lap D (replaceCore u periodicDonor C))
    (q : Nat) (hq : 1 ≤ q) :
    wordIter 80 (template 0 q (replaceCore u periodicDonor C)) =
      template 0 (q+1) (replaceCore u periodicDonor (compactRun u C 80).1) :=
  lap_actual (compactRun_compatible_lap hu h) (lap_target hin).1 q hq

#print axioms compactRun_compatible_lap
#print axioms compactRun_actual_of_incoming_lap
end Rec0Rotation
