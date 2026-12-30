import CompactCompatibility
import Lean.PrivateName

/-! Geometry of the original Compact donor. Copied strips remain on the
phase lattice. No historical exclusion or finite donor decision is repeated. -/
namespace Rec0Rotation.CompactDonorGeometry
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

open Lean in
macro "compactGeometryOriginalRun" : term =>
  return mkIdent (mkPrivateNameCore `CompactCompatibility
    `Rec0Rotation.run_core_orbit_compatible)

open Lean in
macro "compactGeometryOriginalEdge" : term =>
  return mkIdent (mkPrivateNameCore `CompactCompatibility
    `Rec0Rotation.periodic_core_edge_compatible)

/-- Four complete phase tiles surround the same donor residual. -/
theorem periodicDonor_phase_factorization (i : Nat) (hi : i ≤ 8) :
    run periodicDonor i =
      rp (tile (phaseIter 0 i)) 4 ++ run [] i ++
        rp (tile (phaseIter 0 i)).reverse 4 := by
  have hb : Bounded ([] : List Nat) := by simp [Bounded]
  have hd : Bounded periodicDonor := frame_bounded 4 hb
  have he := (run_aligned hb i hi).2.2 4
  have hf := (run_aligned hd i hi).2.2 0
  have hinput : template 0 5 [] = template 0 1 periodicDonor := by
    simpa only [periodicDonor,frame] using
      (template_add_core (0 : Fin 8) 1 4 [])
  have hs : template (phaseIter 0 i) 0 (run periodicDonor i) =
      template (phaseIter 0 i) 4 (run [] i) := by
    rw [← hf,← hinput]
    exact he
  apply template_injective_core (phaseIter 0 i) 0
  exact hs.trans (template_add_core (phaseIter 0 i) 0 4 (run [] i))

def phasePrefix (i q p : Nat) : List Nat :=
  cap (phaseIter 0 i) ++ rp (tile (phaseIter 0 i)) q ++
    (rp (tile (phaseIter 0 i)) 4).take p

def liftedCompactRow (i q p : Nat) (C : List Nat) : List Nat :=
  template (phaseIter 0 i) q (replaceCore p (run periodicDonor i) C)

/-- Exact lattice prefix, whole width and ceiling half-width. -/
theorem copied_prefix_geometry (i q p : Nat) (C : List Nat)
    (hi : i ≤ 8) (hp : p ≤ 80) :
    (liftedCompactRow i q p C).take (phasePrefix i q p).length =
        phasePrefix i q p ∧
      (liftedCompactRow i q p C).length =
        2*(phasePrefix i q p).length+C.length ∧
      ((liftedCompactRow i q p C).length+1)/2 -
        (phasePrefix i q p).length = (C.length+1)/2 := by
  have hf := periodicDonor_phase_factorization i hi
  have htile : (rp (tile (phaseIter 0 i)) 4).length = 80 := by
    simp only [length_rp,(phase_bounds (phaseIter 0 i)).2.1]
  have hp' : p ≤ (rp (tile (phaseIter 0 i)) 4).length := by omega
  have hx : p ≤ (run periodicDonor i).length := by
    rw [hf]
    simp only [List.length_append,List.length_reverse,length_rp,
      (phase_bounds (phaseIter 0 i)).2.1]
    omega
  have ht : (run periodicDonor i).take p =
      (rp (tile (phaseIter 0 i)) 4).take p := by
    rw [hf]
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length hp']
  have htake : ((rp (tile (phaseIter 0 i)) 4).take p).length = p := by
    rw [List.length_take,Nat.min_eq_left hp']
  have hdrop : ((run periodicDonor i).drop
      ((run periodicDonor i).length-p)).length = p := by
    rw [List.length_drop]
    omega
  have hprefix : (phasePrefix i q p).length = 39+20*q+p := by
    simp only [phasePrefix,List.length_append,htake,length_rp,
      (phase_bounds (phaseIter 0 i)).1,(phase_bounds (phaseIter 0 i)).2.1]
    omega
  have hsplit : liftedCompactRow i q p C =
      phasePrefix i q p ++ C ++
        (run periodicDonor i).drop ((run periodicDonor i).length-p) ++
        rp (tile (phaseIter 0 i)).reverse q ++ (cap (phaseIter 0 i)).reverse := by
    simp only [liftedCompactRow,phasePrefix,template,replaceCore,ht,List.append_assoc]
  have hlength : (liftedCompactRow i q p C).length =
      2*(phasePrefix i q p).length+C.length := by
    rw [hsplit]
    simp only [List.length_append,List.length_reverse,hdrop,length_rp,
      (phase_bounds (phaseIter 0 i)).1,(phase_bounds (phaseIter 0 i)).2.1]
    omega
  refine ⟨?_,hlength,?_⟩
  · rw [hsplit]
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  · omega

private theorem compactStep_length (t : Nat) (p : W20Spatial.Port) (C : List Nat) :
    (compactStep t p C).length =
      if t%4=0 then C.length-1 else if t%2=0 then C.length+1 else C.length := by
  by_cases h4 : t%4=0
  · simp [compactStep,h4,length_pairs,norm_length]
  · by_cases h2 : t%2=0
    · simp [compactStep,h4,h2,length_pairs,norm_length]
    · simp [compactStep,h4,h2,length_pairs,norm_length]

/-- Symbolic length schedule; no coefficient or compatibility premise. -/
theorem compactRun_length_schedule (u : Nat) (C : List Nat)
    (hC : 0 < C.length) (t : Nat) :
    (compactRun u C t).1.length =
      if t%4=1 ∨ t%4=2 then C.length-1 else C.length := by
  induction t with
  | zero => simp [compactRun]
  | succ t ih =>
    change (compactStep t (donorPort u t) (compactRun u C t).1).length = _
    rw [compactStep_length,ih]
    have hc : t%4=0 ∨ t%4=1 ∨ t%4=2 ∨ t%4=3 := by omega
    rcases hc with h | h | h | h
    · have hs : (t+1)%4=1 := by omega
      simp [h,hs]
    · have h2 : t%2=1 := by omega
      have hs : (t+1)%4=2 := by omega
      simp [h,h2,hs]
    · have h2 : t%2=0 := by omega
      have hs : (t+1)%4=3 := by omega
      simp [h,h2,hs,Nat.sub_add_cancel (by omega : 1 ≤ C.length)]
    · have h2 : t%2=1 := by omega
      have hs : (t+1)%4=0 := by omega
      simp [h,h2,hs]

private theorem epoch_bounded {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (hflag : (compactRun u C 80).2 = true)
    (h0 : Bounded (replaceCore u periodicDonor C))
    (k : Nat) (hk : k ≤ 10) :
    Bounded (replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k))) := by
  have hc : ∀ t : Fin 80, coreTimeOK u t.val (coreOrbit u C t.val) :=
    fun t => ((compactRun_snd u C 80).mp hflag) t.val t.isLt
  induction k with
  | zero =>
    simpa only [show offset (0+1)=0 by rfl,Nat.zero_add,Nat.mul_zero,coreOrbit] using h0
  | succ k ih =>
    have he := compactGeometryOriginalEdge (k:=k) hu (by omega) hc
    have hb := (run_aligned (ih (by omega)) 8 (by omega)).2.1
    exact frame_inner he hb

private theorem epoch_actual {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (hflag : (compactRun u C 80).2 = true)
    (h0 : Bounded (replaceCore u periodicDonor C))
    (q k : Nat) (hk : k < 10) :
    wordIter (8*k) (template 0 (q+1) (replaceCore u periodicDonor C)) =
      template 0 (q+1)
        (replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k))) := by
  have hc : ∀ t : Fin 80, coreTimeOK u t.val (coreOrbit u C t.val) :=
    fun t => ((compactRun_snd u C 80).mp hflag) t.val t.isLt
  induction k with
  | zero =>
    simp only [Nat.mul_zero,wordIter,show offset (0+1)=0 by rfl,
      Nat.zero_add,coreOrbit]
  | succ k ih =>
    have hb := epoch_bounded hu hflag h0 k (by omega)
    have he := compactGeometryOriginalEdge (k:=k) hu (by omega) hc
    have hg : gain (k+1) = 0 := by
      unfold gain
      have hz : (k+1)%10 ≠ 0 := by omega
      simp only [hz,ite_false]
    have ha : wordIter 8 (template 0 (q+1)
        (replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k)))) =
        template 0 (q+1)
          (replaceCore (offset (k+2)+u) periodicDonor (coreOrbit u C (8*(k+1)))) := by
      have ht := (bare_edge_iff hb q (gain (k+1)) _).mpr he
      simpa only [hg,Nat.add_zero] using ht
    calc
      wordIter (8*(k+1)) (template 0 (q+1) (replaceCore u periodicDonor C)) =
          wordIter 8 (wordIter (8*k)
            (template 0 (q+1) (replaceCore u periodicDonor C))) := by
        rw [Nat.mul_succ,wordIter_add]
      _ = wordIter 8 (template 0 (q+1)
          (replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k)))) :=
        congrArg (wordIter 8) (ih (by omega))
      _ = template 0 (q+1)
          (replaceCore (offset (k+2)+u) periodicDonor (coreOrbit u C (8*(k+1)))) := ha

/-- Boundedness is propagated from one initial row along the SAME
compatible epoch chain. No future bounded row is assumed. -/
theorem compatible_epoch_geometry {u : Nat} {C : List Nat}
    (hu : u ≤ 19) (hflag : (compactRun u C 80).2 = true)
    (h0 : Bounded (replaceCore u periodicDonor C))
    (k i q : Nat) (hk : k < 10) (hi : i ≤ 8) :
    let p := place (k+1) i+u
    let D := coreOrbit u C (8*k+i)
    let P := wordIter (8*k+i) (template 0 (q+1) (replaceCore u periodicDonor C))
    P.take (phasePrefix i q p).length = phasePrefix i q p ∧
      P.length = 2*(phasePrefix i q p).length+D.length ∧
      (P.length+1)/2-(phasePrefix i q p).length = (D.length+1)/2 := by
  have hc : ∀ t : Fin 80, coreTimeOK u t.val (coreOrbit u C t.val) :=
    fun t => ((compactRun_snd u C 80).mp hflag) t.val t.isLt
  have hr := compactGeometryOriginalRun (k:=k) hu hk hc i hi
  have hb := epoch_bounded hu hflag h0 k (by omega)
  have hw := (run_aligned hb i hi).2.2 q
  have hp : place (k+1) i+u ≤ 80 := by
    unfold place offset
    omega
  have hepoch := epoch_actual hu hflag h0 q k hk
  have he : wordIter (8*k+i) (template 0 (q+1) (replaceCore u periodicDonor C)) =
      liftedCompactRow i q (place (k+1) i+u) (coreOrbit u C (8*k+i)) := by
    rw [wordIter_add,hepoch,hw,hr]
    rfl
  dsimp only
  rw [he]
  exact copied_prefix_geometry i q (place (k+1) i+u) (coreOrbit u C (8*k+i)) hi hp

/-- Incoming Lap supplies the initial bound. Every actual epoch prefix
leaves at most the initial ceiling half-width beside the fold. -/
theorem compatible_epoch_depth_of_incoming_lap {u : Nat} {C E : List Nat}
    (hu : u ≤ 19) (hflag : (compactRun u C 80).2 = true)
    (hin : Lap E (replaceCore u periodicDonor C)) (hC : 0 < C.length)
    (k i q : Nat) (hk : k < 10) (hi : i ≤ 8) :
    let p := place (k+1) i+u
    let P := wordIter (8*k+i) (template 0 (q+1) (replaceCore u periodicDonor C))
    P.take (phasePrefix i q p).length = phasePrefix i q p ∧
      (P.length+1)/2-(phasePrefix i q p).length ≤ (C.length+1)/2 := by
  have hg := compatible_epoch_geometry hu hflag (lap_target hin).1 k i q hk hi
  have hlen : (coreOrbit u C (8*k+i)).length ≤ C.length := by
    rw [← compactRun_fst u C (8*k+i),compactRun_length_schedule u C hC]
    split <;> omega
  dsimp only at hg ⊢
  exact ⟨hg.1,by rw [hg.2.2]; omega⟩

#print axioms periodicDonor_phase_factorization
#print axioms copied_prefix_geometry
#print axioms compactRun_length_schedule
#print axioms compatible_epoch_geometry
#print axioms compatible_epoch_depth_of_incoming_lap
end Rec0Rotation.CompactDonorGeometry
