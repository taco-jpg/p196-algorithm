import CoreMotion

namespace Rec0Rotation
open Agent120.Neutral LatticeBand P8UniversalPump
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def coreTimeStep (u t : Nat) (C : List Nat) : List Nat :=
  coreNext (t%8) (place (t/8+1) (t%8)+u) (run periodicDonor (t%8)) C

def coreTimeOK (u t : Nat) (C : List Nat) : Prop :=
  coreCompatible (t%8) (place (t/8+1) (t%8)+u) (run periodicDonor (t%8)) C

def coreOrbit (u : Nat) (C : List Nat) : Nat → List Nat
  | 0 => C
  | t+1 => coreTimeStep u t (coreOrbit u C t)

def coreCheck (u : Nat) (C : List Nat) : Prop :=
  (∀ t : Fin 80, coreTimeOK u t.val (coreOrbit u C t.val)) ∧ coreOrbit u C 80 = C

theorem replace_frame (k a : Nat) {X C : List Nat} (ha : a ≤ X.length) :
    replaceCore (20*k+a) (frame k X) C = frame k (replaceCore a X C) := by
  rw [replaceCore_splice,replaceCore_splice]
  -- A zero cut of the donor core itself requires a frame on the second input.
  have he : coreAt (20*k) (frame k C) = C := by
    have hl : (rp (tile 0) k).length = 20*k := by
      rw [length_rp,(phase_bounds (0 : Fin 8)).2.1]
    unfold coreAt
    rw [frame_length,show C.length+40*k-20*k-20*k=C.length by omega,
      frame,List.append_assoc,← hl,List.drop_left,List.take_left]
  have h := splice_frame k (X:=X) (Y:=C) (a:=a) (b:=0) ha (by omega)
  rw [Nat.add_zero] at h
  unfold splice at h ⊢
  rw [he] at h
  simpa [coreAt] using h

theorem run_core_orbit {u k : Nat} {C : List Nat} (hu : u ≤ 19) (hk : k < 10)
    (h : coreCheck u C) (i : Nat) (hi : i ≤ 8) :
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
    have he := h.1 ⟨8*k+i,ht⟩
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

theorem periodic_core_edge {u k : Nat} {C : List Nat} (hu : u ≤ 19) (hk : k < 10)
    (h : coreCheck u C) :
    run (replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k))) 8 =
      frame (1+gain (k+1))
        (replaceCore (offset (k+2)+u) periodicDonor (coreOrbit u C (8*(k+1)))) := by
  rw [run_core_orbit hu hk h 8 (by decide)]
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

theorem periodic_core_lap {u : Nat} {C : List Nat} (hu : u ≤ 19) (h : coreCheck u C) :
    Lap (replaceCore u periodicDonor C) (replaceCore u periodicDonor C) := by
  let R (k : Nat) := replaceCore (offset (k+1)+u) periodicDonor (coreOrbit u C (8*k))
  have h0 : R 0 = replaceCore u periodicDonor C := by
    simp only [R,show offset (0+1)=0 by decide,Nat.zero_add,Nat.mul_zero,coreOrbit]
  have h10 : R 10 = R 0 := by
    change replaceCore (offset (10+1)+u) periodicDonor (coreOrbit u C (8*10)) = R 0
    rw [show offset (10+1)=0 by decide,Nat.zero_add,show (8:Nat)*10=80 by decide,h.2,h0]
  have hs (k : Nat) (hk : k ≤ 10) : sweep (R 0) k = (R k,true) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sweep,ih (by omega)]
      have he := periodic_core_edge (k:=k) hu (by omega) h
      change run (R k) 8 = frame (1+gain (k+1)) (R (k+1)) at he
      rw [he,strip_frame]
      simp
  unfold Lap
  rw [← h0,hs 10 (by decide),h10]

theorem periodic_core_seed {u : Nat} {C : List Nat} (hu : u ≤ 19)
    (h : coreCheck u C) (q : Nat) (hq : 1 ≤ q) :
    0 < val 10 (template 0 q (replaceCore u periodicDonor C)) ∧
    Lychrel 10 (val 10 (template 0 q (replaceCore u periodicDonor C))) ∧
    wordIter 80 (template 0 q (replaceCore u periodicDonor C)) =
      template 0 (q+1) (replaceCore u periodicDonor C) := by
  have hl := periodic_core_lap hu h
  have ht := (trial_split _).mpr (Or.inl hl)
  exact ⟨(trial_seed ht q hq).1,(trial_seed ht q hq).2,lap_actual hl (lap_target hl).1 q hq⟩

end Rec0Rotation
