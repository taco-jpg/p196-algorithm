import CompactDonorGeometry
import CompactPeriodicHeadFootprint

/-! An exact first mismatch in the original Compact word, measured against
the original donor word at the same phase. The time25 specialization retains
the original 80 flags and head6 premise at width50. No exclusion or existence is asserted. -/
namespace Rec0Rotation.CompactDepth25Witness
open Agent120.Neutral LatticeBand P8UniversalPump
open Rec0Rotation.CompactDonorGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

open Lean in
macro "depth25OriginalEpoch" : term =>
  return mkIdent (mkPrivateNameCore `CompactDonorGeometry
    `Rec0Rotation.CompactDonorGeometry.epoch_actual)

open Lean in
macro "depth25OriginalBoundedEpoch" : term =>
  return mkIdent (mkPrivateNameCore `CompactDonorGeometry
    `Rec0Rotation.CompactDonorGeometry.epoch_bounded)

private theorem take_append_offset (A B : List Nat) (i : Nat) :
    (A++B).take (A.length+i) = A++B.take i := by
  induction A with
  | nil =>
    change B.take (0+i) = B.take i
    rw [Nat.zero_add]
  | cons a A ih =>
    change (a::(A++B)).take ((A.length+1)+i) = a::(A++B.take i)
    rw [Nat.succ_add]
    exact congrArg (List.cons a) ih

private theorem getD_append_offset (A B : List Nat) (i : Nat) :
    (A++B).getD (A.length+i) 0 = B.getD i 0 := by
  induction A with
  | nil =>
    change B.getD (0+i) 0 = B.getD i 0
    rw [Nat.zero_add]
  | cons a A ih =>
    change (a::(A++B)).getD ((A.length+1)+i) 0 = B.getD i 0
    rw [Nat.succ_add]
    exact ih

private theorem getD_append_in_left (A B : List Nat) (i : Nat)
    (hi : i<A.length) :
    (A++B).getD i 0 = A.getD i 0 := by
  induction A generalizing i with
  | nil => simp at hi
  | cons a A ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change (A++B).getD i 0 = A.getD i 0
      exact ih i (by simp only [List.length_cons] at hi; omega)

private theorem getD_zero_of_head {A : List Nat} {x : Nat}
    (h : A.head? = some x) : A.getD 0 0 = x := by
  cases A with
  | nil => cases h
  | cons a A => exact Option.some.inj h

private theorem actual_epoch_lift {C : List Nat}
    (hB : Bounded C) (hflag : (compactRun 0 C 80).2 = true)
    (k i q : Nat) (hk : k<10) (hi : i≤8) :
    wordIter (8*k+i) (template 0 (q+1) (replaceCore 0 periodicDonor C)) =
      liftedCompactRow i q (place (k+1) i) (compactRun 0 C (8*k+i)).1 := by
  have h0 : Bounded (replaceCore 0 periodicDonor C) := by
    simpa [replaceCore] using hB
  have hc : ∀ t : Fin 80, coreTimeOK 0 t.val (coreOrbit 0 C t.val) :=
    fun t => ((compactRun_snd 0 C 80).mp hflag) t.val t.isLt
  have he := depth25OriginalEpoch (u:=0) (C:=C) (by omega) hflag h0 q k hk
  have hb := depth25OriginalBoundedEpoch (u:=0) (C:=C)
    (by omega) hflag h0 k (by omega)
  have hw := (run_aligned hb i hi).2.2 q
  have hr := compactGeometryOriginalRun (u:=0) (k:=k) (C:=C)
    (by omega) hk hc i hi
  rw [wordIter_add,he,hw,hr]
  simp only [liftedCompactRow,Nat.add_zero,compactRun_fst]

/-- At a deleting-width phase, an actual compact head differing from the
literal phase tile makes the copied-prefix boundary the first mismatch.
Both rows and the reference phase are original operators. -/
private theorem indexed_head_mismatch_depth25 {C : List Nat}
    (hB : Bounded C) (hC : C.length=50)
    (hflag : (compactRun 0 C 80).2=true)
    (k i q x y : Nat) (hk : k<10) (hi : i≤8)
    (hphase : (8*k+i)%4=1 ∨ (8*k+i)%4=2)
    (hhead : (compactRun 0 C (8*k+i)).1.head?=some x)
    (hdonor : (rp (tile (phaseIter 0 i)) 4).getD (place (k+1) i) 0=y)
    (hxy : x≠y) :
    let p := place (k+1) i
    let P := wordIter (8*k+i) (template 0 (q+1) (replaceCore 0 periodicDonor C))
    let R := wordIter i (template 0 (q+1) periodicDonor)
    let a := (phasePrefix i q p).length
    a=39+20*q+p ∧
      R=template (phaseIter 0 i) q (run periodicDonor i) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=x ∧ R.getD a 0=y ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=25 := by
  let p := place (k+1) i
  let D := (compactRun 0 C (8*k+i)).1
  let P := wordIter (8*k+i) (template 0 (q+1) (replaceCore 0 periodicDonor C))
  let R := wordIter i (template 0 (q+1) periodicDonor)
  let A := phasePrefix i q p
  let B := cap (phaseIter 0 i) ++ rp (tile (phaseIter 0 i)) q
  let T := rp (tile (phaseIter 0 i)) 4
  let S := (run periodicDonor i).drop ((run periodicDonor i).length-p) ++
    rp (tile (phaseIter 0 i)).reverse q ++ (cap (phaseIter 0 i)).reverse
  let V := run [] i ++ rp (tile (phaseIter 0 i)).reverse 4 ++
    rp (tile (phaseIter 0 i)).reverse q ++ (cap (phaseIter 0 i)).reverse
  change A.length=39+20*q+p ∧
    R=template (phaseIter 0 i) q (run periodicDonor i) ∧
    P.take A.length=R.take A.length ∧ A.length<P.length ∧ A.length<R.length ∧
    P.getD A.length 0=x ∧ R.getD A.length 0=y ∧
    P.getD A.length 0≠R.getD A.length 0 ∧ (P.length+1)/2-A.length=25
  have hp : p<80 := by
    dsimp only [p]
    unfold place offset
    omega
  have hTlen : T.length=80 := by
    simp only [T,length_rp,(phase_bounds (phaseIter 0 i)).2.1]
  have hTp : p≤T.length := by omega
  have hAlen : A.length=B.length+p := by
    change (B++T.take p).length=B.length+p
    rw [List.length_append,List.length_take,Nat.min_eq_left hTp]
  have hBlen : B.length=39+20*q := by
    simp only [B,List.length_append,length_rp,
      (phase_bounds (phaseIter 0 i)).1,(phase_bounds (phaseIter 0 i)).2.1]
  have h0 : Bounded (replaceCore 0 periodicDonor C) := by
    simpa [replaceCore] using hB
  have hg : P.take A.length=A ∧ P.length=2*A.length+D.length ∧
      (P.length+1)/2-A.length=(D.length+1)/2 := by
    simpa only [P,A,p,D,Nat.add_zero,compactRun_fst] using
      (compatible_epoch_geometry (u:=0) (C:=C)
        (by omega) hflag h0 k i q hk hi)
  have hcpos : 0<C.length := by omega
  have hDlen : D.length=49 := by
    change (compactRun 0 C (8*k+i)).1.length=49
    rw [compactRun_length_schedule 0 C hcpos,if_pos hphase,hC]
  have hf := periodicDonor_phase_factorization i hi
  have htake : (run periodicDonor i).take p=T.take p := by
    rw [hf]
    simp only [List.append_assoc]
    rw [List.take_append_of_le_length hTp]
  have hPsplit : P=A++(D++S) := by
    change wordIter (8*k+i)
      (template 0 (q+1) (replaceCore 0 periodicDonor C))=_
    rw [actual_epoch_lift hB hflag k i q hk hi]
    simp only [A,p,D,S,liftedCompactRow,phasePrefix,template,replaceCore,
      htake,List.append_assoc]
  have hbempty : Bounded ([] : List Nat) := by simp [Bounded]
  have hbdonor : Bounded periodicDonor := frame_bounded 4 hbempty
  have hRphase : R=template (phaseIter 0 i) q (run periodicDonor i) :=
    (run_aligned hbdonor i hi).2.2 q
  have hRsplit : R=B++(T++V) := by
    rw [hRphase,hf]
    simp only [template,B,T,V,List.append_assoc]
  have hRtake : R.take A.length=A := by
    rw [hRsplit,hAlen,take_append_offset]
    rw [List.take_append_of_le_length hTp]
  have hPv : P.getD A.length 0=x := by
    rw [hPsplit]
    calc
      (A++(D++S)).getD A.length 0=(D++S).getD 0 0 := by
        simpa only [Nat.add_zero] using (getD_append_offset A (D++S) 0)
      _=D.getD 0 0 := getD_append_in_left D S 0 (by omega)
      _=x := getD_zero_of_head hhead
  have hRv : R.getD A.length 0=y := by
    rw [hRsplit,hAlen,getD_append_offset,
      getD_append_in_left T V p (by omega)]
    exact hdonor
  have hRlen : R.length=B.length+(80+V.length) := by
    rw [hRsplit]
    simp only [List.length_append,hTlen]
  refine ⟨by omega,hRphase,hg.1.trans hRtake.symm,
    by omega,by omega,hPv,hRv,?_,?_⟩
  · rw [hPv,hRv]
    exact hxy
  · simpa only [hDlen] using hg.2.2

private theorem phase_one_cut_twenty_seven :
    (rp (tile (phaseIter 0 1)) 4).getD 27 0=8 := by
  decide +kernel

/-- The exact n50 time25 case. No additional clock, reference,
periodicity, symmetry, or future-row hypothesis is introduced. -/
theorem time25_head_six_depth25 {C : List Nat}
    (hB : Bounded C) (hC : C.length=50)
    (hflag : (compactRun 0 C 80).2=true)
    (hhead : (compactRun 0 C 25).1.head?=some 6) (q : Nat) :
    let P := wordIter 25 (template 0 (q+1) (replaceCore 0 periodicDonor C))
    let R := wordIter 1 (template 0 (q+1) periodicDonor)
    let a := 66+20*q
    R=template (phaseIter 0 1) q (run periodicDonor 1) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=6 ∧ R.getD a 0=8 ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=25 := by
  have hg := indexed_head_mismatch_depth25 hB hC hflag
    3 1 q 6 8 (by omega) (by omega) (by omega) hhead
    phase_one_cut_twenty_seven (by omega)
  dsimp only at hg ⊢
  have hp : place (3+1) 1=27 := by rfl
  simp only [hp] at hg
  have ha : (phasePrefix 1 q 27).length=66+20*q := by
    have hx := hg.1
    omega
  simpa only [ha] using hg.2


open Lean in
macro "depth25BlockRow" : term =>
  return mkIdent (mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.block_row)

open Lean in
macro "depth25BlockFlag" : term =>
  return mkIdent (mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.block_flag)

open Lean in
macro "depth25BlockLength" : term =>
  return mkIdent (mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.block_length)

open Lean in
macro "depth25SameBounds" : term =>
  return mkIdent (mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.same_row_bounds)

/-- Reanchor only at the SAME actual eighty-step row. Both the flag and
head hypothesis retain their absolute original times. The template parameter
q is quantified anew; no equality at an unchanged physical word length is
assumed when moving to another epoch. -/
theorem eighty_epoch_time25_head_six_depth25
    (C : List Nat) (hB : Bounded C) (hS : C.reverse=C)
    (hC : C.length=50) (j q : Nat)
    (hflag : (compactRun 0 C (80*j+80)).2=true)
    (hhead : (compactRun 0 C (80*j+25)).1.head?=some 6) :
    let E := (compactRun 0 C (80*j)).1
    let P := wordIter 25 (template 0 (q+1) (replaceCore 0 periodicDonor E))
    let R := wordIter 1 (template 0 (q+1) periodicDonor)
    let a := 66+20*q
    E.length=50 ∧
      R=template (phaseIter 0 1) q (run periodicDonor 1) ∧
      P.take a=R.take a ∧ a<P.length ∧ a<R.length ∧
      P.getD a 0=6 ∧ R.getD a 0=8 ∧ P.getD a 0≠R.getD a 0 ∧
      (P.length+1)/2-a=25 := by
  let E := (compactRun 0 C (80*j)).1
  have hb : Bounded E :=
    (depth25SameBounds 0 C hB hS (80*j)).1
  have hp : 0<C.length := by omega
  have hlen : E.length=50 :=
    (depth25BlockLength 0 C hp j).trans hC
  have hf : (compactRun 0 E 80).2=true :=
    depth25BlockFlag 0 j 80 C hflag
  have he : (compactRun 0 E 25).1 =
      (compactRun 0 C (80*j+25)).1 :=
    depth25BlockRow 0 j 25 C
  have hh : (compactRun 0 E 25).1.head?=some 6 := by
    rw [he]
    exact hhead
  exact ⟨hlen,time25_head_six_depth25 hb hlen hf hh q⟩

#print axioms time25_head_six_depth25
#print axioms eighty_epoch_time25_head_six_depth25
end Rec0Rotation.CompactDepth25Witness
