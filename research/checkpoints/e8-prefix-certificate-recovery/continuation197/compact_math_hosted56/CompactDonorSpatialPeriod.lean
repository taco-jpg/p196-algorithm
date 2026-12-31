import CompactDonorColumn
import CompactDonorGeometry
import Lean.PrivateName

/-! The original donor closes after twenty spatial columns. Both carries
and the SAME normalized delay digit are retained. The period statement is
bounded to the supplied four-tile region; it is not an all-cut assertion.
No donor table or accepted normalization proof is re-evaluated. -/
namespace Rec0Rotation.CompactDonorSpatialPeriod
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial
open Rec0Rotation.CompactDonorColumn Rec0Rotation.CompactDonorGeometry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "donorPeriodOriginalBounded" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorColumn
    `Rec0Rotation.CompactDonorColumn.donor_bounded))
macro "donorPeriodOriginalSymmetric" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorColumn
    `Rec0Rotation.CompactDonorColumn.donor_symmetric))

private theorem entering_left (c : Nat) (A B : List Nat) (p : Nat)
    (hp : p ≤ A.length) :
    entering c (A ++ B) p = entering c A p := by
  simp only [entering,List.take_append_of_le_length hp]

private theorem entering_right (c : Nat) (A B : List Nat) (p : Nat) :
    entering c (A ++ B) (A.length+p) =
      entering (norm 10 A c).2 B p := by
  simp only [entering,List.take_append,norm_append]

private theorem entering_four_period (W : List Nat) (c p : Nat)
    (hw : W.length=20) (hc : (norm 10 W c).2=c) (hp : p≤60) :
    entering c (rp W 4) (p+20) = entering c (rp W 4) p := by
  have hlen : (rp W 3).length=60 := by simp only [length_rp,hw]
  have hi : p+20=W.length+p := by rw [hw]; omega
  calc
    entering c (rp W 4) (p+20)
        = entering c (W ++ rp W 3) (W.length+p) := by
          change entering c (W ++ rp W 3) (p+20) = _
          rw [hi]
    _ = entering (norm 10 W c).2 (rp W 3) p := entering_right c W (rp W 3) p
    _ = entering c (rp W 3) p := by rw [hc]
    _ = entering c (rp W 4) p := by
      rw [rp_succ' W 3]
      exact (entering_left c (rp W 3) W p (by rw [hlen]; omega)).symm

private theorem digit_four (W : List Nat) (p : Nat)
    (hw : W.length=20) (hp : p<80) :
    digitAt (rp W 4) p = digitAt W (p%20) := by
  have hne : W≠[] := by
    intro he
    rw [he] at hw
    simp only [List.length_nil] at hw
    omega
  have hlen : (rp W 4).length=80 := by simp only [length_rp,hw]
  have hp4 : p<(rp W 4).length := by rw [hlen]; omega
  have hp20 : p%20<W.length := by rw [hw]; omega
  rw [digitAt_at hp4,digitAt_at hp20]
  simpa only [hw] using (getElem_rp W hne 4 p hp4)

private theorem digit_four_period (W : List Nat) (p : Nat)
    (hw : W.length=20) (hp : p<60) :
    digitAt (rp W 4) (p+20) = digitAt (rp W 4) p := by
  rw [digit_four W (p+20) hw (by omega),digit_four W p hw (by omega)]
  congr 1
  omega

private theorem digit_after (A B : List Nat) (p : Nat) :
    digitAt (A ++ B) (A.length+p) = digitAt B p := by
  simp only [digitAt,List.getElem?_append_right (show A.length≤A.length+p by omega),
    Nat.add_sub_cancel_left]

private theorem donor_record_period (i p : Nat) (hi : i≤8)
    (hp0 : 20≤p) (hp1 : p<60) :
    record i (p+20) (run periodicDonor i) =
      record i p (run periodicDonor i) := by
  let s := phaseIter 0 i
  let W := tile s
  let Y := run [] i
  let c := lowCarry s
  let h := highCarry s
  let L := rp W 4
  let R := rp W.reverse 4
  let DL := rp (lowTile s) 4
  let DY := (norm 10 Y c).1
  let DR := rp (highTile s) 4
  have hw : W.length=20 := (phase_bounds s).2.1
  have hwr : W.reverse.length=20 := by simp only [List.length_reverse,hw]
  have hl : L.length=80 := by simp only [L,length_rp,hw]
  have hr : R.length=80 := by simp only [R,length_rp,hwr]
  have hlow : (lowTile s).length=20 := by
    simp only [lowTile,norm_length,(phase_bounds s).2.1]
  have hhigh : (highTile s).length=20 := by
    simp only [highTile,norm_length,List.length_reverse,(phase_bounds s).2.1]
  have hdl : DL.length=80 := by simp only [DL,length_rp,hlow]
  have hdr : DR.length=80 := by simp only [DR,length_rp,hhigh]
  have hdy : DY.length=Y.length := norm_length 10 Y c
  have hc : (norm 10 W c).2=c := (finite_phase_identities s).2.2.2.1
  have hh : (norm 10 W.reverse h).2=h :=
    (finite_phase_identities s).2.2.2.2.2.2.1
  have hb : Bounded ([] : List Nat) := by simp [Bounded]
  have hy : (norm 10 Y c).2=h := (run_aligned hb i hi).1
  have hnl : norm 10 L c=(DL,c) := norm_rp_fix hc 4
  have hnr : norm 10 R h=(DR,h) := norm_rp_fix hh 4
  have hx : run periodicDonor i=L ++ Y ++ R :=
    periodicDonor_phase_factorization i hi
  have hnleft : (norm 10 (L ++ Y) c).2=h := by
    simp only [norm_append,hnl,hy]
  have hn : norm 10 (run periodicDonor i) c=(DL ++ DY ++ DR,h) := by
    rw [hx]
    simp only [norm_append,hnl,hy,hnr,DY]
  have hlo :
      entering c (run periodicDonor i) (p+20) =
        entering c (run periodicDonor i) p := by
    rw [hx]
    simp only [List.append_assoc]
    rw [entering_left c L (Y ++ R) (p+20) (by rw [hl]; omega),
      entering_left c L (Y ++ R) p (by rw [hl]; omega)]
    exact entering_four_period W c p hw hc (by omega)
  have hx1 :
      (run periodicDonor i).length-(p+20)=(L ++ Y).length+(60-p) := by
    rw [hx]
    simp only [List.length_append,hl,hr]
    omega
  have hx0 :
      (run periodicDonor i).length-p=(L ++ Y).length+(80-p) := by
    rw [hx]
    simp only [List.length_append,hl,hr]
    omega
  have hadd : 80-p=(60-p)+20 := by omega
  have hhi :
      entering c (run periodicDonor i) ((run periodicDonor i).length-(p+20)) =
        entering c (run periodicDonor i) ((run periodicDonor i).length-p) := by
    rw [hx1,hx0,hx,entering_right c (L ++ Y) R (60-p),
      entering_right c (L ++ Y) R (80-p),hnleft,hadd]
    exact (entering_four_period W.reverse h (60-p) hwr hh (by omega)).symm
  have hdlo :
      digitAt (norm 10 (run periodicDonor i) c).1 (p+20) =
        digitAt (norm 10 (run periodicDonor i) c).1 p := by
    rw [hn]
    change digitAt (DL ++ DY ++ DR) (p+20)=digitAt (DL ++ DY ++ DR) p
    simp only [List.append_assoc]
    rw [digitAt_append (show p+20<DL.length by rw [hdl]; omega) (DY ++ DR),
      digitAt_append (show p<DL.length by rw [hdl]; omega) (DY ++ DR)]
    exact digit_four_period (lowTile s) p hlow hp1
  have hd1 :
      (DL ++ DY ++ DR).length-(p+20)=(DL ++ DY).length+(60-p) := by
    simp only [List.length_append,hdl,hdr,hdy]
    omega
  have hd0 :
      (DL ++ DY ++ DR).length-p=(DL ++ DY).length+(80-p) := by
    simp only [List.length_append,hdl,hdr,hdy]
    omega
  have hdhi :
      digitAt (norm 10 (run periodicDonor i) c).1
          ((norm 10 (run periodicDonor i) c).1.length-(p+20)) =
        digitAt (norm 10 (run periodicDonor i) c).1
          ((norm 10 (run periodicDonor i) c).1.length-p) := by
    rw [hn]
    change digitAt (DL ++ DY ++ DR) ((DL ++ DY ++ DR).length-(p+20)) =
      digitAt (DL ++ DY ++ DR) ((DL ++ DY ++ DR).length-p)
    rw [hd1,hd0,digit_after,digit_after,hadd]
    exact (digit_four_period (highTile s) (60-p) hhigh (by omega)).symm
  have hlag :
      lag i (norm 10 (run periodicDonor i) c).1 (p+20) =
        lag i (norm 10 (run periodicDonor i) c).1 p := by
    unfold lag
    split
    · split
      · exact hdlo
      · exact hdhi
    · rfl
  simpa only [record,Port.mk.injEq] using
    (And.intro hlo (And.intro hhi hlag))

/-- Full original port equality across one spatial tile, throughout the
specified four-tile region. Both normalized carries and lag are compared. -/
theorem donor_profile_add_twenty (u : Nat) (hu : u≤19) :
    donorProfile (u+20)=donorProfile u := by
  funext t
  change record (t.val%8) (place (t.val/8+1) (t.val%8)+(u+20))
      (run periodicDonor (t.val%8)) =
    record (t.val%8) (place (t.val/8+1) (t.val%8)+u)
      (run periodicDonor (t.val%8))
  have hp0 : 20≤place (t.val/8+1) (t.val%8)+u := by unfold place; omega
  have hp1 : place (t.val/8+1) (t.val%8)+u<60 := by
    unfold place offset
    omega
  simpa only [Nat.add_assoc] using
    donor_record_period (t.val%8) (place (t.val/8+1) (t.val%8)+u)
      (by omega) hp0 hp1

private theorem donor_digit_lattice (i p : Nat) (hi : i≤8) (hp : p<80) :
    digitAt (run periodicDonor i) p =
      digitAt (tile (phaseIter 0 i)) (p%20) := by
  have hlen : (rp (tile (phaseIter 0 i)) 4).length=80 := by
    simp only [length_rp,(phase_bounds (phaseIter 0 i)).2.1]
  have hx := periodicDonor_phase_factorization i hi
  calc
    digitAt (run periodicDonor i) p
        = digitAt (rp (tile (phaseIter 0 i)) 4) p := by
          rw [hx]
          simpa only [List.append_assoc] using
            (digitAt_append (show p<(rp (tile (phaseIter 0 i)) 4).length by
              rw [hlen]; omega)
              (run [] i ++ rp (tile (phaseIter 0 i)).reverse 4))
    _ = digitAt (tile (phaseIter 0 i)) (p%20) :=
      digit_four (tile (phaseIter 0 i)) p (phase_bounds (phaseIter 0 i)).2.1 hp

private theorem last_column_seam (j : Nat) :
    digitAt (run periodicDonor 8) (place (j+1) 8+19) =
      digitAt (run periodicDonor 0) (place (j+2) 0+19) := by
  have hp8 : place (j+1) 8+19<80 := by unfold place offset; omega
  have hp0 : place (j+2) 0+19<80 := by unfold place offset; omega
  have hs : phaseIter (0 : Fin 8) 8=0 :=
    phaseIter_period (0 : Fin 8) 8 ⟨1,rfl⟩
  rw [donor_digit_lattice 8 _ (by omega) hp8,
    donor_digit_lattice 0 _ (by omega) hp0,hs]
  change digitAt (tile 0) ((place (j+1) 8+19)%20) =
    digitAt (tile 0) ((place (j+2) 0+19)%20)
  congr 1
  unfold place offset
  omega

private theorem next_last_column (t : Time) :
    donorColumn 19 (tick t) =
      digitAt (run periodicDonor (t.val%8+1))
        (place (t.val/8+1) (t.val%8+1)+19) := by
  simp only [donorColumn,tick]
  by_cases he : t.val=239
  · rw [he]
    change digitAt (run periodicDonor 0) (place 1 0+19) =
      digitAt (run periodicDonor 8) (place 30 8+19)
    have hp : place 31 0=place 1 0 := by unfold place offset; omega
    simpa only [hp] using (last_column_seam 29).symm
  rw [Nat.mod_eq_of_lt (show t.val+1<240 by omega)]
  by_cases hi : t.val%8=7
  · rw [show (t.val+1)/8=t.val/8+1 by omega,
      show (t.val+1)%8=0 by omega,hi,show (7 : Nat)+1=8 from rfl]
    exact (last_column_seam (t.val/8)).symm
  · rw [show (t.val+1)/8=t.val/8 by omega,
      show (t.val+1)%8=t.val%8+1 by omega]

/-- The actual closing column uses the original time239 to time0 seam.
No extension of the previous finite exterior-match premise is assumed. -/
theorem donor_last_column_link :
    Link (donorProfile 19) (donorColumn 19) (donorProfile 20) := by
  intro t
  rw [next_last_column t,place_step,
    show place (t.val/8+1) (t.val%8)+moveAt (t.val%8)+19 =
      place (t.val/8+1) (t.val%8)+19+moveAt (t.val%8) by omega]
  have hb := (run_aligned donorPeriodOriginalBounded (t.val%8) (by omega)).2.1
  have hs := run_reverse donorPeriodOriginalSymmetric (t.val%8)
  have hp : place (t.val/8+1) (t.val%8)+19+1<
      (run periodicDonor (t.val%8)).length := by
    rw [run_length,periodicDonor,frame_length]
    unfold place offset
    simp only [List.length_nil]
    omega
  exact column_step t.val (t.val%8)
    (place (t.val/8+1) (t.val%8)+19) rfl hb hs
    (by unfold place; omega) hp

/-- Twenty SAME original columns form a spatial ring of complete donor
profiles. This supplies a periodic background, not a finite terminal cap. -/
theorem donor_twenty_ring_links (u : Fin 20) :
    Link (donorProfile u.val) (donorColumn u.val)
      (donorProfile ((u.val+1)%20)) := by
  by_cases hu : u.val=19
  · have hperiod : donorProfile 20=donorProfile 0 := by
      simpa only [Nat.zero_add] using donor_profile_add_twenty 0 (by omega)
    rw [hu]
    change Link (donorProfile 19) (donorColumn 19) (donorProfile 0)
    rw [← hperiod]
    exact donor_last_column_link
  · have hmod : (u.val+1)%20=u.val+1 := Nat.mod_eq_of_lt (by omega)
    rw [hmod]
    exact donor_column_link u.val (by omega)

#print axioms donor_profile_add_twenty
#print axioms donor_last_column_link
#print axioms donor_twenty_ring_links
end Rec0Rotation.CompactDonorSpatialPeriod
