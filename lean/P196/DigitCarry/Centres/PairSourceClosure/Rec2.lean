import P196.DigitCarry.Centres.PairSourceClosure.Relaxation

/-! The finite rec2 arithmetic and its symbolic all-cut/all-width lift.
Only the48 spatial residues and the two initial half-length classes are
checked finitely; exact zero-charge periods extend them without a cap. -/

namespace PaperPairSourceClosure

open PaperCentreBoundaryFlux MovingCorridorFlux PaperBulkLinearCharges PaperAffineRuns

set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def background (t L H : Nat) : Int :=
  weightedWindow 10 (fun i=>rec2P t (i-11)) L H
def lastExterior (r : Nat) : Int := 2*exteriorSource 6 r+exteriorSource 7 r
def obstruction (L H : Nat) : Int :=
  (10:Int)^L*lastExterior (L-11)+(10:Int)^H-background 0 L H
def defect (P : List Nat) (L : Nat) : Int :=
  centreCharge 10 P L-background 0 L (halfLength P)

theorem defect_as_window (P : List Nat) (L : Nat) :
    defect P L=weightedWindow 10 (fun i=>coeffField P i-rec2P 0 (i-11)) L (halfLength P) := by
  change weightedWindow (10:Int) (coeffField P) L (halfLength P)-
      weightedWindow (10:Int) (fun i=>rec2P 0 (i-11)) L (halfLength P)=_
  simp only [weightedWindow,window,Int.mul_sub,sum_sub]
  omega

theorem background_run_zero (t L k : Nat) (hL : 11≤L) :
    Cong 99 (background t L (L+48*k)) 0 := by
  have hs:=weighted_window_shift (fun i=>rec2P t (i-11)) L 0 (48*k)
  simp only [Nat.zero_add] at hs
  rw [Nat.add_comm (48*k) L] at hs
  have he : weightedWindow 10 (fun j=>rec2P t (j+L-11)) 0 (48*k)=
      weightedWindow 10 (fun j=>rec2P t ((L-11)+j)) 0 (48*k) := by
    apply window_congr_on _ _ _ _ (by omega)
    intro j _ _
    dsimp only
    rw [show j+L-11=L-11+j by omega]
  change Cong 99 (weightedWindow 10 (fun i=>rec2P t (i-11)) L (L+48*k)) 0
  rw [hs,he]
  simpa only [Int.mul_zero] using (rec2_rotated_runs_zero t (L-11) k).mul_left ((10:Int)^L)

theorem background_upper_laps (t L H k : Nat) (hH : 11≤H) :
    Cong 99 (background t L (H+48*k)) (background t L H) := by
  have hs:=window_concat (fun i=>(10:Int)^i*rec2P t (i-11)) L H (H+48*k)
  have hh:=(Cong.refl 99 (background t L H)).add (background_run_zero t H k hH)
  simp only [Int.add_zero] at hh
  change Cong 99 (background t L H+background t H (H+48*k)) (background t L H) at hh
  rw [show background t L H+background t H (H+48*k)=background t L (H+48*k) from hs] at hh
  exact hh

theorem lastExterior_residue (r : Nat) : lastExterior (r%48)=lastExterior r := by
  simp only [lastExterior,exterior_source_residue]

private theorem local_source_balance_data : ∀ r : Nat,r<48 →
    (10*lastExterior (r+1)-lastExterior r+rec2P 0 r)%11=0 := by
  decide +kernel

theorem local_source_balance (r : Nat) :
    Cong 11 (10*lastExterior (r+1)-lastExterior r+rec2P 0 r) 0 := by
  apply (cong_iff_emod 11 _ _).mpr
  have hh:=local_source_balance_data (r%48) (Nat.mod_lt _ (by decide))
  have he : lastExterior (r%48+1)=lastExterior (r+1) := by
    calc
      lastExterior (r%48+1)=lastExterior ((r%48+1)%48):=(lastExterior_residue _).symm
      _=lastExterior ((r+1)%48):=by congr 1; omega
      _=lastExterior (r+1):=lastExterior_residue _
  simpa only [he,lastExterior_residue,rec2P,Nat.mod_mod] using hh

theorem obstruction_cut_step (L H : Nat) (hL : 11≤L) :
    Cong 11 (obstruction (L+1) H) (obstruction L H) := by
  have hidx : L+1-11=(L-11)+1 := by omega
  have he : obstruction (L+1) H-obstruction L H=
      (10:Int)^L*(10*lastExterior (L-11+1)-lastExterior (L-11)+rec2P 0 (L-11)) := by
    simp only [obstruction,background,weightedWindow,window,prefixSum_succ,Int.pow_succ,hidx,
      Int.mul_add,Int.mul_sub,Int.mul_assoc]
    omega
  have hh:=(local_source_balance (L-11)).mul_left ((10:Int)^L)
  rw [←he,Int.mul_zero] at hh
  simpa only [Cong,Int.sub_zero] using hh

theorem obstruction_cut_invariant (L H : Nat) (hL : 13≤L) :
    Cong 11 (obstruction L H) (obstruction 13 H) := by
  have hh : ∀ d,Cong 11 (obstruction (13+d) H) (obstruction 13 H) := by
    intro d
    induction d with
    | zero => exact Cong.refl 11 _
    | succ d ih =>
      have hs:=obstruction_cut_step (13+d) H (by omega)
      simpa only [Nat.add_assoc] using hs.trans ih
  have he : L=13+(L-13) := by omega
  rw [he]
  exact hh _

theorem obstruction_upper_laps (L H k : Nat) (hH : 11≤H) :
    Cong 11 (obstruction L (H+48*k)) (obstruction L H) := by
  have hp:=(decimal_periods_mod99 k).mul_left ((10:Int)^H)
  rw [←ten_power_add,Int.mul_one] at hp
  have hp11 : Cong 11 ((10:Int)^(H+48*k)) ((10:Int)^H) :=
    Int.dvd_trans (by decide : (11:Int)∣99) hp
  have hb11 : Cong 11 (background 0 L (H+48*k)) (background 0 L H) :=
    Int.dvd_trans (by decide : (11:Int)∣99) (background_upper_laps 0 L H k hH)
  exact ((Cong.refl 11 ((10:Int)^L*lastExterior (L-11))).add hp11).sub hb11

private theorem obstruction_seeds : ∀ e : Nat,e<2 → obstruction 13 (201+e)%11=8 := by
  decide +kernel

theorem rec2_obstruction_constant (L e r : Nat) (hL : 13≤L) (he : e<2) :
    Cong 11 (obstruction L (201+e+48*r)) 8 := by
  have hs : Cong 11 (obstruction 13 (201+e)) 8 :=
    (cong_iff_emod 11 _ _).mpr (obstruction_seeds e he)
  exact (obstruction_upper_laps L (201+e) r (by omega)).trans
    ((obstruction_cut_invariant L (201+e) hL).trans hs)

theorem defect_cut_independent (P : List Nat) (L K : Nat) (hLK : L≤K)
    (he : ∀ i,L≤i → i<K → coeffField P i=rec2P 0 (i-11)) :
    defect P L=defect P K := by
  have hh : weightedWindow 10 (coeffField P) L K=background 0 L K := by
    apply window_congr_on _ _ _ _ hLK
    intro i hiL hiK
    simp only
    rw [he i hiL hiK]
  have hp:=window_concat (fun i=>(10:Int)^i*coeffField P i) L K (halfLength P)
  have hb:=window_concat (fun i=>(10:Int)^i*rec2P 0 (i-11)) L K (halfLength P)
  change weightedWindow 10 (coeffField P) L K+centreCharge 10 P K=centreCharge 10 P L at hp
  change background 0 L K+background 0 K (halfLength P)=background 0 L (halfLength P) at hb
  unfold defect
  rw [hh] at hp
  omega

end PaperPairSourceClosure
