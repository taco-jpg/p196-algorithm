import P196.NeutralNineCap.EightBulkFifteenThirteenNinePredecessor
import P196.NeutralNineCap.EightBulkNineFifteenThirteenOpeningObstruction
import P196.UniformCapGluing.Core

/-! Full original-return exclusion of the correlated(15,13) pair.
The proof retains the genuine preceding9 and all same-row prefix carries. -/
namespace NeutralNineCap.EightBulkFifteenThirteenExclusion
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFifteenThirteenTwoSmallCarry

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private theorem last_cell_eq (P Q : List Nat) (a b : Nat)
    (h : P++[a]=Q++[b]) : a=b := by
  have hh := congrArg (fun L : List Nat => L.getLastD 0) h
  simpa only [List.getLastD_concat] using hh

private theorem time_bounds (k t : Nat) (hk : 0<k) (ht : t<27) :
    t<304*k ∧ t+1<304*k := by omega

private theorem actual_edge27 (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (t : Nat) (ht : t<27) :
    Accept (rightFrameAt t) (word t++R t) (word (t+1)++R (t+1)) := by
  have hb := time_bounds k t hk ht
  have he := h t hb.1
  have hm : (t+1)%(304*k)=t+1 := Nat.mod_eq_of_lt hb.2
  simpa only [hm,existingEightTailWordNext] using he

private theorem full_nine_window (P : List Nat) (hc : exitCarry P 1=0) :
    window (P++[9,15,13,6,11,10,5,5,5,1,4]) 1 1
      [exitCarry (P++[9,15,13,6,11,10,5,5,5,1,4]) 1] [9] [] =
      window P 1 1 [9] [9] []++[5,10,10,8,3,6,10,10,6,5,5] := by
  have hx : exitCarry (P++[9,15,13,6,11,10,5,5,5,1,4]) 1=0 := by
    simp [exit_append,hc,exitCarry]
  have hlo : digits (P++[9,15,13,6,11,10,5,5,5,1,4]) 1=
      digits P 1++[9,5,4,7,1,1,6,5,5,1,4] := by
    simp [digits_append,hc,digits]
  have hhi : (digits (P++[9,15,13,6,11,10,5,5,5,1,4]).reverse 1).reverse=
      (digits P.reverse 1).reverse++[0,6,3,7,2,0,5,5,5,1,5] := by
    simp [List.reverse_append,digits_append,exitCarry,digits]
  have hz := N76UniformCapGluing.zip_uniform_join
    (digits P 1++[9]) ([9]++(digits P.reverse 1).reverse)
    [5,4,7,1,1,6,5,5,1,4,0] [0,6,3,7,2,0,5,5,5,1,5] 0 0
    (by simp [digits_length,Nat.add_comm])
  have hz' : List.zipWith (·+·)
      (digits P 1++[9,5,4,7,1,1,6,5,5,1,4,0])
      ([9]++((digits P.reverse 1).reverse++[0,6,3,7,2,0,5,5,5,1,5])) =
      window P 1 1 [9] [9] []++[5,10,10,8,3,6,10,10,6,5,5] := by
    simpa [window,List.append_assoc] using hz
  simpa only [window,hx,hlo,hhi,List.append_nil,
    List.append_assoc,List.cons_append,List.nil_append] using hz'

private theorem four_carries (c4 c5 c6 c7 : Nat)
    (h : EightBulkPhaseThreeTwoSmallFivePredecessor.CarryOptions 4 c4 c5 c6 c7) :
    c4=0 ∧ c5=0 ∧ c6=1 ∧ c7=1 := by
  rcases h with h3|h4|h6
  · exact False.elim ((by decide : (4:Nat)≠3) h3.1)
  · exact h4.2
  · exact False.elim ((by decide : (4:Nat)≠6) h6.1)


theorem returning_full_fifteen_thirteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[15,13,6,11,10,5,5,5,1,4]) : False := by
  obtain ⟨Q,hPQ9,hQb,hQzero,_hPzero⟩ :=
    EightBulkFifteenThirteenNinePredecessor.returning_full_fifteen_thirteen_nine_predecessor
      k R hk h P hroot
  obtain ⟨V,U1,_U2,T,Q5,Q7,Q8,P9,p,c,hPV,_hVb,_hp,_hPzero',_hp9,_hc,
    hX1,hc1,_hX2,hX3,hTone,_hp0,_h5old,_hc5old,h7old,_hc7old,_hcrop,_h8old,_h9old,hprofile⟩ :=
    EightBulkFifteenThirteenFiveProfile.returning_full_fifteen_thirteen_five_profile
      k R hk h P hroot
  have hpnine : p=9 :=
    (last_cell_eq Q V 9 p (hPQ9.symm.trans hPV)).symm
  rw [hpnine] at hX1
  change word 1++R 1=U1++[5,10,10,8,3,6,10,10,6,5] at hX1
  let X : Nat → List Nat := fun t => word t++R t
  let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
  have hW : OpeningWindows X C (fun _ => 9) :=
    existingSevenTailOpeningWindows k R hk h
  have hroot9 : X 0=Q++[9,15,13,6,11,10,5,5,5,1,4] := by
    simpa only [X,hPQ9,List.append_assoc,List.cons_append,List.nil_append] using hroot
  let U := window Q 1 1 [9] [9] []
  have hrow1U : X 1=U++[5,10,10,8,3,6,10,10,6,5] := by
    have hw := hW.window0
    change window (X 0) 1 1 [exitCarry (X 0) 1] [9] []=X 1++[5] at hw
    rw [hroot9,full_nine_window Q hQzero] at hw
    have hh : (U++[5,10,10,8,3,6,10,10,6,5])++[5]=X 1++[5] := by
      simpa only [U,List.append_assoc,List.cons_append,List.nil_append] using hw
    exact (List.append_cancel_right hh).symm
  have hU1 : U1=U := List.append_cancel_right (hX1.symm.trans hrow1U)
  have hUb : bounded U := fun x hx => hW.source_bounded 1 (by decide) x (by
    rw [hrow1U]
    exact List.mem_append_left [5,10,10,8,3,6,10,10,6,5] hx)
  have hUone : exitCarry U 0=1 :=
    EightBulkNineFifteenThirteenOpeningObstruction.zero_prefix_nine_window_exit_one
      Q hQb hQzero hUb
  have hcone : c=1 := hc1.symm.trans (by simpa only [hU1] using hUone)
  rw [hpnine,hcone] at hX3 hprofile
  change X 3=T++[4,2,9,14,10,5,2,5,5] at hX3
  change EightBulkPhaseThreeTwoSmallFivePredecessor.CorrelatedProfile
    X C Q5 Q7 Q8 P9 4 (lowInAt 0 7) at hprofile
  obtain ⟨P4,P5,P6,P7,_W8,_W9,h4,h5,_hQ5,h6,hQ7,_hQ8,_hP9,hoptions⟩ := hprofile
  obtain ⟨hc4,hc5,hc6,hc7⟩ :=
    four_carries (exitCarry P4 (C 4)) (exitCarry P5 (C 5))
      (exitCarry P6 (C 6)) (exitCarry P7 (lowInAt 0 7)) hoptions
  change X 4=P4++[9,5,9,9,1,11,4,10,10] at h4
  rw [hc4] at h5
  change X 5=P5++[14,14,18,10,3,6,5,2] at h5
  rw [hc4,hc5] at h6
  change X 6=P6++[9,10,18,1,7,12,10,4] at h6
  rw [hc4,hc5,hc6] at hQ7
  change Q7=P7++[1] at hQ7
  have h7 : X 7=P7++[1,10,10,8,10,4,5] := by
    simpa only [X,hQ7,List.append_assoc,List.cons_append,List.nil_append] using h7old
  have hb7 : bounded (X 7) := (actual_edge27 k R hk h 7 (by decide)).1
  exact EightBulkNineFifteenThirteenOpeningObstruction.phase3_four_correlated_carries_impossible
    X C (fun _ => 9) hW T P4 P5 P6 P7 (lowInAt 0 7) rfl
    (lowInAt_le 0 7) hb7 hX3 hTone h4 hc4 h5 hc5 h6 hc6 h7 hc7

theorem returning_cap_fifteen_thirteen_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[15,13,6,11,10,5,5,5,1,4]) : False := by
  have hfull : word 0++R 0=(word 0++P)++[15,13,6,11,10,5,5,5,1,4] := by
    rw [hroot,List.append_assoc]
  exact returning_full_fifteen_thirteen_impossible k R hk h (word 0++P) hfull

#print axioms returning_full_fifteen_thirteen_impossible
#print axioms returning_cap_fifteen_thirteen_impossible
end NeutralNineCap.EightBulkFifteenThirteenExclusion
