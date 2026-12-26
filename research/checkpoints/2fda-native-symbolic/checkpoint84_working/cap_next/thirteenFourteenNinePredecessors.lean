import P196.NeutralNineCap.EightBulkThirteenZeroDoubleZeroOpening
import P196.NeutralNineCap.EightBulkThirteenFourteenZeroNinePredecessors
import P196.NeutralNineCap.EightBulkClosingThirteenFourteenDescent
import P196.NeutralNineCap.EightBulkClosingSmallPairPredecessors
import P196.NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

/-! The genuine opening and closing prefixes eliminate the zero
alternative before the retained thirteen. The complete original
late-eight profile and its physical carry witnesses remain coupled. -/
namespace NeutralNineCap.EightBulkThirteenFourteenNinePredecessors
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76RootSuffixCarry.Root114Windows
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkSixElevenTenThreeFivesClosing

set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def RootProfile (R : Nat → List Nat) (Q : List Nat) : Prop :=
  EightBulkThirteenFourteenEightCarryProfile.RootProfile R Q ∧
    ∃ T : List Nat, Q=T++[9]

private theorem fourteen_inner (z c T d : Nat)
    (h : EightBulkClosingSmallPairPredecessors.InnerOptions z c T d 14 13) :
    T=7 ∧ d=0 ∧ (z=0 ∨ (z=9 ∧ c=1)) := by
  rcases h with h13|h0|h9|h14
  · exact ⟨h13.2.2.1,by omega,h13.2.2.2.2⟩
  · exact False.elim ((by decide : (13:Nat)≠18) h0.1)
  · exact False.elim ((by decide : (13:Nat)≠18) h9.1)
  · exact False.elim ((by decide : (13:Nat)≠18) h14.1)

private theorem original_double_zero_impossible
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R) (V : List Nat)
    (hroot : word 0++R 0=V++[0,0,13,14,14,13,6,11,10,5,5,5,1,4]) :
    False := by
  let P := V++[0,0,13,14]
  have hroot6 : word 0++R 0=(P++[14,13])++[6,11,10,5,5,5,1,4] := by
    simpa only [P,List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨W,L,_t,_ht,hWrow,hWone,hLrow,hLzero,hwindow,haligned,hlen⟩ :=
    returning_full_six_eleven_closing k R hk h (P++[14,13]) hroot6
  obtain ⟨hXb,hYb,_,_,_⟩ := existingOddTenActualClosingWindows k R hk h
  have hWb : bounded W := fun a ha => hXb a (by
    rw [hWrow]
    exact List.mem_append_left _ ha)
  have hLb : bounded L := fun a ha => hYb a (by
    rw [hLrow]
    exact List.mem_append_left _ ha)
  have hlen2 : W.length=P.length+2 := by
    simpa only [List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hlen
  have haligned2 : aligned L 0 1=([9]++P)++[14,13] := by
    simpa only [List.append_assoc] using haligned
  have hchoice : EightBulkClosingSmallPairPredecessors.TailChoice 14 13 :=
    Or.inl ⟨rfl,Or.inl rfl⟩
  have hclosing := EightBulkClosingSmallPairPredecessors.closing_small_pair_predecessors
    P W L 14 13 (highA 302) hchoice hWb hLb hlen2 hWone hLzero hwindow haligned2
  obtain ⟨Z,M,z,_w,A,_t2,_hW2,_hL2,hMwindow,hZlen,hZb,hMb,hA,_hwt,hopt⟩ := hclosing
  have hselect := fourteen_inner z (exitCarry Z 1) A (exitCarry M 0) hopt
  have hZlen2 : Z.length=V.length+4 := by
    simpa only [P,List.length_append,List.length_cons,List.length_nil,Nat.reduceAdd] using hZlen
  have hAfull : aligned M 0 0=([9]++V)++[0,0,13,14] := by
    simpa only [hselect.1,Nat.reduceDiv,P,List.append_assoc] using hA
  exact EightBulkClosingThirteenFourteenDescent.closing_double_zero_thirteen_fourteen_impossible
    Z M V z (highA 302) hZb hMb hZlen2 hMwindow hselect.2.1 hselect.2.2 hAfull

theorem returning_full_fourteen_fourteen_nine_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : word 0++R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window P 1 1 [(14+exitCarry P 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, P=Q++[13] ∧ RootProfile R Q := by
  obtain ⟨Q,hP,hprior⟩ :=
    EightBulkThirteenFourteenZeroNinePredecessors.returning_full_fourteen_fourteen_zero_nine_predecessor
      k R hk h P hroot hzero
  have hbase : EightBulkThirteenFourteenEightCarryProfile.RootProfile R Q := hprior.1
  have hcorrelated : EightBulkThirteenFourteenZeroLateProfile.CorrelatedProfile R Q :=
    hbase.1.1
  have hfullQ : word 0++R 0=Q++[13,14,14,13,6,11,10,5,5,5,1,4] := by
    simpa only [hP,List.append_assoc,List.cons_append,List.nil_append] using hroot
  obtain ⟨T,a,hQsplit,ha⟩ := hprior.2
  rcases ha with ha0|ha9
  · let X : Nat → List Nat := fun t => word t++R t
    let C : Nat → Nat := fun t => if t%2=0 then 1 else 0
    have hOpen : OpeningWindows X C (fun _ => 9) :=
      existingSevenTailOpeningWindows k R hk h
    have hQb : bounded Q := fun x hx => hOpen.source_bounded 0 (by decide) x (by
      rw [hfullQ]
      exact List.mem_append_left _ hx)
    have hTb : bounded T := fun x hx => hQb x (by
      rw [hQsplit]
      exact List.mem_append_left [a] hx)
    have hcT : exitCarry T 1≤1 := exit_bound T 1 (by decide) hTb
    obtain ⟨W,Y,N,_Q7,hWindow,hWzero,hAligned,hYzero,hNwindow,_hNcarry,
      _hrow1,_hrow2,hrow3,_hrow7,_hcarry7⟩ := hcorrelated.1
    obtain ⟨_N0,_Q70,_Q8,_P9,_P15,_P7,_P8,_V9,_c,
      _h30,_hc30,_h70,_hc70,_h80,_h90,_hc90,_hcrop,hprefix,
      _h150,_hc150,_hlate,_h9late,_hc,_hcb,_hQ7,_hQ8,_hcrop0,_hP9,_hcb9,_hcases⟩ :=
      hcorrelated.2
    obtain ⟨P5,_P6,_U7,_U8,_V90,_c0,_hc0,_hcb0,hrow5,hzero5,
      _h6,_h7,_hQ70,_hQ80,_hcrop00,_h9,_hP90⟩ := hprefix
    have hWindow0 : W=window (T++[0]) 1 1
        [3+exitCarry (T++[0]) 1] [9] [] := by
      simpa only [hQsplit,ha0] using hWindow
    obtain ⟨V,hTsplit⟩ :=
      EightBulkThirteenZeroDoubleZeroOpening.thirteen_zero_double_zero_opening
        X C (fun _ => 9) hOpen rfl T W Y N P5 hcT
        hWindow0 hWzero hAligned hYzero hNwindow hrow3 hrow5 hzero5
    have hroot00 : word 0++R 0=V++[0,0,13,14,14,13,6,11,10,5,5,5,1,4] := by
      simpa only [hQsplit,ha0,hTsplit,List.append_assoc,List.cons_append,List.nil_append] using hfullQ
    exact False.elim (original_double_zero_impossible k R hk h V hroot00)
  · exact ⟨Q,hP,hbase,T,by simpa only [ha9] using hQsplit⟩

theorem returning_cap_fourteen_fourteen_nine_predecessor
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (P : List Nat)
    (hroot : R 0=P++[14,14,13,6,11,10,5,5,5,1,4])
    (hzero : exitCarry (window (word 0++P) 1 1
      [(14+exitCarry (word 0++P) 1)%10] [9] []) 0=0) :
    ∃ Q : List Nat, word 0++P=Q++[13] ∧ RootProfile R Q := by
  exact returning_full_fourteen_fourteen_nine_predecessor k R hk h (word 0++P)
    (by simpa only [List.append_assoc] using congrArg (word 0++·) hroot) hzero

#print axioms returning_full_fourteen_fourteen_nine_predecessor
#print axioms returning_cap_fourteen_fourteen_nine_predecessor
end NeutralNineCap.EightBulkThirteenFourteenNinePredecessors
