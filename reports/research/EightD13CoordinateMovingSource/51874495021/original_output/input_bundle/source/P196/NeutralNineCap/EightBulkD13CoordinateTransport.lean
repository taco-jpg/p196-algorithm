import P196.NeutralNineCap.EightBulkLocalColumns
import P196.UniformTwoCap.Geometry
import P196.N76PhysicalBridge.Core

/-! Exact original-fixture readouts of one SAME E8 complete return.
The standard localEdge stores the actual complete E8 source and target rows.
Its coefficient and forward-carry observations are identified inside the cap,
after the accepted eight-cell carry reset. No MWEdge acceptance, Fields.Laws,
core-index inhabitant, First228, or hidden-row return is asserted.

Over three ORIGINAL 304*k periods, a fixed absolute column moves by 120*k
positions inside the returned cap. The endpoint theorem gives the exact
remaining spatial coefficient/forward-carry condition, not its existence.
All declarations in this new module are SOURCE ONLY and UNCOMPILED.
-/
namespace NeutralNineCap.EightBulkD13CoordinateTransport

open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingD13TransportPorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingD13TransportWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingD13TransportMiddle" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.middle_get))
macro "existingD13TransportAppend" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkLocalColumns
    `NeutralNineCap.EightBulkLocalColumns.append_get_right))

/-- Original moving-fixture DATA on the actual complete E8 rows.
The source is not replaced by a projected or reflected word.
There is deliberately no mwedgeOK claim for this data-valued map. -/
def originalEdge (k : Nat) (R : Nat → List Nat) (u : Nat) : MWEdge :=
  N76CycleLift.localEdge u (fullRow k R u) (fullRow k R (u+1))

/-- Cap-relative position of a fixed absolute D13 column. -/
def capIndex (u K : Nat) : Nat := K-displacement u-8

private theorem displacement_mono {u v : Nat} (h : u≤v) :
    displacement u≤displacement v := by
  unfold displacement
  omega

private theorem displacement_three_laps (t k : Nat) :
    displacement (t+3*(304*k))=displacement t+120*k := by
  unfold displacement
  omega

private theorem target_left_length (u : Nat) :
    (N76CycleLift.targetLeft u).length=
      displacement (u+1)-displacement u := by
  simp only [N76CycleLift.targetLeft,List.length_drop,
    N76CycleLift.targetBefore,List.length_append,LatticeBand.length_rp,
    N76UniformTwoCap.outer_length,N76UniformTwoCap.left_length,
    N76CycleLift.beforeLength]
  change 20*(1+displacement (u+1)/20-displacement u/20)+
      displacement (u+1)%20-(20+displacement u%20)=
    displacement (u+1)-displacement u
  have hm := displacement_mono (show u≤u+1 by omega)
  omega

private theorem displacement_increment_mod76 (u : Nat) :
    displacement (u%76+1)-displacement (u%76)=
      displacement (u+1)-displacement u := by
  have h0 : displacement u=displacement (u%76)+10*(u/76) := by
    unfold displacement
    omega
  have h1 : displacement (u+1)=displacement (u%76+1)+10*(u/76) := by
    unfold displacement
    omega
  rw [h0,h1]
  omega

/-- The actual E8 crop is the original absolute displacement increment.
This reuses frames_checked; no literal table is recomputed. -/
theorem right_crop_displacement (u : Nat) :
    (rightFrameAt u).targetLeft.length=
      displacement (u+1)-displacement u := by
  have hf := N76Construction.WidthFour.frames_checked
    (show Fin 76 from ⟨u%76,Nat.mod_lt _ (by omega)⟩)
  have hc : (tableFrame (u%76)).targetLeft.length=
      (N76CycleLift.targetLeft (u%76)).length := by
    unfold tableFrame
    rw [← hf] <;> rfl
  have hr : (rightFrameAt u).targetLeft.length=
      (tableFrame (u%76)).targetLeft.length := by
    simp only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
  rw [hr,hc,target_left_length]
  exact displacement_increment_mod76 u

private theorem take_middle_prefix (A B C : List Nat) (j : Nat)
    (hj : j≤B.length) :
    (A++B++C).take (A.length+j)=A++B.take j := by
  have hs : (A++B.take j).length=A.length+j := by
    simp only [List.length_append,List.length_take,Nat.min_eq_left hj]
  have he : A++B++C=(A++B.take j)++(B.drop j++C) := by
    calc
      A++B++C=A++(B.take j++B.drop j)++C := by
        rw [List.take_append_drop]
      _=(A++B.take j)++(B.drop j++C) := by
        simp only [List.append_assoc]
  rw [he,← hs,List.take_left]

private theorem original_low_prefix (u j : Nat) (Q Z : List Nat)
    (hj : j≤Q.length) :
    N76PhysicalBridge.lowCarry (N76CycleLift.localEdge u Q Z)
      ((pieces u).left.length+j)=exitCarry (Q.take j) (lowInlet u) := by
  change (norm 10 ((junction (pieces u) Q).take
    ((pieces u).left.length+j))
    (mwcU 10 (pieces u).B (pieces u).U)).2=_
  rw [junction,take_middle_prefix _ _ _ j hj,norm_append]
  change (norm 10 (Q.take j) (lowInlet u)).2=_
  rw [N76LiteralBridge.norm_eq]

private theorem complete_row_length (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (u : Nat) :
    (fullRow k R u).length=8+(R 0).length := by
  have hw : (EightBulkRotation.word u).length=8 :=
    (existingD13TransportPorts u).1
  have hr := existingD13TransportWidth k R hk h u
  simp only [fullRow,List.length_append,hw,hr]

private theorem prefix_reset (u : Nat) (R : List Nat) (r li : Nat)
    (hr : r≤R.length) (hli : li≤1) :
    exitCarry ((EightBulkRotation.word u++R).take (8+r)) li=
      exitCarry (R.take r) (lowIn u) := by
  have hw : (EightBulkRotation.word u).length=8 :=
    (existingD13TransportPorts u).1
  have ht := take_middle_prefix (EightBulkRotation.word u) R [] r hr
  simp only [List.append_nil,hw] at ht
  rw [ht,exit_append]
  have hp := (existingD13TransportPorts u).2.2.2.2.1
    (show Fin 2 from ⟨li,by omega⟩)
  exact congrArg (fun b => exitCarry (R.take r) b) hp.1

/-- Orientation and inlet are explicit: increasing absolute K increases the
cap index, and D13 lowCarry is the ACTUAL FORWARD cap scan. It is not the
omitted-tail reverse carry. The whole original return remains the premise. -/
theorem right_cap_readouts (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (u K : Nat) (hleft : displacement u+8≤K)
    (hright : K<displacement u+8+(R 0).length) :
    N76PhysicalBridge.coeff (originalEdge k R u) (K-N76UniformTwoCap.origin u)=
      (periodicRow (304*k) R u).getD (capIndex u K) 0 ∧
    N76PhysicalBridge.lowCarry (originalEdge k R u) (K-N76UniformTwoCap.origin u)=
      exitCarry ((periodicRow (304*k) R u).take (capIndex u K)) (lowIn u) ∧
    N76PhysicalBridge.coeff (originalEdge k R u) (K-N76UniformTwoCap.origin u)=
      cell (fullRow k R u) (K-displacement u) ∧
    N76PhysicalBridge.lowCarry (originalEdge k R u) (K-N76UniformTwoCap.origin u)=
      lowAt (fullRow k R u) (rightFrameAt u).lowIn (K-displacement u) := by
  let r := capIndex u K
  have hR := existingD13TransportWidth k R hk h u
  have hr : r<(periodicRow (304*k) R u).length := by
    dsimp only [r,capIndex]
    omega
  have hL := N76UniformTwoCap.origin_left u
  have hindex : K-N76UniformTwoCap.origin u=(pieces u).left.length+(8+r) := by
    dsimp only [r,capIndex]
    omega
  have hsource : 8+r<(fullRow k R u).length := by
    rw [complete_row_length k R hk h u]
    omega
  have hw : (EightBulkRotation.word u).length=8 :=
    (existingD13TransportPorts u).1
  have hcoeff : N76PhysicalBridge.coeff (originalEdge k R u)
      (K-N76UniformTwoCap.origin u)=
        (periodicRow (304*k) R u).getD r 0 := by
    rw [hindex]
    change (junction (pieces u) (fullRow k R u)).getD
      ((pieces u).left.length+(8+r)) 0=_
    rw [junction,existingD13TransportMiddle _ _ _ (8+r) hsource]
    change (EightBulkRotation.word u++periodicRow (304*k) R u).getD (8+r) 0=_
    rw [← hw,existingD13TransportAppend]
  have hlow : N76PhysicalBridge.lowCarry (originalEdge k R u)
      (K-N76UniformTwoCap.origin u)=
        exitCarry ((periodicRow (304*k) R u).take r) (lowIn u) := by
    rw [hindex]
    change N76PhysicalBridge.lowCarry
      (N76CycleLift.localEdge u (fullRow k R u) (fullRow k R (u+1)))
      ((pieces u).left.length+(8+r))=_
    rw [original_low_prefix u (8+r) _ _ (by omega)]
    exact prefix_reset u _ r (lowInlet u) (by omega) (lowInlet_le u)
  have hlocal : lowAt (fullRow k R u) (rightFrameAt u).lowIn
      (K-displacement u)=
        exitCarry ((periodicRow (304*k) R u).take r) (lowIn u) := by
    have hj : K-displacement u=8+r := by
      dsimp only [r,capIndex]
      omega
    rw [hj]
    change exitCarry ((EightBulkRotation.word u++periodicRow (304*k) R u).take (8+r))
      (lowIn u)=_
    exact prefix_reset u _ r (lowIn u) (by omega) (low_in_le u)
  have hlocalCoeff : cell (fullRow k R u) (K-displacement u)=
      (periodicRow (304*k) R u).getD r 0 := by
    have hj : K-displacement u=8+r := by
      dsimp only [r,capIndex]
      omega
    rw [hj]
    change (EightBulkRotation.word u++periodicRow (304*k) R u).getD (8+r) 0=_
    rw [← hw,existingD13TransportAppend]
  exact ⟨hcoeff,hlow,hcoeff.trans hlocalCoeff.symm,hlow.trans hlocal.symm⟩

private theorem moving_coordinate_sum (t n : Nat) (s : Nat → Nat)
    (hmove : ∀ i, i<n →
      s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i) :
    s n+displacement (t+n)=s 0+displacement t := by
  revert hmove
  induction n with
  | zero =>
    intro _hmove
    simp only [Nat.add_zero]
  | succ n ih =>
    intro hmove
    have hp := ih (fun i hi => hmove i (by omega))
    have hc := hmove n (by omega)
    rw [right_crop_displacement] at hc
    have hm := displacement_mono (show t+n≤t+n+1 by omega)
    have hn : t+(n+1)=t+n+1 := by omega
    rw [hn]
    omega

/-- A whole three-lap crop-following coordinate has exact120*k
 displacement. A strict-cap endpoint needs width at least120*k+1.
This restricts the proposed coordinate window. It gives no bound for
arbitrary physical returns without the coordinate hypotheses. -/
theorem crop_following_three_laps (t k : Nat) (s : Nat → Nat)
    (hmove : ∀ i, i<3*(304*k) →
      s (i+1)+(rightFrameAt (t+i)).targetLeft.length=s i) :
    s (3*(304*k))+120*k=s 0 ∧
    (∀ w : Nat, s 0<8+w → 8≤s (3*(304*k)) → 120*k+1≤w) := by
  have hs := moving_coordinate_sum t (3*(304*k)) s hmove
  rw [displacement_three_laps] at hs
  constructor
  · omega
  · intro w hstart hend
    omega

private theorem rows_three_laps (t k : Nat) (R : Nat → List Nat) :
    periodicRow (304*k) R (t+3*(304*k))=periodicRow (304*k) R t := by
  simp only [periodicRow,Nat.add_mod,Nat.mul_mod,Nat.mod_self,
    Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]

private theorem low_in_three_laps (t k : Nat) :
    lowIn (t+3*(304*k))=lowIn t := by
  have hm : (t+3*(304*k))%304=t%304 := by
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,
      Nat.mul_zero,Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  simp only [lowIn,shift,phase,hm]

/-- Exact endpoint normal form for the four readouts required by D13.
All intermediate rows and both endpoints lie in the SAME actual cap.
The required endpoint equalities reduce to a spatial120*k coefficient
return and a FORWARD prefix-carry return inside one actual cap row.
Neither spatial condition is concluded from temporal periodicity. -/
theorem three_lap_endpoint_iff (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t K : Nat)
    (hleft : displacement t+120*k+8≤K)
    (hright : K+2<displacement t+8+(R 0).length) :
    120*k+3≤(R 0).length ∧
    (∀ u, u≤3*(304*k) → ∀ d, d≤2 →
      displacement (t+u)+8≤K+d ∧
      K+d<displacement (t+u)+8+(R 0).length) ∧
    (∀ u, u<3*(304*k) →
      (K+2-displacement (t+(u+1)))+
        (rightFrameAt (t+u)).targetLeft.length=K+2-displacement (t+u)) ∧
    (∀ u, u≤3*(304*k) → ∀ d, d≤2 →
      N76PhysicalBridge.coeff (originalEdge k R (t+u))
          (K+d-N76UniformTwoCap.origin (t+u))=
        column k R t (fun i => K+2-displacement (t+i)) u (2-d) ∧
      N76PhysicalBridge.lowCarry (originalEdge k R (t+u))
          (K+d-N76UniformTwoCap.origin (t+u))=
        lowColumn k R t (fun i => K+2-displacement (t+i)) u (2-d)) ∧
    (((∀ d, d≤2 →
        N76PhysicalBridge.coeff (originalEdge k R (t+3*(304*k)))
          (K+d-N76UniformTwoCap.origin (t+3*(304*k)))=
        N76PhysicalBridge.coeff (originalEdge k R t)
          (K+d-N76UniformTwoCap.origin t)) ∧
      N76PhysicalBridge.lowCarry (originalEdge k R (t+3*(304*k)))
        (K-N76UniformTwoCap.origin (t+3*(304*k)))=
      N76PhysicalBridge.lowCarry (originalEdge k R t)
        (K-N76UniformTwoCap.origin t)) ↔
     ((∀ d, d≤2 →
        (periodicRow (304*k) R t).getD (capIndex t K-120*k+d) 0=
        (periodicRow (304*k) R t).getD (capIndex t K+d) 0) ∧
      exitCarry ((periodicRow (304*k) R t).take (capIndex t K-120*k)) (lowIn t)=
      exitCarry ((periodicRow (304*k) R t).take (capIndex t K)) (lowIn t))) := by
  have hdisp := displacement_three_laps t k
  have hmargin : ∀ u, u≤3*(304*k) → ∀ d, d≤2 →
      displacement (t+u)+8≤K+d ∧
      K+d<displacement (t+u)+8+(R 0).length := by
    intro u hu d hd
    have hlo := displacement_mono (show t≤t+u by omega)
    have hhi := displacement_mono (show t+u≤t+3*(304*k) by omega)
    constructor <;> omega
  have hfollow : ∀ u, u<3*(304*k) →
      (K+2-displacement (t+(u+1)))+
        (rightFrameAt (t+u)).targetLeft.length=K+2-displacement (t+u) := by
    intro u hu
    have hhi := (hmargin (u+1) (by omega) 2 (by omega)).1
    have hm := displacement_mono (show t+u≤t+(u+1) by omega)
    have hn : t+(u+1)=t+u+1 := by omega
    rw [right_crop_displacement]
    rw [hn] at hhi hm ⊢
    omega
  have hreadout : ∀ u, u≤3*(304*k) → ∀ d, d≤2 →
      N76PhysicalBridge.coeff (originalEdge k R (t+u))
          (K+d-N76UniformTwoCap.origin (t+u))=
        column k R t (fun i => K+2-displacement (t+i)) u (2-d) ∧
      N76PhysicalBridge.lowCarry (originalEdge k R (t+u))
          (K+d-N76UniformTwoCap.origin (t+u))=
        lowColumn k R t (fun i => K+2-displacement (t+i)) u (2-d) := by
    intro u hu d hd
    have hout := right_cap_readouts k R hk h (t+u) (K+d)
      (hmargin u hu d hd).1 (hmargin u hu d hd).2
    have hzero := (hmargin u hu 0 (by omega)).1
    have hi : K+2-displacement (t+u)-(2-d)=K+d-displacement (t+u) := by
      omega
    constructor
    · change N76PhysicalBridge.coeff (originalEdge k R (t+u))
        (K+d-N76UniformTwoCap.origin (t+u))=
          cell (fullRow k R (t+u)) (K+2-displacement (t+u)-(2-d))
      rw [hi]
      exact hout.2.2.1
    · change N76PhysicalBridge.lowCarry (originalEdge k R (t+u))
        (K+d-N76UniformTwoCap.origin (t+u))=
          lowAt (fullRow k R (t+u)) (rightFrameAt (t+u)).lowIn
            (K+2-displacement (t+u)-(2-d))
      rw [hi]
      exact hout.2.2.2
  have hc (d : Nat) (hd : d≤2) :
      N76PhysicalBridge.coeff (originalEdge k R (t+3*(304*k)))
        (K+d-N76UniformTwoCap.origin (t+3*(304*k)))=
          (periodicRow (304*k) R t).getD (capIndex t K-120*k+d) 0 ∧
      N76PhysicalBridge.coeff (originalEdge k R t)
        (K+d-N76UniformTwoCap.origin t)=
          (periodicRow (304*k) R t).getD (capIndex t K+d) 0 := by
    have hlast := right_cap_readouts k R hk h (t+3*(304*k)) (K+d)
      (hmargin (3*(304*k)) (by omega) d hd).1
      (hmargin (3*(304*k)) (by omega) d hd).2
    have hfirst := right_cap_readouts k R hk h t (K+d)
      (by omega) (by omega)
    have hi0 : capIndex t (K+d)=capIndex t K+d := by
      unfold capIndex
      omega
    have hin : capIndex (t+3*(304*k)) (K+d)=capIndex t K-120*k+d := by
      unfold capIndex
      omega
    refine ⟨?_,?_⟩
    · simpa only [rows_three_laps,hin] using hlast.1
    · simpa only [hi0] using hfirst.1
  have hl :
      N76PhysicalBridge.lowCarry (originalEdge k R (t+3*(304*k)))
        (K-N76UniformTwoCap.origin (t+3*(304*k)))=
          exitCarry ((periodicRow (304*k) R t).take (capIndex t K-120*k)) (lowIn t) ∧
      N76PhysicalBridge.lowCarry (originalEdge k R t)
        (K-N76UniformTwoCap.origin t)=
          exitCarry ((periodicRow (304*k) R t).take (capIndex t K)) (lowIn t) := by
    have hlast := right_cap_readouts k R hk h (t+3*(304*k)) K (by omega) (by omega)
    have hfirst := right_cap_readouts k R hk h t K (by omega) (by omega)
    have hin : capIndex (t+3*(304*k)) K=capIndex t K-120*k := by
      unfold capIndex
      omega
    refine ⟨?_,hfirst.2.1⟩
    simpa only [rows_three_laps,hin,low_in_three_laps] using hlast.2.1
  refine ⟨by omega,hmargin,hfollow,hreadout,?_⟩
  constructor
  · rintro ⟨hcoeff,hlow⟩
    constructor
    · intro d hd
      rw [← (hc d hd).1,← (hc d hd).2]
      exact hcoeff d hd
    · rw [← hl.1,← hl.2]
      exact hlow
  · rintro ⟨hcoeff,hlow⟩
    constructor
    · intro d hd
      rw [(hc d hd).1,(hc d hd).2]
      exact hcoeff d hd
    · rw [hl.1,hl.2]
      exact hlow

#print axioms right_crop_displacement
#print axioms right_cap_readouts
#print axioms crop_following_three_laps
#print axioms three_lap_endpoint_iff
end NeutralNineCap.EightBulkD13CoordinateTransport
