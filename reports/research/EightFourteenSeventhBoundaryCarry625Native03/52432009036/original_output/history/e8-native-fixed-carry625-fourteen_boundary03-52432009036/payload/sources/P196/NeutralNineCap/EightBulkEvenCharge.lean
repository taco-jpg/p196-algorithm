import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Alternating-charge synchronization on the SAME E8 physical return.
The accepted modulo-eleven window theorem is reused unchanged. On an even
frame its source-charge coefficient is zero. The actual low exit cancels
its exit-dependent pad, while the eight-cell bulk fixes the actual high
exit. The resulting charge constraint does not identify complete rows or
their carry-response classes and supplies no cap existence or exclusion.
-/
namespace NeutralNineCap.EightBulkEvenCharge

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing N76UniformCapAccounting
open Agent2Exterior PaperMod11
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkPrefixReturn

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingChargeRightFields" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkMass
    `NeutralNineCap.EightBulkMass.right_fields))
macro "existingChargePorts" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.port_facts))
macro "existingChargeEdge" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_edge))
macro "existingChargeWidth" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkPrefixReturn
    `NeutralNineCap.EightBulkPrefixReturn.periodic_width))
macro "existingChargeSchedule" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `P196.NeutralNineCap.EightBulkRotation
    `NeutralNineCap.EightBulkRotation.schedule_table))

/-- The full selected physical window has a charge determined by its
phase and source-length parity. Both exits are the actual normalizations
of the same source; no exterior bit is independently prescribed. -/
theorem right_even_window_charge (t : Nat) (R : List Nat)
    (hR : bounded R)
    (heven : (tableFrame (t%76)).highLeft0.length=1) :
    alternatingSum (frameWindow (rightFrameAt t) (word t++R)) % 11 =
      ((lowIn t:Int)-(highIn t:Int)+(highA t:Int)+
        paritySign (word t++R).length *
          (((tableFrame (t%76)).highIn:Int)+
            ((tableFrame (t%76)).lowHead0.headD 0:Int))) % 11 := by
  let f := tableFrame (t%76)
  let X := word t++R
  have hf : Shape f := table_shape (t%76) (Nat.mod_lt _ (by decide))
  have hF := existingChargeRightFields
    (show Fin 76 from ⟨t%76,Nat.mod_lt _ (by decide)⟩)
  change f.lowHead0=[f.lowHead0.headD 0] ∧
    f.lowHead1=[f.lowHead0.headD 0+1] ∧ f.highRight1=f.highRight0 at hF
  have hH : f.highLeft0.length=1 := heven
  have hright : f.highRight0=[] := by
    have hs := hf.highSum
    exact List.length_eq_zero_iff.mp (by omega)
  have hx : exitCarry X.reverse f.highIn=highIn t :=
    right_collar_high_exit t R f.highIn hR hf.highIn
  have hX : bounded X := by
    intro x hmem
    rcases List.mem_append.mp hmem with hword | htail
    · exact (existingChargePorts t).2.2.2.1 x hword
    · exact hR x htail
  have he : exitCarry X (lowIn t)≤1 :=
    exit_bound X (lowIn t) (low_in_le t) hX
  have hpad : (if exitCarry X (lowIn t)=0 then f.lowHead0 else f.lowHead1)=
      [f.lowHead0.headD 0+exitCarry X (lowIn t)] := by
    have hb : exitCarry X (lowIn t)=0 ∨ exitCarry X (lowIn t)=1 := by omega
    rcases hb with hb | hb
    · simpa only [hb,ite_true,Nat.add_zero] using hF.1
    · simpa only [hb,Nat.one_ne_zero,ite_false] using hF.2.1
  have hwin : frameWindow (rightFrameAt t) X =
      window X (lowIn t) f.highIn
        [f.lowHead0.headD 0+exitCarry X (lowIn t)] [highA t] [] := by
    change window X (lowIn t) f.highIn
      (if exitCarry X (lowIn t)=0 then f.lowHead0 else f.lowHead1)
      (if exitCarry X.reverse f.highIn=0 then
          List.replicate f.highLeft0.length (highA t)
        else List.replicate f.highLeft0.length (highA t))
      (if exitCarry X (lowIn t)=0 then f.highRight0 else f.highRight1)=_
    simp only [ite_self,hpad,hF.2.2,hright,hH,
      List.replicate_succ,List.replicate_zero]
  have hc := window_charge X
    [f.lowHead0.headD 0+exitCarry X (lowIn t)] [highA t] []
    (lowIn t) f.highIn (by rfl)
  rw [hx] at hc
  change alternatingSum (frameWindow (rightFrameAt t) X)%11 =
    ((lowIn t:Int)-(highIn t:Int)+(highA t:Int)+
      paritySign X.length*((f.highIn:Int)+(f.lowHead0.headD 0:Int)))%11
  rw [hwin]
  rcases paritySign_cases X.length with hs | hs <;>
    simp only [List.length_cons,List.length_nil,paritySign,alternatingSum,
      Int.ofNat_add,Int.sub_zero,hs,Int.one_mul,Int.neg_mul,Int.neg_neg,
      Int.mul_neg,Int.mul_one,Int.add_zero,Int.zero_add,Int.zero_mul,
      Int.mul_zero] at hc ⊢ <;> omega

private theorem charge_middle_cancel (P A B S : List Nat)
    (hlen : A.length=B.length)
    (h : alternatingSum (P++A++S)%11=alternatingSum (P++B++S)%11) :
    alternatingSum A%11=alternatingSum B%11 := by
  simp only [alternatingSum_append,List.length_append,hlen] at h
  rcases paritySign_cases P.length with hs | hs <;>
    simp only [hs,Int.one_mul,Int.neg_mul,Int.mul_one] at h <;> omega

private theorem equal_target_charge (t : Nat) (R S Z U : List Nat)
    (hR : R.length=S.length) (hZ : Z.length=U.length)
    (heven : (tableFrame (t%76)).highLeft0.length=1)
    (ha : Accept (rightFrameAt t) (word t++R) (word (t+1)++Z))
    (hb : Accept (rightFrameAt t) (word t++S) (word (t+1)++U)) :
    alternatingSum Z%11=alternatingSum U%11 := by
  have hRb : bounded R :=
    fun x hx => ha.1 x (List.mem_append_right (word t) hx)
  have hSb : bounded S :=
    fun x hx => hb.1 x (List.mem_append_right (word t) hx)
  have hca := right_even_window_charge t R hRb heven
  have hcb := right_even_window_charge t S hSb heven
  have hlen : (word t++R).length=(word t++S).length := by
    simp only [List.length_append,hR]
  rw [hlen] at hca
  have hc : alternatingSum (frameWindow (rightFrameAt t) (word t++R))%11=
      alternatingSum (frameWindow (rightFrameAt t) (word t++S))%11 :=
    hca.trans hcb.symm
  rw [ha.2.2.1,hb.2.2.1] at hc
  apply charge_middle_cancel
    ((rightFrameAt t).targetLeft++word (t+1)) Z U
    (rightFrameAt t).targetRight hZ
  simpa only [List.append_assoc] using hc

private theorem even_high_length (t : Nat) (ht : t%2=0) :
    (tableFrame (t%76)).highLeft0.length=1 := by
  have hs := existingChargeSchedule
    (show Fin 304 from ⟨t%304,Nat.mod_lt _ (by decide)⟩)
  have hL := hs.2.2.1
  change (tableFrame ((t%304)%76)).highLeft0.length=
    1-EightBulkRotation.phase (t%304)%2 at hL
  have h76 : (t%304)%76=t%76 := by omega
  have h2 : EightBulkRotation.phase (t%304)%2=0 := by
    unfold EightBulkRotation.phase
    omega
  rw [h76,h2] at hL
  simpa only [Nat.sub_zero] using hL

/-- In one full positive304*k return, the target charges after any even
phase agree across arbitrary whole-lap offsets. The original closing edge
and all independent cap rows remain part of the return hypothesis. -/
theorem returning_even_target_charge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t d : Nat) (ht : t%2=0) :
    alternatingSum (periodicRow (304*k) R (t+1))%11=
      alternatingSum (periodicRow (304*k) R (t+1+304*d))%11 := by
  have ha := existingChargeEdge k R hk h t
  have hb := existingChargeEdge k R hk h (t+304*d)
  have hc : (t+304*d)%304=t%304 := by omega
  have hn : (t+304*d+1)%304=(t+1)%304 := by omega
  have hf := existingEightCutFrameCongr (t+304*d) t hc
  have hw := existingEightCutWordCongr (t+304*d) t hc
  have hwn := existingEightCutWordCongr (t+304*d+1) (t+1) hn
  have hadd : t+304*d+1=t+1+304*d := by omega
  rw [hf,hw,hwn,hadd] at hb
  apply equal_target_charge t
    (periodicRow (304*k) R t)
    (periodicRow (304*k) R (t+304*d))
    (periodicRow (304*k) R (t+1))
    (periodicRow (304*k) R (t+1+304*d))
  · exact (existingChargeWidth k R hk h t).trans
      (existingChargeWidth k R hk h (t+304*d)).symm
  · exact (existingChargeWidth k R hk h (t+1)).trans
      (existingChargeWidth k R hk h (t+1+304*d)).symm
  · exact even_high_length t ht
  · exact ha
  · exact hb

/-- The original phase-one cap charge is the same in every lap.
This is an alternating-residue equality, not equality of words, actual
carry histories, omitted tails, or response-class profiles. -/
theorem phase_one_lap_charge (k : Nat) (R : Nat → List Nat)
    (hk : 0<k) (h : EightBulkMass.ReturningRightCaps (304*k) R) (d : Nat) :
    alternatingSum (periodicRow (304*k) R 1)%11=
      alternatingSum (periodicRow (304*k) R (1+304*d))%11 := by
  simpa only [Nat.zero_add] using
    returning_even_target_charge k R hk h 0 d (by rfl)

#print axioms right_even_window_charge
#print axioms returning_even_target_charge
#print axioms phase_one_lap_charge

end NeutralNineCap.EightBulkEvenCharge
