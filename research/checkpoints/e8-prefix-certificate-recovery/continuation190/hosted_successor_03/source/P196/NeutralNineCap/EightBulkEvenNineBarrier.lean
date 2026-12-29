import P196.NeutralNineCap.EightBulkSixteenNinePropagation
import P196.NeutralNineCap.EightBulkTwelveNineExclusion

/-! Uniform actual even-edge nine propagation, retaining the target crop.
The accepted phase16/18 scalar lemmas are reused. A matching outgoing
carry forces every earlier coefficient down to the crop boundary to9.
The prescribed eight-cell bulk then excludes that package at every
actual cap column. SOURCE_ONLY_UNCOMPILED. -/
namespace NeutralNineCap.EightBulkEvenNineBarrier

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge N76UniformCapGluing
open NeutralNineCap.EightBulkRotation
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkLocalColumns
open NeutralNineCap.EightBulkPhaseElevenTailRestriction
open NeutralNineCap.EightBulkLateTerminalBoundary

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

macro "existingEvenBarrierZeroArithmetic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkTwelveNineExclusion
    `NeutralNineCap.EightBulkTwelveNineExclusion.leftward_arithmetic))

macro "existingEvenBarrierOneArithmetic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.NeutralNineCap.EightBulkSixteenNinePropagation
    `NeutralNineCap.EightBulkSixteenNinePropagation.leftward_one_arithmetic))

/-- The target scan is at j-crop, not at the uncropped source index. -/
private theorem even_nine_matching_left_step
    (t : Nat) (Q Z : List Nat) (edge : Accept (rightFrameAt t) Q Z)
    (bits : ∀ i, lowAt Z (rightFrameAt (t+1)).lowIn i≤1)
    (parity : t%2=0) (p : Nat) (hp : p≤1)
    (j : Nat) (positive : (rightFrameAt t).targetLeft.length<j)
    (source : j<Q.length)
    (target : j-(rightFrameAt t).targetLeft.length<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt t).lowIn j=p)
    (hi : highAt Q (rightFrameAt t).highIn j=1-p)
    (stop : lowAt Z (rightFrameAt (t+1)).lowIn
      (j-(rightFrameAt t).targetLeft.length+1)=p) :
    cell Q (j-1)=9 ∧ lowAt Q (rightFrameAt t).lowIn (j-1)=p ∧
    highAt Q (rightFrameAt t).highIn (j-1)=1-p ∧
    lowAt Z (rightFrameAt (t+1)).lowIn
      (j-(rightFrameAt t).targetLeft.length)=p := by
  have predecessor : j-1+1=j := by omega
  have previous_inside : j-1<Q.length := by omega
  have step := right_cap_interior_step t j Q Z edge (by omega) source
    (by omega) target
  have eqn : cell Z (j-(rightFrameAt t).targetLeft.length)=
      (cell Q j+lowAt Q (rightFrameAt t).lowIn j)%10+
      (cell Q (j-1)+highAt Q (rightFrameAt t).highIn j)%10 := by
    simpa only [cell,parity,ite_true] using step
  have low_previous := existingPhaseElevenLowSucc
    Q (rightFrameAt t).lowIn (j-1) previous_inside
  rw [predecessor] at low_previous
  have source_scan :
      (cell Q (j-1)+lowAt Q (rightFrameAt t).lowIn (j-1))/10=p :=
    low_previous.symm.trans lo
  have low_target := existingPhaseElevenLowSucc
    Z (rightFrameAt (t+1)).lowIn
      (j-(rightFrameAt t).targetLeft.length) target
  have target_scan :
      (cell Z (j-(rightFrameAt t).targetLeft.length)+
        lowAt Z (rightFrameAt (t+1)).lowIn
          (j-(rightFrameAt t).targetLeft.length))/10=p :=
    low_target.symm.trans stop
  have bound : cell Q (j-1)≤18 :=
    existingPhaseElevenCellBound Q edge.1 (j-1)
  have source_bit : lowAt Q (rightFrameAt t).lowIn (j-1)≤1 :=
    existingPhaseElevenLowBound Q edge.1 (rightFrameAt t).lowIn
      (j-1) (low_in_le t)
  have high_previous := existingPhaseElevenHighSucc
    Q (rightFrameAt t).highIn (j-1) previous_inside
  rw [predecessor] at high_previous
  have cases : p=0 ∨ p=1 := by omega
  rcases cases with rfl | rfl
  · have reduced : cell Z (j-(rightFrameAt t).targetLeft.length)=
        9+(cell Q (j-1)+1)%10 := by
      simpa only [a,lo,hi,Nat.sub_zero,Nat.reduceAdd,Nat.reduceMod] using eqn
    have forced := existingEvenBarrierZeroArithmetic (cell Q (j-1))
      (lowAt Q (rightFrameAt t).lowIn (j-1))
      (cell Z (j-(rightFrameAt t).targetLeft.length))
      (lowAt Z (rightFrameAt (t+1)).lowIn
        (j-(rightFrameAt t).targetLeft.length))
      bound reduced source_scan target_scan
    refine ⟨forced.1,forced.2.1,?_,forced.2.2.1⟩
    simpa only [forced.1,hi,Nat.sub_zero,Nat.reduceAdd,Nat.reduceDiv]
      using high_previous
  · have reduced : cell Z (j-(rightFrameAt t).targetLeft.length)=
        cell Q (j-1)%10 := by
      simpa only [a,lo,hi,Nat.sub_self,Nat.reduceAdd,Nat.reduceMod,
        Nat.add_zero,Nat.zero_add] using eqn
    have forced := existingEvenBarrierOneArithmetic (cell Q (j-1))
      (lowAt Q (rightFrameAt t).lowIn (j-1))
      (cell Z (j-(rightFrameAt t).targetLeft.length))
      (lowAt Z (rightFrameAt (t+1)).lowIn
        (j-(rightFrameAt t).targetLeft.length))
      bound source_bit (bits _) reduced source_scan target_scan
    refine ⟨forced.1,forced.2.1,?_,forced.2.2.1⟩
    simpa only [forced.1,hi,Nat.sub_self,Nat.reduceAdd,Nat.reduceDiv]
      using high_previous

/-- Matching carries force an entire genuine source prefix to9.
No equation is used before the crop boundary. -/
theorem even_nine_matching_carry_forces_prefix
    (t : Nat) (Q Z : List Nat) (edge : Accept (rightFrameAt t) Q Z)
    (bits : ∀ i, lowAt Z (rightFrameAt (t+1)).lowIn i≤1)
    (parity : t%2=0) (p : Nat) (hp : p≤1)
    (j : Nat) (source : j<Q.length)
    (target : j-(rightFrameAt t).targetLeft.length<Z.length)
    (a : cell Q j=9)
    (lo : lowAt Q (rightFrameAt t).lowIn j=p)
    (hi : highAt Q (rightFrameAt t).highIn j=1-p)
    (stop : lowAt Z (rightFrameAt (t+1)).lowIn
      (j-(rightFrameAt t).targetLeft.length+1)=p) :
    ∀ r, (rightFrameAt t).targetLeft.length≤r → r≤j →
      cell Q r=9 ∧ lowAt Q (rightFrameAt t).lowIn r=p ∧
      highAt Q (rightFrameAt t).highIn r=1-p ∧
      lowAt Z (rightFrameAt (t+1)).lowIn
        (r-(rightFrameAt t).targetLeft.length+1)=p := by
  let c := (rightFrameAt t).targetLeft.length
  let P := fun i : Nat =>
    cell Q i=9 ∧ lowAt Q (rightFrameAt t).lowIn i=p ∧
    highAt Q (rightFrameAt t).highIn i=1-p ∧
    lowAt Z (rightFrameAt (t+1)).lowIn (i-c+1)=p
  have initial : P j := ⟨a,lo,hi,stop⟩
  have descending : ∀ d : Nat, d≤j-c → P (j-d) := by
    intro d
    induction d with
    | zero =>
      intro hd
      simpa only [Nat.sub_zero] using initial
    | succ d ih =>
      intro hd
      have hd0 : d≤j-c := by omega
      have package := ih hd0
      rcases package with ⟨da,dl,dh,ds⟩
      have positive : c<j-d := by omega
      have si : j-d<Q.length := by omega
      have ti : j-d-c<Z.length := by
        change j-c<Z.length at target
        omega
      have step := even_nine_matching_left_step t Q Z edge bits parity p hp
        (j-d) positive si ti da dl dh ds
      have index : j-(d+1)=(j-d)-1 := by omega
      have next : (j-d)-1-c+1=j-d-c := by omega
      change P (j-(d+1))
      rw [index]
      dsimp only [P]
      simpa only [next] using step
  intro r lower upper
  have bound : j-r≤j-c := by change c≤r at lower; omega
  have index : j-(j-r)=r := by omega
  simpa only [index] using descending (j-r) bound

private theorem crop_le_one (t : Nat) :
    (rightFrameAt t).targetLeft.length≤1 := by
  have schedule := existingLocalColumnSchedule
    (⟨t%304,Nat.mod_lt _ (by decide)⟩ : Fin 304)
  have period : (t%304)%76=t%76 :=
    Nat.mod_mod_of_dvd t (by decide : 76∣304)
  have small : (tableFrame (t%76)).targetLeft.length<2 := by
    simpa only [period] using schedule.2.2.2
  simpa only [rightFrameAt,PeriodicCapGluing.rightFrame,List.length_replicate]
    using (show (tableFrame (t%76)).targetLeft.length≤1 by omega)

private theorem bulk_middle_pair_not_nine :
    ∀ p : Fin 2, ∀ r : Fin 8,
      ¬ (((if p.val=0 then FrontierZeroCycle.eightEven else
            FrontierZeroCycle.eightOdd).rotateLeft r.val).getD 1 0=9 ∧
         ((if p.val=0 then FrontierZeroCycle.eightEven else
            FrontierZeroCycle.eightOdd).rotateLeft r.val).getD 2 0=9) := by
  decide +kernel

private theorem first_three_append (W R : List Nat) (wide : 3≤W.length) :
    cell (W++R) 1=cell W 1 ∧ cell (W++R) 2=cell W 2 := by
  cases W with
  | nil => simp only [List.length_nil] at wide; omega
  | cons a W =>
    cases W with
    | nil => simp only [List.length_cons,List.length_nil] at wide; omega
    | cons b W =>
      cases W with
      | nil => simp only [List.length_cons,List.length_nil] at wide; omega
      | cons c W => exact ⟨rfl,rfl⟩

private theorem full_row_middle_pair_not_nine
    (k : Nat) (R : Nat → List Nat) (t : Nat) :
    ¬ (cell (fullRow k R t) 1=9 ∧ cell (fullRow k R t) 2=9) := by
  have plen : (word t).length=8 := (existingPhaseElevenPorts t).1
  have append := first_three_append (word t) (periodicRow (304*k) R t)
    (by omega)
  let p : Fin 2 := ⟨phase t%2,Nat.mod_lt _ (by decide)⟩
  let r : Fin 8 := ⟨shift t,Nat.mod_lt _ (by decide)⟩
  have literal := bulk_middle_pair_not_nine p r
  have distinct : ¬ (cell (word t) 1=9 ∧ cell (word t) 2=9) := by
    simpa only [cell,word,p,r] using literal
  intro both
  apply distinct
  exact ⟨append.1.symm.trans both.1,append.2.symm.trans both.2⟩

/-- Every actual even edge, including a crop1 edge, flips this nine carry.
The same original return supplies all rows and both scan arrays.
The index condition covers every cap column at every width. -/
theorem returning_even_nine_carry_flip
    (k : Nat) (R : Nat → List Nat) (hk : 0<k)
    (h : EightBulkMass.ReturningRightCaps (304*k) R)
    (t j : Nat) (parity : t%2=0) (lower : 2≤j)
    (inside : j<(fullRow k R t).length)
    (nine : cell (fullRow k R t) j=9)
    (complement :
      lowAt (fullRow k R t) (rightFrameAt t).lowIn j+
      highAt (fullRow k R t) (rightFrameAt t).highIn j=1) :
    lowAt (fullRow k R (t+1)) (rightFrameAt (t+1)).lowIn
        (j-(rightFrameAt t).targetLeft.length+1)+
      lowAt (fullRow k R t) (rightFrameAt t).lowIn j=1 := by
  let Q := fullRow k R t
  let Z := fullRow k R (t+1)
  have edge : Accept (rightFrameAt t) Q Z :=
    existingPhaseElevenEdge k R hk h t
  have edge_next := existingPhaseElevenEdge k R hk h (t+1)
  have bits (i : Nat) : lowAt Z (rightFrameAt (t+1)).lowIn i≤1 :=
    existingPhaseElevenLowBound Z edge_next.1
      (rightFrameAt (t+1)).lowIn i (low_in_le (t+1))
  have source_bit : lowAt Q (rightFrameAt t).lowIn j≤1 :=
    existingPhaseElevenLowBound Q edge.1 (rightFrameAt t).lowIn j (low_in_le t)
  have same_length : Q.length=Z.length := by
    have p := (existingPhaseElevenPorts t).1
    have p' := (existingPhaseElevenPorts (t+1)).1
    have w := existingPhaseElevenWidth k R hk h t
    have w' := existingPhaseElevenWidth k R hk h (t+1)
    simp only [Q,Z,fullRow,List.length_append,p,p',w,w']
  have crop := crop_le_one t
  have target : j-(rightFrameAt t).targetLeft.length<Z.length := by
    change j<Q.length at inside
    omega
  have high : highAt Q (rightFrameAt t).highIn j=
      1-lowAt Q (rightFrameAt t).lowIn j := by
    change lowAt Q (rightFrameAt t).lowIn j+
      highAt Q (rightFrameAt t).highIn j=1 at complement
    omega
  have different :
      lowAt Z (rightFrameAt (t+1)).lowIn
          (j-(rightFrameAt t).targetLeft.length+1)≠
        lowAt Q (rightFrameAt t).lowIn j := by
    intro same
    have prefixPackage := even_nine_matching_carry_forces_prefix t Q Z edge bits
      parity (lowAt Q (rightFrameAt t).lowIn j) source_bit j
      inside target nine rfl high same
    have first := prefixPackage 1 (by omega) (by omega)
    have second := prefixPackage 2 (by omega) lower
    exact full_row_middle_pair_not_nine k R t ⟨first.1,second.1⟩
  have target_bit := bits (j-(rightFrameAt t).targetLeft.length+1)
  change lowAt Z (rightFrameAt (t+1)).lowIn
      (j-(rightFrameAt t).targetLeft.length+1)+
    lowAt Q (rightFrameAt t).lowIn j=1
  omega

#print axioms even_nine_matching_carry_forces_prefix
#print axioms returning_even_nine_carry_flip
end NeutralNineCap.EightBulkEvenNineBarrier
