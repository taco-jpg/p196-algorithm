import CompactCanonicalLowCarry
import Lean.PrivateName

/-! Spatial propagation of feasible even low-carry choices.
The inner target and odd choices are the SAME, so the current column is
unchanged. At a growing phase its next outward coefficient changes by
exactly nine per changed low bit. At a moving phase the same law holds
when the actual next-time outer coefficients agree. No donor reachability
preservation or greedy canonical-path claim is made. -/
namespace Rec0Rotation.CompactSpatialLowCarryPropagation
open W20Spatial
open Rec0Rotation.CompactSpatialIncomingTransfer
open Rec0Rotation.CompactCanonicalLowCarry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "lowPropagationGrowing" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.column_growing))
macro "lowPropagationPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.phase_step))
macro "lowPropagationMoving" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.moving_data))

private theorem residue_adjacent (h d : Nat) (hh : h≤1) (hd : 1≤d) (hd9 : d≤9) :
    residueValue 1 h (d-1)=residueValue 0 h d+9 := by
  have hc : h=0 ∨ h=1 := by omega
  rcases hc with rfl | rfl
  · have h0 : residueValue 0 0 d=d := by
      by_cases he : d=9 <;> simp [residueValue,he]
    have hn : d-1≠9 := by omega
    have ha : 10+(d-1)=d+9 := by omega
    have h1 : residueValue 1 0 (d-1)=d+9 := by
      simpa [residueValue,hn] using ha
    rw [h0,h1]
  · have hz : d≠0 := by omega
    have h0 : residueValue 0 1 d=d-1 := by simp [residueValue,hz]
    have h1 : residueValue 1 1 (d-1)=(d-1)+9 := by
      by_cases he : d=1
      · simp [residueValue,he]
      · have hn : d-1≠0 := by omega
        have ha : 10+(d-1)-1=(d-1)+9 := by omega
        simpa [residueValue,hn] using ha
    rw [h0,h1]

private theorem scalar_zero_one (x y h : Nat) (hx : x≤18) (hh : h≤1)
    (hc : (x+0)/10=(x+1)/10)
    (h0 : (x+0)%10≤y ∧ y≤(x+0)%10+9)
    (h1 : (x+1)%10≤y ∧ y≤(x+1)%10+9) :
    residueValue 0 h (y-(x+0)%10)+9=residueValue 1 h (y-(x+1)%10) := by
  rcases h0 with ⟨hl0,hu0⟩
  rcases h1 with ⟨hl1,hu1⟩
  have hn : x≠9 := by intro he; omega
  have hr : (x+1)%10=x%10+1 := by omega
  let d:=y-x%10
  have hd : 1≤d := by dsimp only [d]; omega
  have hd9 : d≤9 := by dsimp only [d]; omega
  have he0 : y-(x+0)%10=d := rfl
  have he1 : y-(x+1)%10=d-1 := by dsimp only [d]; omega
  rw [he0,he1]
  exact (residue_adjacent h d hh hd hd9).symm

private theorem scalar_balance (x y h : Nat) (a b : Fin 2)
    (hx : x≤18) (hh : h≤1) (hc : (x+a.val)/10=(x+b.val)/10)
    (ha : (x+a.val)%10≤y ∧ y≤(x+a.val)%10+9)
    (hb : (x+b.val)%10≤y ∧ y≤(x+b.val)%10+9) :
    residueValue a.val h (y-(x+a.val)%10)+9*b.val=
      residueValue b.val h (y-(x+b.val)%10)+9*a.val := by
  have bit_cases (z : Fin 2) : z=0 ∨ z=1 := by
    have hz:=z.isLt
    have hv : z.val=0 ∨ z.val=1 := by omega
    rcases hv with h0 | h1
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext h1)
  rcases bit_cases a with rfl | rfl
  · rcases bit_cases b with rfl | rfl
    · rfl
    · change residueValue 0 h (y-(x+0)%10)+9=
        residueValue 1 h (y-(x+1)%10)
      exact scalar_zero_one x y h hx hh hc ha hb
  · rcases bit_cases b with rfl | rfl
    · change residueValue 1 h (y-(x+1)%10)=
        residueValue 0 h (y-(x+0)%10)+9
      exact (scalar_zero_one x y h hx hh hc.symm hb ha).symm
    · rfl

private theorem source_high_bound (q : Profile) (O M : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1) (h : CarryCompatible q O M) (i : Time) :
    (predecessorProfile q O M i).hi≤1 := by
  have hx : predecessorColumn q O i≤18 := (h i).1
  have hq:=hhi i
  change (predecessorColumn q O i+(q i).hi)/10≤1
  omega

/-- All feasible even-low choices obey an exact next-spatial-layer balance.
The two outer odd words are arbitrary because a growing coefficient is target-determined. -/
theorem growing_layer_balance (q : Profile) (O M N A B : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1)
    (hM : CarryCompatible q O M) (hN : CarryCompatible q O N)
    (i : Time) (hi : i.val%4=2) :
    predecessorColumn (predecessorProfile q O M) A i+9*(N i).val=
      predecessorColumn (predecessorProfile q O N) B i+9*(M i).val := by
  let x:=predecessorColumn q O i
  let y:=predecessorColumn q O (tick i)
  have he : i.val%2=0 := by omega
  have hz : i.val%4≠0 := by omega
  have hm : x≤18 ∧ (x+(M i).val)/10=(q i).lo ∧
      (q i).delay≤9 ∧ (x+(M i).val)%10≤y ∧ y≤(x+(M i).val)%10+9 := by
    simpa only [predecessorLow,he,ite_true,hz,ite_false] using hM i
  have hn : x≤18 ∧ (x+(N i).val)/10=(q i).lo ∧
      (q i).delay≤9 ∧ (x+(N i).val)%10≤y ∧ y≤(x+(N i).val)%10+9 := by
    simpa only [predecessorLow,he,ite_true,hz,ite_false] using hN i
  have hh : (x+(q i).hi)/10≤1 := by
    have hx:=hm.1
    have hq:=hhi i
    omega
  have hpM : predecessorProfile q O M i=
      ⟨(M i).val,(x+(q i).hi)/10,y-(x+(M i).val)%10⟩ := by
    simp only [predecessorProfile,predecessorLow,he,ite_true,hz,ite_false,x,y]
  have hpN : predecessorProfile q O N i=
      ⟨(N i).val,(x+(q i).hi)/10,y-(x+(N i).val)%10⟩ := by
    simp only [predecessorProfile,predecessorLow,he,ite_true,hz,ite_false,x,y]
  have hs:=scalar_balance x y ((x+(q i).hi)/10) (M i) (N i)
    hm.1 hh (hm.2.1.trans hn.2.1.symm) hm.2.2.2 hn.2.2.2
  rw [lowPropagationGrowing (predecessorProfile q O M) A i hi,
    lowPropagationGrowing (predecessorProfile q O N) B i hi,hpM,hpN]
  exact hs

/-- The same balance holds for the actual columns of two original incoming Links. -/
theorem growing_actual_balance (q : Profile) (O M N : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1)
    (hM : CarryCompatible q O M) (hN : CarryCompatible q O N)
    (pM pN : Profile) (xM xN : Column)
    (hLM : Link pM xM (predecessorProfile q O M))
    (hLN : Link pN xN (predecessorProfile q O N))
    (i : Time) (hi : i.val%4=2) :
    xM i+9*(N i).val=xN i+9*(M i).val := by
  have hhM:=source_high_bound q O M hhi hM
  have hhN:=source_high_bound q O N hhi hN
  rcases (incoming_transfer_iff pM (predecessorProfile q O M) xM hhM).mp hLM
    with ⟨A,U,_,hxM,_⟩
  rcases (incoming_transfer_iff pN (predecessorProfile q O N) xN hhN).mp hLN
    with ⟨B,V,_,hxN,_⟩
  rw [hxM,hxN]
  exact growing_layer_balance q O M N A B hhi hM hN i hi

/-- Moving-phase propagation retains the actual next-time outer coefficient.
Without this equality, changes at a following growing site also propagate here. -/
theorem moving_actual_balance (q : Profile) (O M N : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1)
    (hM : CarryCompatible q O M) (hN : CarryCompatible q O N)
    (pM pN : Profile) (xM xN : Column)
    (hLM : Link pM xM (predecessorProfile q O M))
    (hLN : Link pN xN (predecessorProfile q O N))
    (i : Time) (hi : i.val%4=0) (hnext : xM (tick i)=xN (tick i)) :
    xM i+9*(N i).val=xN i+9*(M i).val := by
  let x:=predecessorColumn q O i
  let y:=xM (tick i)
  have he : i.val%2=0 := by omega
  have hx : x≤18 := (hM i).1
  have hcM : (x+(M i).val)/10=(q i).lo := by
    simpa only [predecessorLow,he,ite_true] using (hM i).2.1
  have hcN : (x+(N i).val)/10=(q i).lo := by
    simpa only [predecessorLow,he,ite_true] using (hN i).2.1
  have hh : (x+(q i).hi)/10≤1 := by
    have hq:=hhi i
    omega
  have hpM : predecessorProfile q O M i=
      ⟨(M i).val,(x+(q i).hi)/10,(x+(M i).val)%10⟩ := by
    simp only [predecessorProfile,predecessorLow,he,ite_true,hi,x]
  have hpN : predecessorProfile q O N i=
      ⟨(N i).val,(x+(q i).hi)/10,(x+(N i).val)%10⟩ := by
    simp only [predecessorProfile,predecessorLow,he,ite_true,hi,x]
  have hsM : Step 0 (pM i) (xM i) (xM (tick i)) (predecessorProfile q O M i) := by
    simpa only [hi] using lowPropagationPhase hLM i
  have hsN : Step 0 (pN i) (xN i) (xN (tick i)) (predecessorProfile q O N i) := by
    simpa only [hi] using lowPropagationPhase hLN i
  have hdM:=lowPropagationMoving (pM i) (predecessorProfile q O M i)
    (xM i) (xM (tick i)) (source_high_bound q O M hhi hM i) hsM
  have hdN:=lowPropagationMoving (pN i) (predecessorProfile q O N i)
    (xN i) (xN (tick i)) (source_high_bound q O N hhi hN i) hsN
  have hny : xN (tick i)=y := hnext.symm
  rw [hny] at hdN
  have hbM : (x+(M i).val)%10≤y ∧ y≤(x+(M i).val)%10+9 := by
    simpa only [hpM] using hdM.2
  have hbN : (x+(N i).val)%10≤y ∧ y≤(x+(N i).val)%10+9 := by
    simpa only [hpN] using hdN.2
  have hs:=scalar_balance x y ((x+(q i).hi)/10) (M i) (N i)
    hx hh (hcM.trans hcN.symm) hbM hbN
  rw [hdM.1,hdN.1,hpM,hpN]
  exact hs

/-- Canonicalization preserves this quantified balance, not the next source profile. -/
theorem canonical_growing_balance (q : Profile) (O M A B : Time → Fin 2)
    (hhi : ∀ i, (q i).hi≤1) (hM : CarryCompatible q O M)
    (i : Time) (hi : i.val%4=2) :
    predecessorColumn (predecessorProfile q O M) A i+9*(canonicalBits q O i).val=
      predecessorColumn (predecessorProfile q O (canonicalBits q O)) B i+9*(M i).val :=
  growing_layer_balance q O M (canonicalBits q O) A B hhi hM
    (canonical_carry_compatible q O M hM) i hi

#print axioms growing_layer_balance
#print axioms growing_actual_balance
#print axioms moving_actual_balance
#print axioms canonical_growing_balance
end Rec0Rotation.CompactSpatialLowCarryPropagation
