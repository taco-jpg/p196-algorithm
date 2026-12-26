import P196.Boundaries.V3Junctions.NeutralChannel.RightCap

/-! The surviving nine branch has a complete neutral-channel entry formula.
This imports the existing transport; no new checker or search is introduced. -/
namespace V3NineRefill
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail V3NeutralChannel
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

def nineEntrySource (a : Nat) : List Nat := [a,1,8,3,1,4]
def nineEntryTarget (a : Nat) : List Nat := [a+10,a+1,9,11,4,5]

private theorem small_arithmetic (a : Nat) (ha : a≤7) :
    a/10=0 ∧ a%10=a ∧ (a+1)/10=0 ∧ (a+1)%10=a+1 ∧
    (a+2)/10=0 ∧ (a+2)%10=a+2 ∧ (a+10)/10=1 ∧ (a+10)%10=a := by omega

theorem nine_entry_phase0 (t a : Nat) (ht : t%6=0) (ha : a≤7) :
    highCarry t (nineEntrySource a)=0 ∧ capIn t (nineEntrySource a)=1 ∧
    capNext t (nineEntrySource a)=nineEntryTarget a ∧
    capPort t (nineEntrySource a)=V (t+1) := by
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩ := small_arithmetic a ha
  have hr : rightCarry t=1 := by simp [rightCarry,ht]
  have he : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hh : highCarry t (nineEntrySource a)=0 := by
    simp [highCarry,nineEntrySource,norm_cons,hr,ha0]
  have hi : capIn t (nineEntrySource a)=1 := by simp [capIn,hh]
  change highCarry t [a,1,8,3,1,4]=0 at hh
  change capIn t [a,1,8,3,1,4]=1 at hi
  refine ⟨hh,hi,?_,?_⟩
  · simp [capNext,ho,nineEntrySource,capEven,nineEntryTarget,norm_cons,
      hi,hh,hr,ha0,ha1,ha2,ha3,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]
  · have hp := (even_right_port t 4 0 he (by decide) (by decide)).mpr
      (by simp [tailAllowed,ht])
    simpa [capPort,ho,nineEntrySource,hi,norm_cons,ha2] using hp

theorem nine_entry_phase1 (t a : Nat) (ht : t%6=0) (ha : a≤7) :
    highCarry (t+1) (nineEntryTarget a)=1 ∧ capIn (t+1) (nineEntryTarget a)=0 ∧
    capNext (t+1) (nineEntryTarget a)=[2*a,2*a+4,9,2,9,10] ∧
    capPort (t+1) (nineEntryTarget a)=V (t+2) := by
  obtain ⟨ha0,ha1,ha2,ha3,ha4,ha5,ha6,ha7⟩ := small_arithmetic a ha
  have ht1 : (t+1)%6=1 := by omega
  have hr : rightCarry (t+1)=0 := by simp [rightCarry,ht1]
  have ho : (t+1)%2=1 := by omega
  have hh : highCarry (t+1) (nineEntryTarget a)=1 := by
    simp [highCarry,nineEntryTarget,norm_cons,hr,ha4,ha6,Nat.add_assoc]
  have hi : capIn (t+1) (nineEntryTarget a)=0 := by simp [capIn,hh]
  change highCarry (t+1) [a+10,a+1,9,11,4,5]=1 at hh
  change capIn (t+1) [a+10,a+1,9,11,4,5]=0 at hi
  refine ⟨hh,hi,?_,?_⟩
  · simp [capNext,ho,capOdd,nineEntryTarget,norm_cons,hi,hr,
      ha4,ha5,ha6,ha7,Nat.add_assoc,Nat.two_mul]
    omega
  · have hp := (odd_port_arithmetic (t+1) 0 0 ho (by decide) (by decide)).2.mpr rfl
    simpa [capPort,ho,nineEntryTarget,hi,norm_cons,ha4,ha6,Nat.add_assoc] using hp

theorem nine_entry_actual_inlet (s a : Nat) (D : List Nat)
    (ha : a≤7) (hD : ∀ v ∈ D, v≤18) :
    (norm 10 (D++[a+10,a+1]) (mwcU 10 (B s) (U s))).2=0 := by
  have hc := norm_carry_le_one 10 (by decide) D _ hD
    (background_hyp s D hD).cU_le
  have h1 : (a+10+(norm 10 D (mwcU 10 (B s) (U s))).2)/10=1 := by omega
  have h2 : (a+1+1)/10=0 := by omega
  simp [norm_append,norm_cons,h1,h2]

theorem nine_entry_complete_splice (t a q : Nat) (A : List Nat)
    (ht : t%6=0) (ha : a≤7)
    (hJ : ∀ v ∈ word A (q+1) (nineEntrySource a), v≤18)
    (hin : lowCarry t A=1) :
    mwNextJ 10 (B t) (U t) (word A (q+1) (nineEntrySource a)) (V t) (C t)=
      U (t+1) ++ (leftEven t A 1 0 ++
        (List.replicate q 9 ++ (nineEntryTarget a ++ V (t+1)))) := by
  obtain ⟨hh,hi,hn,hp⟩ := nine_entry_phase0 t a ht ha
  have hs := cap_even_transport t A [a,1,8,3,1] q 4 (by omega)
    (by simpa [nineEntrySource] using hJ)
    (by simpa [nineEntrySource,hin] using hh)
  change mwNextJ 10 (B t) (U t) (word A (q+1) (nineEntrySource a)) (V t) (C t)=
    U (t+1) ++ (leftEven t A (capIn t (nineEntrySource a)) (highCarry t (nineEntrySource a)) ++
      (List.replicate q 9 ++ (capNext t (nineEntrySource a) ++ capPort t (nineEntrySource a)))) at hs
  simpa only [hh,hi,hn,hp] using hs

#print axioms nine_entry_phase0
#print axioms nine_entry_phase1
#print axioms nine_entry_actual_inlet
#print axioms nine_entry_complete_splice
end V3NineRefill

