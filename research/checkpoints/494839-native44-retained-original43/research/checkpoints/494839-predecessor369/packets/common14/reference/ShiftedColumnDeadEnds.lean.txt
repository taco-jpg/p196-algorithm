import P196.W20ScalarT240.ShiftedColumnDualTrap
import P196.W20ScalarT240.MovingColumnDeadEnds

/-! The accepted immediate column dead end on nonadvancing shifted edges.
The actual destination uses index i, and the SAME A scalar exit is retained. -/
namespace W20ScalarT240.ShiftedColumnDeadEnds
open ColumnNormalization Terminal73WholeIncoming ShiftedColumnTrap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem getD_bound (q : List Nat) :
    (∀ x ∈ q,x≤18) → ∀ i,q.getD i 0≤18 := by
  induction q with
  | nil => intro _ i; simp
  | cons x q ih =>
      intro hq i
      cases i with
      | zero => exact hq x (by simp)
      | succ i => exact ih (fun y hy => hq y (by simp [hy])) i

private theorem destination_bound (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) : ∀ x ∈ dst,x≤18 := by
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,hbd⟩,_⟩,_⟩,_⟩
  simpa only [List.all_eq_true,decide_eq_true_eq] using hbd

private theorem nonmoving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=0) (ha : advance t≠1)
    (i : Nat) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,↓reduceIte] at hr
  exact ht.symm.trans hr

private theorem shifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t≠1)
    (i : Nat) (hi0 : 0<i) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) (i-1) := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,Nat.one_ne_zero,show i≠0 by omega,↓reduceIte] at hr
  exact ht.symm.trans hr

theorem shifted_columns (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t≠1) :
    ∀ j,0<j → j<width →
      ∃ x y z,Column (actualState t A B C j) (actualState t A B C (j+1)) x y z := by
  rcases edge_ports width (t-1) A B edgeA with
    ⟨lenA,lenB,boundA,lowA,highA,_zeroA,_endA,_startA,_exitA⟩
  rcases edge_ports width t B C edgeB' with
    ⟨_lenB,lenC,boundB,lowB,highB,_zeroB,endB,_startB,exitB⟩
  have boundC := destination_bound width t B C edgeB'
  have lowC : ∀ j,lowCarryAt C (leftLow ((t+1)%240) (cut ((t+1)%240))) j≤1 := by
    intro j
    exact lowCarryAt_le_one C _ j boundC (leftLow_le_one _ _)
  have highC : ∀ j,highCarryAt C (scalarCarry ((t+1)%240)) j≤1 := by
    intro j
    exact highCarryAt_le_one C _ j boundC (scalarCarry_le_one _)
  have bounded : ∀ j,j≤width → Bounded (actualState t A B C j) := by
    intro j hj
    refine ⟨lowA j,highA j,lowB j,highB j,lowC j,highC j,?_⟩
    change (if j=0 then 0 else highDigitAt B (scalarCarry t) (j-1))≤9
    by_cases hz : j=0
    · rw [if_pos hz]; omega
    · rw [if_neg hz]
      have h := highDigitAt_lt_ten B (scalarCarry t) (j-1) (by omega)
      omega
  have columns : ∀ j,0<j → j<width →
      ∃ x y z,Column (actualState t A B C j) (actualState t A B C (j+1)) x y z := by
    intro j hj0 hj
    have ca := column_equations A (leftLow (t-1) (cut (t-1)))
      (scalarCarry (t-1)) j (by omega)
    have cb := column_equations B (leftLow t (cut t)) (scalarCarry t) j (by omega)
    have cc := column_equations C (leftLow ((t+1)%240) (cut ((t+1)%240)))
      (scalarCarry ((t+1)%240)) j (by omega)
    have ab := nonmoving_cell width (t-1) A B edgeA clockA advanceA j hj
    rw [ca.2.2.1,ca.2.2.2] at ab
    have bc := shifted_cell width t B C edgeB' clockB advanceB j hj0 hj
    rw [cb.2.2.1] at bc
    have bc' : C.getD j 0=
        (B.getD j 0+lowCarryAt B (leftLow t (cut t)) j)%10+
          (actualState t A B C j).prevB := by
      simpa only [actualState,show j≠0 by omega,↓reduceIte] using bc
    have delayed : (actualState t A B C (j+1)).prevB=
        (B.getD j 0+highCarryAt B (scalarCarry t) (j+1))%10 := by
      change (if j+1=0 then 0 else highDigitAt B (scalarCarry t) (j+1-1))=_
      rw [if_neg (by omega),Nat.add_sub_cancel]
      exact cb.2.2.2
    exact ⟨A.getD j 0,B.getD j 0,C.getD j 0,
      bounded j (by omega),bounded (j+1) (by omega),
      getD_bound A boundA j,getD_bound B boundB j,getD_bound C boundC j,
      ca.1,ca.2.1,ab,cb.1,cb.2.1,bc',cc.1,cc.2.1,delayed⟩
  exact columns

theorem shifted_no_low_dead_end (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t≠1)
    (i : Nat) (hi : 0<i) (hiw : i≤width)
    (la : lowCarryAt A (leftLow (t-1) (cut (t-1))) i=1)
    (ha : highCarryAt A (scalarCarry (t-1)) i=0)
    (lb : lowCarryAt B (leftLow t (cut t)) i=0)
    (hb : highCarryAt B (scalarCarry t) i=0)
    (hc : highCarryAt C (scalarCarry ((t+1)%240)) i=0)
    (prev : highDigitAt B (scalarCarry t) (i-1)=9) : False := by
  have columns := shifted_columns width t A B C edgeA edgeB' clockA advanceA clockB advanceB
  rcases edge_ports width (t-1) A B edgeA with
    ⟨_lenA,_lenB,_boundA,_lowA,_highA,_zeroA,endA,_startA,exitA⟩
  have sharedExit : (actualState t A B C width).loA=(actualState t A B C width).hiA :=
    endA.trans exitA.symm
  have entry : MovingColumnDeadEnds.LowDeadEnd (actualState t A B C i) := by
    refine ⟨la,ha,lb,hb,hc,?_⟩
    simpa only [actualState,show i≠0 by omega,↓reduceIte] using prev
  exact MovingColumnDeadEnds.trace_no_dead_end width i (actualState t A B C)
    hi hiw columns sharedExit (Or.inr entry)

#print axioms shifted_columns
#print axioms shifted_no_low_dead_end
end W20ScalarT240.ShiftedColumnDeadEnds
