import P196.W20ScalarT240.MovingColumnTrap
import P196.W20ScalarT240.Terminal73IncomingDualTrap

/-! The dual moving-column obstruction retains the accepted actualState.
The actual column construction is exposed additively because it was local
inside moving_no_trap. Its six helpers and complete construction block are
copied exactly from the accepted source; no old source is changed. -/
namespace W20ScalarT240.MovingColumnDualTrap
open ColumnNormalization Terminal73WholeIncoming Terminal73IncomingDualTrap
open MovingColumnTrap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem drop_one_getD (q : List Nat) (i : Nat) :
    (q.drop 1).getD i 0=q.getD (i+1) 0 := by cases q <;> rfl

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

private theorem moving_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t=1)
    (i : Nat) (hi : i+1<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) (i+1)+
      highDigitAt src (scalarCarry t) i := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).drop 1).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.2
  rw [drop_one_getD] at ht
  have hr := rawWindow_getD width t (i+1) src hi
  simp only [hg,Nat.one_ne_zero,show i+1≠0 by omega,
    ↓reduceIte,Nat.add_sub_cancel] at hr
  exact ht.symm.trans hr

/-- The accepted dual propagator and equality of the two B exit carries
suffice. No incoming Run prefix or initial-state condition is assumed. -/
theorem trace_no_dual_trap (width i : Nat) (trace : Nat → State)
    (hi : 0<i) (hiw : i≤width)
    (columns : ∀ j,0<j → j<width →
      ∃ x y z,Column (trace j) (trace (j+1)) x y z)
    (exit : (trace width).loB=(trace width).hiB)
    (entry : DualTrap (trace i)) : False := by
  have propagation : ∀ n : Nat,i+n≤width → DualTrap (trace (i+n)) := by
    intro n
    induction n with
    | zero =>
        intro _
        simpa only [Nat.add_zero] using entry
    | succ n ih =>
        intro hn
        obtain ⟨x,y,z,hcol⟩ := columns (i+n) (by omega) (by omega)
        have hnext := column_dual_trap (trace (i+n)) (trace ((i+n)+1)) x y z
          hcol (ih (by omega))
        have heq : i+Nat.succ n=(i+n)+1 := by omega
        rw [heq]
        exact hnext
  have hend := propagation (width-i) (by omega)
  have heq : i+(width-i)=width := by omega
  rw [heq] at hend
  rcases hend with ⟨hl,hh,_,_⟩
  omega

#print axioms trace_no_dual_trap

/-- Reuse the identical actual A/B cuts at j and the moving C cuts at j-1.
No initial prefix or equality between different actual words is required. -/
theorem moving_columns (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t=1) :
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
    refine ⟨lowA j,highA j,lowB j,highB j,lowC (j-1),highC (j-1),?_⟩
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
      (scalarCarry ((t+1)%240)) (j-1) (by omega)
    have jm : j-1+1=j := by omega
    simp only [jm] at cc
    have ab := nonmoving_cell width (t-1) A B edgeA clockA advanceA j hj
    rw [ca.2.2.1,ca.2.2.2] at ab
    have bc := moving_cell width t B C edgeB' clockB advanceB (j-1) (by omega)
    rw [jm,cb.2.2.1] at bc
    have bc' : C.getD (j-1) 0=
        (B.getD j 0+lowCarryAt B (leftLow t (cut t)) j)%10+
          (actualState t A B C j).prevB := by
      simpa only [actualState,show j≠0 by omega,↓reduceIte] using bc
    have delayed : (actualState t A B C (j+1)).prevB=
        (B.getD j 0+highCarryAt B (scalarCarry t) (j+1))%10 := by
      change (if j+1=0 then 0 else highDigitAt B (scalarCarry t) (j+1-1))=_
      rw [if_neg (by omega),Nat.add_sub_cancel]
      exact cb.2.2.2
    exact ⟨A.getD j 0,B.getD j 0,C.getD (j-1) 0,
      bounded j (by omega),bounded (j+1) (by omega),
      getD_bound A boundA j,getD_bound B boundB j,getD_bound C boundC (j-1),
      ca.1,ca.2.1,ab,cb.1,cb.2.1,bc',cc.1,cc.2.1,delayed⟩
  exact columns

#print axioms moving_columns

/-- The dual entry cannot reach the common scalar normalization exit
of the identical moving source B. The target C index stays i-1. -/
theorem moving_no_dual_trap (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t=1)
    (i : Nat) (hi : 0<i) (hiw : i≤width)
    (lo : lowCarryAt B (leftLow t (cut t)) i=1)
    (hb : highCarryAt B (scalarCarry t) i=0)
    (hc : highCarryAt C (scalarCarry ((t+1)%240)) (i-1)=0)
    (prev : highDigitAt B (scalarCarry t) (i-1)=9) : False := by
  have columns := moving_columns width t A B C edgeA edgeB' clockA advanceA clockB advanceB
  rcases edge_ports width t B C edgeB' with
    ⟨_lenB,_lenC,_boundB,_lowB,_highB,_zeroB,endB,_startB,exitB⟩
  have sharedExit : (actualState t A B C width).loB=(actualState t A B C width).hiB :=
    endB.trans exitB.symm
  have trap : DualTrap (actualState t A B C i) := by
    refine ⟨lo,hb,hc,?_⟩
    simpa only [actualState,show i≠0 by omega,↓reduceIte] using prev
  exact trace_no_dual_trap width i (actualState t A B C) hi hiw columns sharedExit trap

#print axioms moving_no_dual_trap

end W20ScalarT240.MovingColumnDualTrap
