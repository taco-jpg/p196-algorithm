import P196.W20ScalarT240.MovingColumnDualTrap

/-! Two additional local dead ends discovered by backward classification
of the retained640-state catalogue. The proofs below use the original
Column equations directly, not the catalogue or a graph oracle. -/
namespace W20ScalarT240.MovingColumnDeadEnds
open ColumnNormalization Terminal73WholeIncoming MovingColumnTrap MovingColumnDualTrap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def HighDeadEnd (s : State) : Prop :=
  s.loA=0 ∧ s.hiA=1 ∧ s.loB=1 ∧ s.hiB=1 ∧ s.hiC=1 ∧ s.prevB=0

def LowDeadEnd (s : State) : Prop :=
  s.loA=1 ∧ s.hiA=0 ∧ s.loB=0 ∧ s.hiB=0 ∧ s.hiC=0 ∧ s.prevB=9

theorem column_no_high_dead_end (s r : State) (x y z : Nat)
    (hcol : Column s r x y z) (entry : HighDeadEnd s) : False := by
  rcases hcol with ⟨bs,br,hx,hy,hz,alo,ahi,beq,blo,bhi,ceq,clo,chi,prev⟩
  rcases br with ⟨rla,rha,rlb,rhb,rlc,rhc,rprev⟩
  rcases entry with ⟨sla,sha,slb,shb,shc,sp⟩
  simp only [sla,sha,slb,shb,shc,sp,Nat.add_zero] at ahi beq bhi ceq chi
  omega

theorem column_no_low_dead_end (s r : State) (x y z : Nat)
    (hcol : Column s r x y z) (entry : LowDeadEnd s) : False := by
  rcases hcol with ⟨bs,br,hx,hy,hz,alo,ahi,beq,blo,bhi,ceq,clo,chi,prev⟩
  rcases br with ⟨rla,rha,rlb,rhb,rlc,rhc,rprev⟩
  rcases entry with ⟨sla,sha,slb,shb,shc,sp⟩
  simp only [sla,sha,slb,shb,shc,sp,Nat.add_zero] at ahi beq bhi ceq chi
  omega

theorem trace_no_dead_end (width i : Nat) (trace : Nat → State)
    (hi : 0<i) (hiw : i≤width)
    (columns : ∀ j,0<j → j<width →
      ∃ x y z,Column (trace j) (trace (j+1)) x y z)
    (exitA : (trace width).loA=(trace width).hiA)
    (entry : HighDeadEnd (trace i) ∨ LowDeadEnd (trace i)) : False := by
  by_cases hlast : i=width
  · subst i
    rcases entry with h | h
    · rcases h with ⟨hl,hh,_,_,_,_⟩
      omega
    · rcases h with ⟨hl,hh,_,_,_,_⟩
      omega
  · obtain ⟨x,y,z,hcol⟩ := columns i hi (by omega)
    rcases entry with h | h
    · exact column_no_high_dead_end (trace i) (trace (i+1)) x y z hcol h
    · exact column_no_low_dead_end (trace i) (trace (i+1)) x y z hcol h

theorem moving_no_high_dead_end (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t=1)
    (i : Nat) (hi : 0<i) (hiw : i≤width)
    (la : lowCarryAt A (leftLow (t-1) (cut (t-1))) i=0)
    (ha : highCarryAt A (scalarCarry (t-1)) i=1)
    (lb : lowCarryAt B (leftLow t (cut t)) i=1)
    (hb : highCarryAt B (scalarCarry t) i=1)
    (hc : highCarryAt C (scalarCarry ((t+1)%240)) (i-1)=1)
    (prev : highDigitAt B (scalarCarry t) (i-1)=0) : False := by
  have columns := moving_columns width t A B C edgeA edgeB' clockA advanceA clockB advanceB
  rcases edge_ports width (t-1) A B edgeA with
    ⟨_lenA,_lenB,_boundA,_lowA,_highA,_zeroA,endA,_startA,exitA⟩
  have sharedExit : (actualState t A B C width).loA=(actualState t A B C width).hiA :=
    endA.trans exitA.symm
  have entry : HighDeadEnd (actualState t A B C i) := by
    refine ⟨la,ha,lb,hb,hc,?_⟩
    simpa only [actualState,show i≠0 by omega,↓reduceIte] using prev
  exact trace_no_dead_end width i (actualState t A B C) hi hiw columns sharedExit (Or.inl entry)

theorem moving_no_low_dead_end (width t : Nat) (A B C : List Nat)
    (edgeA : edgeB width (t-1) A B=true)
    (edgeB' : edgeB width t B C=true)
    (clockA : clock (t-1)=0) (advanceA : advance (t-1)≠1)
    (clockB : clock t=1) (advanceB : advance t=1)
    (i : Nat) (hi : 0<i) (hiw : i≤width)
    (la : lowCarryAt A (leftLow (t-1) (cut (t-1))) i=1)
    (ha : highCarryAt A (scalarCarry (t-1)) i=0)
    (lb : lowCarryAt B (leftLow t (cut t)) i=0)
    (hb : highCarryAt B (scalarCarry t) i=0)
    (hc : highCarryAt C (scalarCarry ((t+1)%240)) (i-1)=0)
    (prev : highDigitAt B (scalarCarry t) (i-1)=9) : False := by
  have columns := moving_columns width t A B C edgeA edgeB' clockA advanceA clockB advanceB
  rcases edge_ports width (t-1) A B edgeA with
    ⟨_lenA,_lenB,_boundA,_lowA,_highA,_zeroA,endA,_startA,exitA⟩
  have sharedExit : (actualState t A B C width).loA=(actualState t A B C width).hiA :=
    endA.trans exitA.symm
  have entry : LowDeadEnd (actualState t A B C i) := by
    refine ⟨la,ha,lb,hb,hc,?_⟩
    simpa only [actualState,show i≠0 by omega,↓reduceIte] using prev
  exact trace_no_dead_end width i (actualState t A B C) hi hiw columns sharedExit (Or.inr entry)

#print axioms column_no_high_dead_end
#print axioms column_no_low_dead_end
#print axioms trace_no_dead_end
#print axioms moving_no_high_dead_end
#print axioms moving_no_low_dead_end
end W20ScalarT240.MovingColumnDeadEnds
