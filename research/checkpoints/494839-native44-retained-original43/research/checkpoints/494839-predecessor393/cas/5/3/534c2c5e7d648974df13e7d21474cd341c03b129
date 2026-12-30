import P196.W20ScalarT240.Terminal17SixZeroFutureAlgebra
import P196.W20ScalarT240.MovingColumnDualTrap
import P196.W20ScalarT240.Terminal17PairProfileActual
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

/-! The actual Q19/Q20/Q21 triple supplies the moving20 dual obstruction.
All eight prefix inlets remain the true omitted suffixes of the SAME rows.
The final scalar equality belongs to that identical Q20 word. -/
namespace W20ScalarT240.Terminal17SixZeroFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization
open Terminal17PairProfile Terminal17ThreeFuture
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_head (q : List Nat) (n : Nat) (hn : 0<n) :
    headDigit (q.take n)=headDigit q := by
  cases n with
  | zero => omega
  | succ n => cases q <;> rfl

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem actual_heads
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    headDigit (rows.getD (base+22) [])=18 ∧
    headDigit (rows.getD (base+24) [])=14 ∧
    headDigit (rows.getD (base+25) []) ∈ [6,8] := by
  have h22 := caps_head_domain width rows hc (base+22) (phase_lt base 22 hb (by decide))
  have h24 := caps_head_domain width rows hc (base+24) (phase_lt base 24 hb (by decide))
  have h25 := caps_head_domain width rows hc (base+25) (phase_lt base 25 hb (by decide))
  have d22 : headDomain (base+22)=[18] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have d24 : headDomain (base+24)=[14] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have d25 : headDomain (base+25)=[6,8] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  refine ⟨?_,?_,?_⟩
  · simpa only [d22,List.mem_singleton] using h22
  · simpa only [d24,List.mem_singleton] using h24
  · simpa only [d25] using h25

private theorem phase_next (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) :
    (base+t+1)%240=base+(t+1) := by
  have h : base+t+1<240 := by omega
  rw [Nat.mod_eq_of_lt h]
  omega

private theorem phase_prev20 (base : Nat) : base+20-1=base+19 := by omega

private theorem low_prefix_12159 (l : Nat) (hl : l≤1) :
    (norm [12,15,9] l).2=1 := by
  change (9+(15+(12+l)/10)/10)/10=1
  omega

private theorem bit_cases (e : Fin 2) : e.val=0 ∨ e.val=1 := by
  have eb : e.val<2 := e.isLt
  omega

def ActualSixZeroProfile (rows : List (List Nat)) (base : Nat) : Prop :=
  highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=1 ∧
  highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 3=0 ∧
  highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=1 ∧
  highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=0 ∧
  (rows.getD (base+18) []).take 3=[1,15,12] ∧
  (rows.getD (base+19) []).take 3=[6,7,9] ∧
  (rows.getD (base+20) []).take 3=[12,15,9] ∧
  (rows.getD (base+21) []).take 2=[9,5] ∧
  (rows.getD (base+22) []).take 2=[18,11] ∧
  (rows.getD (base+23) []).take 2=[16,11] ∧
  (rows.getD (base+24) []).take 2=[14,3] ∧
  (rows.getD (base+25) []).take 1=[8]

def ActualCoalescedProfile (rows : List (List Nat)) (base r : Nat) : Prop :=
  highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=1 ∧
  highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 3=0 ∧
  highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=1 ∧
  highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=0 ∧
  (rows.getD (base+18) []).take 3=[1,15,if r=6 then 12 else 17] ∧
  (rows.getD (base+19) []).take 3=[6,7,if r=6 then 9 else 14] ∧
  (rows.getD (base+20) []).take 3=[12,15,9] ∧
  (rows.getD (base+21) []).take 2=[9,5] ∧
  (rows.getD (base+22) []).take 2=[18,11] ∧
  (rows.getD (base+23) []).take 2=[16,11] ∧
  (rows.getD (base+24) []).take 2=[14,3] ∧
  (rows.getD (base+25) []).take 1=[8]

theorem caps_phase17_coalesced_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r])
    (hcases :
      (r=6 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
      (r=8 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1)) :
    ActualCoalescedProfile rows base r := by
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have rb : r≤18 := ports.2.2.1 r (List.mem_of_mem_take (by rw [hentry]; simp))
  have pairentry : (rows.getD (base+17) []).take 2=[10,7] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have pair := caps_phase17_pair_profile width rows hc base hb hw2 7 (by decide) pairentry
  let K : Fin 19 := 7
  let R : Fin 19 := ⟨r,Nat.lt_succ_of_le rb⟩
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 3 (by decide) hw 3 (by decide)
  have q18 : (rows.getD (base+18) []).take 3=row18 K R a := by
    change (rows.getD (base+18) []).take 3=
      (step 17 ((rows.getD (base+17) []).take 3) a.val).take 3 at e17
    simpa only [hentry,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 3 (by decide) hw 3 (by decide)
  have q19 : (rows.getD (base+19) []).take 3=row19 K R a b := by
    change (rows.getD (base+19) []).take 3=
      (step 18 ((rows.getD (base+18) []).take 3) b.val).take 3 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 3 (by decide) hw 3 (by decide)
  have q20 : (rows.getD (base+20) []).take 3=row20 K R a b c := by
    change (rows.getD (base+20) []).take 3=
      (step 19 ((rows.getD (base+19) []).take 3) c.val).take 3 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 3 (by decide) hw 2 (by decide)
  have q21 : (rows.getD (base+21) []).take 2=row21 K R a b c d := by
    change (rows.getD (base+21) []).take 2=
      (step 20 ((rows.getD (base+20) []).take 3) d.val).take 2 at e20
    simpa only [q20,row21] using e20
  obtain ⟨e,ea,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 2 (by decide) hw2 2 (by decide)
  have q22 : (rows.getD (base+22) []).take 2=row22 K R a b c d e := by
    change (rows.getD (base+22) []).take 2=
      (step 21 ((rows.getD (base+21) []).take 2) e.val).take 2 at e21
    simpa only [q21,row22] using e21
  obtain ⟨f,fa,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 2 (by decide) hw2 2 (by decide)
  have q23 : (rows.getD (base+23) []).take 2=row23 K R a b c d e f := by
    change (rows.getD (base+23) []).take 2=
      (step 22 ((rows.getD (base+22) []).take 2) f.val).take 2 at e22
    simpa only [q22,row23] using e22
  obtain ⟨g,ga,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 2 (by decide) hw2 2 (by decide)
  have q24 : (rows.getD (base+24) []).take 2=row24 K R a b c d e f g := by
    change (rows.getD (base+24) []).take 2=
      (step 23 ((rows.getD (base+23) []).take 2) g.val).take 2 at e23
    simpa only [q23,row24] using e23
  obtain ⟨h,ha,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 2 (by decide) hw2 1 (by decide)
  have q25 : (rows.getD (base+25) []).take 1=row25 K R a b c d e f g h := by
    change (rows.getD (base+25) []).take 1=
      (step 24 ((rows.getD (base+24) []).take 2) h.val).take 1 at e24
    simpa only [q24,row25] using e24
  have value17 : (rows.getD (base+17) []).getD 2 0=r := by
    have eq : ((rows.getD (base+17) []).take 3).getD 2 0=r :=
      congrArg (fun q : List Nat => q.getD 2 0) hentry
    rw [take_getD _ 3 2 (by decide)] at eq
    exact eq
  have value19 : (rows.getD (base+19) []).getD 2 0=(row19 K R a b).getD 2 0 := by
    have eq := congrArg (fun q : List Nat => q.getD 2 0) q19
    dsimp only at eq
    rw [take_getD _ 3 2 (by decide)] at eq
    exact eq
  have a_cut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=a.val := aa.symm
  have c_cut : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=c.val := ca.symm
  have rec17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 2
    (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  rw [value17,a_cut] at rec17
  have len19 := (caps_head_data width rows hc (base+19) (phase_lt base 19 hb (by decide))).source_length
  have rec19 := highCarryAt_eq (rows.getD (base+19) []) (scalarCarry (base+19)) 2
    (by rw [len19]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  rw [value19,c_cut] at rec19
  have pairGate : PairProfile K.val ((R.val+a.val)/10)
      (((row19 K R a b).getD 2 0+c.val)/10) := by
    rw [rec17,rec19] at pair
    exact pair
  have heads := actual_heads width rows hc base hb
  have eh22 := congrArg headDigit q22
  have eh24 := congrArg headDigit q24
  have eh25 := congrArg headDigit q25
  rw [take_head _ 2 (by decide)] at eh22 eh24
  rw [take_head _ 1 (by decide)] at eh25
  have finite25 : headDigit (row25 K R a b c d e f g h) ∈ [6,8] := by
    rw [←eh25]
    exact heads.2.2
  have entry : (R.val=6 ∧ a.val=0) ∨ (R.val=8 ∧ a.val=1) := by
    rcases hcases with ⟨hr,ha⟩ | ⟨hr,ha⟩
    · exact Or.inl ⟨hr,a_cut.symm.trans ha⟩
    · exact Or.inr ⟨hr,a_cut.symm.trans ha⟩
  have result := coalesced_future R a b c d e f g h entry pairGate
    (eh22.symm.trans heads.1) (eh24.symm.trans heads.2.1) finite25
  rcases result with ⟨c1,d0,g0,p18,p19,p20,p21,p22,p23,p24,p25⟩
  have lit18 : (rows.getD (base+18) []).take 3=[1,15,if r=6 then 12 else 17] := q18.trans p18
  have lit19 : (rows.getD (base+19) []).take 3=[6,7,if r=6 then 9 else 14] := q19.trans p19
  have lit20 : (rows.getD (base+20) []).take 3=[12,15,9] := q20.trans p20
  have lit21 : (rows.getD (base+21) []).take 2=[9,5] := q21.trans p21
  have cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 3=1 :=
    ca.symm.trans c1
  have cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 3=0 :=
    da.symm.trans d0
  have cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 2=0 :=
    ga.symm.trans g0
  have value20 : (rows.getD (base+20) []).getD 2 0=9 := by
    have eq : ((rows.getD (base+20) []).take 3).getD 2 0=9 :=
      congrArg (fun q : List Nat => q.getD 2 0) lit20
    rw [take_getD _ 3 2 (by decide)] at eq
    exact eq
  have low20 : lowCarryAt (rows.getD (base+20) []) (leftLow (base+20) (cut (base+20))) 3=1 := by
    change (norm ((rows.getD (base+20) []).take 3) (leftLow (base+20) (cut (base+20)))).2=1
    rw [lit20]
    exact low_prefix_12159 _ (leftLow_le_one _ _)
  have len20 := (caps_head_data width rows hc (base+20) (phase_lt base 20 hb (by decide))).source_length
  have prev20 : highDigitAt (rows.getD (base+20) []) (scalarCarry (base+20)) 2=9 := by
    have hd := highDigitAt_eq (rows.getD (base+20) []) (scalarCarry (base+20)) 2
      (by rw [len20]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
    rw [value20,cut20] at hd
    exact hd
  have edge19 : edgeB width (base+20-1)
      (rows.getD (base+19) []) (rows.getD (base+20) [])=true := by
    simpa only [phase_prev20,phase_next base 19 hb (by decide)] using
      (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  have edge20 : edgeB width (base+20)
      (rows.getD (base+20) []) (rows.getD (base+21) [])=true := by
    simpa only [phase_next base 20 hb (by decide)] using
      (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  have clock19 : clock (base+20-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance19 : advance (base+20-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clock20 : clock (base+20)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance20 : advance (base+20)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have e1 : e.val=1 := by
    rcases bit_cases e with e0 | e1
    · have high21 : highCarryAt (rows.getD (base+21) [])
          (scalarCarry ((base+20+1)%240)) (3-1)=0 := by
        simpa only [phase_next base 20 hb (by decide)] using ea.symm.trans e0
      exact False.elim (MovingColumnDualTrap.moving_no_dual_trap
        width (base+20) (rows.getD (base+19) []) (rows.getD (base+20) [])
        (rows.getD (base+21) []) edge19 edge20 clock19 advance19 clock20 advance20
        3 (by decide) hw low20 cut20 high21 prev20)
    · exact e1
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 2=1 :=
    ea.symm.trans e1
  have lit22 : (rows.getD (base+22) []).take 2=[18,11] := by
    simpa only [e1] using q22.trans p22
  have lit23 : (rows.getD (base+23) []).take 2=[16,11] := by
    simpa only [e1] using q23.trans p23
  have lit24 : (rows.getD (base+24) []).take 2=[14,3] := by
    simpa only [e1] using q24.trans p24
  have lit25 : (rows.getD (base+25) []).take 1=[8] := by
    simpa only [e1] using q25.trans p25
  unfold ActualCoalescedProfile
  exact ⟨cut19,cut20,cut21,cut23,lit18,lit19,lit20,lit21,lit22,lit23,lit24,lit25⟩

theorem caps_phase17_coalesced_head25
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r])
    (hcases :
      (r=6 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) ∨
      (r=8 ∧ highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1)) :
    headDigit (rows.getD (base+25) [])=8 := by
  rcases caps_phase17_coalesced_future width rows hc base hb hw r hentry hcases with
    ⟨_,_,_,_,_,_,_,_,_,_,_,h25⟩
  have hh : headDigit ((rows.getD (base+25) []).take 1)=8 :=
    congrArg headDigit h25
  rw [take_head _ 1 (by decide)] at hh
  exact hh

theorem caps_phase17_1076_zero_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,6])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) :
    ActualSixZeroProfile rows base := by
  have h := caps_phase17_coalesced_future width rows hc base hb hw 6 hentry
    (Or.inl ⟨rfl,hcut⟩)
  simpa only [ActualCoalescedProfile,ActualSixZeroProfile,↓reduceIte] using h

theorem caps_phase17_1076_zero_head25
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,6])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=0) :
    headDigit (rows.getD (base+25) [])=8 := by
  exact caps_phase17_coalesced_head25 width rows hc base hb hw 6 hentry (Or.inl ⟨rfl,hcut⟩)

theorem caps_phase17_1078_one_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,8])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) :
    ActualCoalescedProfile rows base 8 := by
  exact caps_phase17_coalesced_future width rows hc base hb hw 8 hentry (Or.inr ⟨rfl,hcut⟩)

theorem caps_phase17_1078_one_head25
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,8])
    (hcut : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3=1) :
    headDigit (rows.getD (base+25) [])=8 := by
  exact caps_phase17_coalesced_head25 width rows hc base hb hw 8 hentry (Or.inr ⟨rfl,hcut⟩)

#print axioms caps_phase17_coalesced_future
#print axioms caps_phase17_1076_zero_future
#print axioms caps_phase17_1076_zero_head25
#print axioms caps_phase17_1078_one_future
#print axioms caps_phase17_1078_one_head25
end W20ScalarT240.Terminal17SixZeroFuture
