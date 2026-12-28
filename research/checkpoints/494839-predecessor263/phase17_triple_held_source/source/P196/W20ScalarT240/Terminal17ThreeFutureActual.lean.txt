import P196.W20ScalarT240.Terminal17ThreeFutureAlgebra
import P196.W20ScalarT240.Terminal17PairProfileActual
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.ColumnNormalization

/-! Eight edges of the SAME actual row sequence. The accepted headDomain
at phase25 already retains both exceptional alternatives through the
phase28 anchor. No new forward query or identification of bases is used. -/
namespace W20ScalarT240.Terminal17ThreeFuture
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary ColumnNormalization Terminal17PairProfile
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

theorem caps_phase17_triple_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (k r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,k,r]) :
    TripleProfile k r
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤3) hw
  have ports := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have kb : k≤18 := ports.2.2.1 k (List.mem_of_mem_take (by rw [hentry]; simp))
  have rb : r≤18 := ports.2.2.1 r (List.mem_of_mem_take (by rw [hentry]; simp))
  have pairentry : (rows.getD (base+17) []).take 2=[10,k] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have pair := caps_phase17_pair_profile width rows hc base hb hw2 k kb pairentry
  let K : Fin 19 := ⟨k,Nat.lt_succ_of_le kb⟩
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
  have result := future_certificate K R a b c d e f g h pairGate
    (eh22.symm.trans heads.1) (eh24.symm.trans heads.2.1) finite25
  change TripleProfile k r a.val at result
  rw [a_cut]
  exact result

theorem caps_phase17_seven_third_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (r : Nat) (hentry : (rows.getD (base+17) []).take 3=[10,7,r]) :
    SevenProfile r
      (highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 3) := by
  exact seven_projection r _ (caps_phase17_triple_profile width rows hc base hb hw 7 r hentry)

theorem caps_phase17_107_five_seven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (r : Nat) (hr : r=5 ∨ r=7)
    (hentry : (rows.getD (base+17) []).take 3=[10,7,r]) : False := by
  have profile := caps_phase17_seven_third_profile width rows hc base hb hw r hentry
  rcases profile with ⟨values,_⟩ | ⟨values,_⟩ <;> omega

#print axioms caps_phase17_triple_profile
#print axioms caps_phase17_seven_third_profile
#print axioms caps_phase17_107_five_seven_excluded
end W20ScalarT240.Terminal17ThreeFuture
