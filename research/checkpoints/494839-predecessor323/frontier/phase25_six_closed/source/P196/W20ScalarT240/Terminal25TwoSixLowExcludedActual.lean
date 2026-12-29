import P196.W20ScalarT240.Terminal25TwoSixLowExcludedAlgebra
import P196.W20ScalarT240.Terminal29NineFifthActual
import P196.W20ScalarT240.Terminal33OneTenFutureActual

namespace W20ScalarT240.Terminal25TwoSixLowExcluded
open ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤37) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hq : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun t : List Nat => t.getD i 0) hq
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem take_succ_getD (q : List Nat) (n : Nat) (hn : n<q.length) :
    q.take (n+1)=q.take n ++ [q.getD n 0] := by
  induction q generalizing n with
  | nil => simp at hn
  | cons z zs ih =>
      cases n with
      | zero => rfl
      | succ n =>
          exact congrArg (fun p : List Nat => z::p)
            (ih n (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using hn))

private theorem eight_nine_of_large (v r : Nat) (large : ¬v≤7) (low : (v+r)/10=0) :
    v=8 ∨ v=9 := by omega

private theorem under_zero (v r : Nat) (low : (v+r)/10=0) : v≤9 := by omega

private theorem rebase_six (v : Nat) (lower : 4≤v) (upper : v≤9) :
    v-4<6 ∧ v=4+(v-4) := by omega

private theorem no_zero_quotient (v r : Nat) (hv : 10≤v) (eqn : (v+r)/10=0) :
    False := by omega

private theorem incompatible_bounds (v : Nat) (lower : 8≤v) (upper : v≤7) :
    False := by omega

private theorem one_from_six (v z : Nat) (value : v=5+z) (six : v=6) :
    z=1 := by omega

private theorem caps_phase33_eight_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (w : Fin 2)
    (q33 : (rows.getD (base+33) []).take 5=[10,1,1,10,8+w.val])
    (low33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0)
    (low35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=0)
    (low37 : highCarryAt (rows.getD (base+37) []) (scalarCarry (base+37)) 3=0) :
    False := by
  obtain ⟨a,aa,forward33⟩ := caps_forward_prefix width rows hc base hb
    33 (by decide) 5 (by decide) hw5 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 5 := aa
  have q34 : (rows.getD (base+34) []).take 5=upper34 w a := by
    change (rows.getD (base+34) []).take 5=
      (step 33 ((rows.getD (base+33) []).take 5) a.val).take 5 at forward33
    simpa only [q33,upper34] using forward33
  obtain ⟨b,bb,forward34⟩ := caps_forward_prefix width rows hc base hb
    34 (by decide) 5 (by decide) hw5 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+34) []) (scalarCarry (base+34)) 5 := bb
  have q35 : (rows.getD (base+35) []).take 5=upper35 w a b := by
    change (rows.getD (base+35) []).take 5=
      (step 34 ((rows.getD (base+34) []).take 5) b.val).take 5 at forward34
    simpa only [q34,upper35] using forward34
  obtain ⟨c,cc,forward35⟩ := caps_forward_prefix width rows hc base hb
    35 (by decide) 5 (by decide) hw5 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 5 := cc
  have q36 : (rows.getD (base+36) []).take 5=upper36 w a b c := by
    change (rows.getD (base+36) []).take 5=
      (step 35 ((rows.getD (base+35) []).take 5) c.val).take 5 at forward35
    simpa only [q35,upper36] using forward35
  obtain ⟨d,dd,forward36⟩ := caps_forward_prefix width rows hc base hb
    36 (by decide) 5 (by decide) hw5 4 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+36) []) (scalarCarry (base+36)) 5 := dd
  have q37 : (rows.getD (base+37) []).take 4=upper37 w a b c d := by
    change (rows.getD (base+37) []).take 4=
      (step 36 ((rows.getD (base+36) []).take 5) d.val).take 4 at forward36
    simpa only [q36,upper37] using forward36
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  have ports35 := edge_ports width (base+35) _ _
    (actual_edge width rows hc (base+35) (phase_lt base 35 hb (by decide)))
  have ports37 := edge_ports width (base+37) _ _
    (actual_edge width rows hc (base+37) (phase_lt base 37 hb (by decide)))
  have value33 : (rows.getD (base+33) []).getD 4 0=8+w.val :=
    take_value _ _ 5 4 (by decide) q33
  have value35 := take_value _ _ 5 4 (by decide) q35
  have value37 := take_value _ _ 4 3 (by decide) q37
  have rec33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=
      (8+w.val+a.val)/10 := by
    simpa only [value33,acut] using
      highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 4
        (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
  have rec35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=
      ((upper35 w a b).getD 4 0+c.val)/10 := by
    simpa only [value35,ccut] using
      highCarryAt_eq (rows.getD (base+35) []) (scalarCarry (base+35)) 4
        (by rw [ports35.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
  have lower := upper_certificate w a b c d
    (rec33.symm.trans low33) (rec35.symm.trans low35)
  have actualLower : 10≤(rows.getD (base+37) []).getD 3 0 := by
    rw [value37]
    exact lower
  have rec37 := highCarryAt_eq (rows.getD (base+37) []) (scalarCarry (base+37)) 3
    (by rw [ports37.1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw5)
  exact no_zero_quotient _ _ actualLower (rec37.symm.trans low37)

structure UpperProfile (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ a b c d : Fin 2, Terminal33OneTenFuture.ActualProfile rows base a b c d
  upper : (rows.getD (base+33) []).getD 4 0≤7

theorem caps_phase33_one_ten_fifth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw5 : 5≤width)
    (entry : (rows.getD (base+33) []).take 4=[10,1,1,10]) :
    UpperProfile rows base := by
  obtain ⟨A,B,C,D,prior⟩ := Terminal33OneTenFuture.caps_phase33_one_ten_future
    width rows hc base hb entry
  have low33 : highCarryAt (rows.getD (base+33) []) (scalarCarry (base+33)) 4=0 :=
    prior.transport.acut.symm.trans prior.azero
  have low35 : highCarryAt (rows.getD (base+35) []) (scalarCarry (base+35)) 4=0 :=
    prior.transport.ccut.symm.trans prior.czero
  have low37 := prior.late.cut37
  refine {prior := ⟨A,B,C,D,prior⟩,upper := ?_}
  have ports33 := edge_ports width (base+33) _ _
    (actual_edge width rows hc (base+33) (phase_lt base 33 hb (by decide)))
  let v := (rows.getD (base+33) []).getD 4 0
  have raw33 : (rows.getD (base+33) []).take 5=[10,1,1,10,v] := by
    rw [take_succ_getD _ 4
      (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5),entry]
    rfl
  have rec33 := highCarryAt_eq (rows.getD (base+33) []) (scalarCarry (base+33)) 4
    (by rw [ports33.1]; exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
  by_cases small : (rows.getD (base+33) []).getD 4 0≤7
  · exact small
  · have choices := eight_nine_of_large v _ small (rec33.symm.trans low33)
    rcases choices with eight | nine
    · have full : (rows.getD (base+33) []).take 5=[10,1,1,10,8+(0 : Fin 2).val] := by
        simpa only [eight] using raw33
      exact False.elim (caps_phase33_eight_nine_excluded width rows hc base hb hw5 0 full low33 low35 low37)
    · have full : (rows.getD (base+33) []).take 5=[10,1,1,10,8+(1 : Fin 2).val] := by
        simpa only [nine] using raw33
      exact False.elim (caps_phase33_eight_nine_excluded width rows hc base hb hw5 1 full low33 low35 low37)

theorem caps_phase30_high_last_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry : (rows.getD (base+30) []).take 5=[15,4,5,9,9])
    (lower : 4≤(rows.getD (base+30) []).getD 5 0)
    (low30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0) :
    False := by
  have ports30 := edge_ports width (base+30) _ _
    (actual_edge width rows hc (base+30) (phase_lt base 30 hb (by decide)))
  obtain ⟨f,ff,forward30⟩ := caps_forward_prefix width rows hc base hb
    30 (by decide) 6 (by decide) hw6 6 (by decide)
  have fcut : f.val=highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 6 := ff
  let v := (rows.getD (base+30) []).getD 5 0
  have rec30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=
      (v+f.val)/10 := by
    simpa only [fcut] using
      highCarryAt_eq (rows.getD (base+30) []) (scalarCarry (base+30)) 5
        (by rw [ports30.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
  have zero : (v+f.val)/10=0 := rec30.symm.trans low30
  have upper := under_zero v f.val zero
  have rebased := rebase_six v lower upper
  let t : Fin 6 := ⟨v-4,rebased.1⟩
  have value : (rows.getD (base+30) []).getD 5 0=4+t.val := rebased.2
  have full30 : (rows.getD (base+30) []).take 6=[15,4,5,9,9,4+t.val] := by
    rw [take_succ_getD _ 5
      (by rw [ports30.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6),entry,value]
    rfl
  have q31 : (rows.getD (base+31) []).take 6=late31 t f := by
    change (rows.getD (base+31) []).take 6=
      (step 30 ((rows.getD (base+30) []).take 6) f.val).take 6 at forward30
    simpa only [full30,late31] using forward30
  obtain ⟨g,gg,forward31⟩ := caps_forward_prefix width rows hc base hb
    31 (by decide) 6 (by decide) hw6 6 (by decide)
  have gcut : g.val=highCarryAt (rows.getD (base+31) []) (scalarCarry (base+31)) 6 := gg
  have q32 : (rows.getD (base+32) []).take 6=late32 t f g := by
    change (rows.getD (base+32) []).take 6=
      (step 31 ((rows.getD (base+31) []).take 6) g.val).take 6 at forward31
    simpa only [q31,late32] using forward31
  obtain ⟨h,hh,forward32⟩ := caps_forward_prefix width rows hc base hb
    32 (by decide) 6 (by decide) hw6 5 (by decide)
  have hcut : h.val=highCarryAt (rows.getD (base+32) []) (scalarCarry (base+32)) 6 := hh
  have q33 : (rows.getD (base+33) []).take 5=late33 t f g h := by
    change (rows.getD (base+33) []).take 5=
      (step 32 ((rows.getD (base+32) []).take 6) h.val).take 5 at forward32
    simpa only [q32,late33] using forward32
  have gate : (4+t.val+f.val)/10=0 := by
    have rawzero := zero
    change ((rows.getD (base+30) []).getD 5 0+f.val)/10=0 at rawzero
    rw [value] at rawzero
    exact rawzero
  have chosen := late_certificate t f g h gate
  have entry33 : (rows.getD (base+33) []).take 4=[10,1,1,10] := by
    have cropped := congrArg (List.take 4) q33
    have same : (rows.getD (base+33) []).take 4=(late33 t f g h).take 4 := by
      simpa only [List.take_take] using cropped
    exact same.trans chosen.1
  have fifth33 := take_value _ _ 5 4 (by decide) q33
  have lower33 : 8≤(rows.getD (base+33) []).getD 4 0 := by
    rw [fifth33]
    exact chosen.2
  have bounded := caps_phase33_one_ten_fifth_upper width rows hc base hb
    (Nat.le_trans (by decide : 5≤6) hw6) entry33
  exact incompatible_bounds _ lower33 bounded.upper

theorem caps_phase28_twelve_low_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+28) []).take 6=[9,7,13,8,10,12])
    (low29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=0)
    (low30 : highCarryAt (rows.getD (base+30) []) (scalarCarry (base+30)) 5=0) :
    False := by
  have ports28 := edge_ports width (base+28) _ _
    (actual_edge width rows hc (base+28) (phase_lt base 28 hb (by decide)))
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  let v := (rows.getD (base+28) []).getD 6 0
  have raw28 : (rows.getD (base+28) []).take 7=[9,7,13,8,10,12,v] := by
    rw [take_succ_getD _ 6
      (by rw [ports28.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7),entry]
    rfl
  have vb : v≤18 := ports28.2.2.1 v (List.mem_of_mem_take (by rw [raw28]; simp))
  let p : Fin 19 := ⟨v,Nat.lt_succ_of_le vb⟩
  have full28 : (rows.getD (base+28) []).take 7=[9,7,13,8,10,12,p.val] := raw28
  obtain ⟨d,dd,forward28⟩ := caps_forward_prefix width rows hc base hb
    28 (by decide) 7 (by decide) hw7 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 7 := dd
  have q29 : (rows.getD (base+29) []).take 6=entry29 p d := by
    change (rows.getD (base+29) []).take 6=
      (step 28 ((rows.getD (base+28) []).take 7) d.val).take 6 at forward28
    simpa only [full28,entry29] using forward28
  obtain ⟨e,ee,forward29⟩ := caps_forward_prefix width rows hc base hb
    29 (by decide) 6 (by decide) hw6 6 (by decide)
  have ecut : e.val=highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 6 := ee
  have q30 : (rows.getD (base+30) []).take 6=entry30 p d e := by
    change (rows.getD (base+30) []).take 6=
      (step 29 ((rows.getD (base+29) []).take 6) e.val).take 6 at forward29
    simpa only [q29,entry30] using forward29
  have ports29 := edge_ports width (base+29) _ _
    (actual_edge width rows hc (base+29) (phase_lt base 29 hb (by decide)))
  have value29 := take_value _ _ 6 5 (by decide) q29
  have rec29 : highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 5=
      ((entry29 p d).getD 5 0+e.val)/10 := by
    simpa only [value29,ecut] using
      highCarryAt_eq (rows.getD (base+29) []) (scalarCarry (base+29)) 5
        (by rw [ports29.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
  have chosen := entry_certificate p d e (rec29.symm.trans low29)
  have entry30actual : (rows.getD (base+30) []).take 5=[15,4,5,9,9] := by
    have cropped := congrArg (List.take 5) q30
    have same : (rows.getD (base+30) []).take 5=(entry30 p d e).take 5 := by
      simpa only [List.take_take] using cropped
    exact same.trans chosen.1
  have value30 := take_value _ _ 6 5 (by decide) q30
  have lower30 : 4≤(rows.getD (base+30) []).getD 5 0 := by
    rw [value30]
    exact chosen.2
  exact caps_phase30_high_last_excluded width rows hc base hb hw6 entry30actual lower30 low30

theorem caps_phase25_two_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry : (rows.getD (base+25) []).take 6=[8,12,10,1,1,6]) : False := by
  obtain ⟨_hw,a,b,c,d,p⟩ := Terminal29NineFifth.caps_phase25_one_middle_profile
    width rows hc base hb 1 entry
  have picked := middle_six_ports a.val c.val _ p.selected
  have af : a=(1 : Fin 2) := Fin.ext picked.1
  have cf : c=(0 : Fin 2) := Fin.ext picked.2.1
  have q28 := p.q28
  rw [af,cf,middle_six_row b] at q28
  have low := p.low_branch (Or.inl picked.2.2)
  exact caps_phase28_twelve_low_excluded width rows hc base hb hw7 q28 low.2.1 low.2.2.1

theorem caps_low11_phase13_twelve_six_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=11)
    (hcut : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 6=1)
    (heighth : (rows.getD (base+13) []).getD 7 0=12)
    (hninth : (rows.getD (base+13) []).getD 8 0=6)
    (hsix25 : (rows.getD (base+25) []).getD 5 0=6) : False := by
  obtain ⟨hw,prior⟩ := Terminal29NineFifth.caps_low11_phase13_twelve_six_one_middle_profile
    width rows hc base hb k11 hentry hfifth hsixth hcut heighth hninth
  rcases prior.2 with zero | middle
  · have value := take_value _ _ 6 5 (by decide) zero
    change (rows.getD (base+25) []).getD 5 0=0 at value
    exact (by decide : (0 : Nat)≠6) (value.symm.trans hsix25)
  · obtain ⟨z,a,b,c,d,p⟩ := middle
    have value := take_value _ _ 6 5 (by decide) p.q25
    change (rows.getD (base+25) []).getD 5 0=5+z.val at value
    have hz : z.val=1 := one_from_six _ _ value hsix25
    have q25 : (rows.getD (base+25) []).take 6=[8,12,10,1,1,6] := by
      simpa only [hz] using p.q25
    exact caps_phase25_two_six_excluded width rows hc base hb
      (Nat.le_trans (by decide : 7≤11) hw) q25

#print axioms caps_phase33_one_ten_fifth_upper
#print axioms caps_phase30_high_last_excluded
#print axioms caps_phase28_twelve_low_excluded
#print axioms caps_phase25_two_six_excluded
#print axioms caps_low11_phase13_twelve_six_six_excluded
end W20ScalarT240.Terminal25TwoSixLowExcluded
