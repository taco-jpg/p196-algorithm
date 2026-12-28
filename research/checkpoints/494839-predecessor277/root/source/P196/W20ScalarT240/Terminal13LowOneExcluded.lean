import P196.W20ScalarT240.Terminal13LowOneAlgebra
import P196.W20ScalarT240.Terminal13LowFifthActual
import P196.W20ScalarT240.ShiftedColumnTrap
import P196.W20ScalarT240.Terminal21ElevenFourthActual

/-! The original low11 entry cannot use the low13 fifth-one arm.
The decisive trap uses actual rows13/14/15 at the identical cut6; the
remaining actual phase17 return conflicts with the accepted phase21 cover. -/
namespace W20ScalarT240.Terminal13LowOne
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_six_from_five (q : List Nat) (hq : 6≤q.length) :
    q.take 6=q.take 5 ++ [q.getD 5 0] := by
  cases q with
  | nil => simp at hq
  | cons a q =>
    cases q with
    | nil => simp at hq
    | cons b q =>
      cases q with
      | nil => simp at hq
      | cons c q =>
        cases q with
        | nil => simp at hq
        | cons d q =>
          cases q with
          | nil => simp at hq
          | cons e q =>
            cases q with
            | nil => simp at hq
            | cons f q => rfl

private theorem low14_six (l : Nat) (hl : l≤1) :
    (norm [17,12,12,16,3,9] l).2=0 := by
  have hcases : l=0 ∨ l=1 := by omega
  rcases hcases with rfl | rfl <;> rfl

private theorem profile_one (k a b c d e : Nat)
    (q14 q15 q16 q17 : List Nat)
    (hp : Terminal13LowFifth.Profile k 1 a b c d e q14 q15 q16 q17) :
    c=1 ∧ e=1 ∧ q14=[17,12,12,16,3] := by
  rcases hp with p | p | p | p | p | p | p | p | p | p | p | p | p | p | p | p
  · rcases p with ⟨_k,_v,_a,hc,he,q14,_q15,_q16,_q17⟩
    exact ⟨hc,he,q14⟩
  all_goals omega

theorem caps_phase17_107639_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (hentry : (rows.getD (base+17) []).take 5=[10,7,6,3,9])
    (h17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1) :
    False := by
  obtain ⟨a,aa,e17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := aa
  have av : a.val=1 := acut.trans h17
  have q18 : (rows.getD (base+18) []).take 5=row18 := by
    change (rows.getD (base+18) []).take 5=
      (step 17 ((rows.getD (base+17) []).take 5) a.val).take 5 at e17
    simpa only [hentry,av,row18] using e17
  obtain ⟨b,ba,e18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 5 (by decide) hw 5 (by decide)
  have q19 : (rows.getD (base+19) []).take 5=row19 b := by
    change (rows.getD (base+19) []).take 5=
      (step 18 ((rows.getD (base+18) []).take 5) b.val).take 5 at e18
    simpa only [q18,row19] using e18
  obtain ⟨c,ca,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 5 (by decide) hw 5 (by decide)
  have q20 : (rows.getD (base+20) []).take 5=row20 b c := by
    change (rows.getD (base+20) []).take 5=
      (step 19 ((rows.getD (base+19) []).take 5) c.val).take 5 at e19
    simpa only [q19,row20] using e19
  obtain ⟨d,da,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 5 (by decide) hw 4 (by decide)
  have q21raw : (rows.getD (base+21) []).take 4=row21 b c d := by
    change (rows.getD (base+21) []).take 4=
      (step 20 ((rows.getD (base+20) []).take 5) d.val).take 4 at e20
    simpa only [q20,row21] using e20
  have q21 : (rows.getD (base+21) []).take 4=[9,5,11,5+2*b.val+c.val] :=
    q21raw.trans (seventeen_trace b c d).2.2.2
  have q21three : (rows.getD (base+21) []).take 3=[9,5,11] := by
    have h : ((rows.getD (base+21) []).take 4).take 3=[9,5,11] :=
      congrArg (fun q : List Nat => q.take 3) q21
    simpa only [List.take_take] using h
  have fourth : (rows.getD (base+21) []).getD 3 0=5+2*b.val+c.val := by
    have h : ((rows.getD (base+21) []).take 4).getD 3 0=5+2*b.val+c.val :=
      congrArg (fun q : List Nat => q.getD 3 0) q21
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have cover := Terminal21ElevenFourth.caps_phase21_eleven_fourth_cover
    width rows hc base hb (by omega) q21three
  rw [fourth] at cover
  rcases cover with p | p <;> omega

theorem caps_phase14_low_one_tail_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q14five : (rows.getD (base+14) []).take 5=[17,12,12,16,3])
    (h15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 5=1)
    (h17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 4=1) :
    False := by
  have ports14 := edge_ports width (base+14) _ _
    (actual_edge width rows hc (base+14) (by omega))
  let z := (rows.getD (base+14) []).getD 5 0
  have q14six0 : (rows.getD (base+14) []).take 6=[17,12,12,16,3,z] := by
    rw [take_six_from_five _ (by rw [ports14.1]; exact hw),q14five]
    rfl
  have zb : z≤18 := ports14.2.2.1 z
    (List.mem_of_mem_take (by rw [q14six0]; simp))
  let Z : Fin 19 := ⟨z,by omega⟩
  have q14six : (rows.getD (base+14) []).take 6=[17,12,12,16,3,Z.val] := q14six0
  obtain ⟨a,aa,e14⟩ := caps_forward_prefix width rows hc base hb
    14 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6 := aa
  have q15 : (rows.getD (base+15) []).take 6=middle15 Z a := by
    change (rows.getD (base+15) []).take 6=
      (step 14 ((rows.getD (base+14) []).take 6) a.val).take 6 at e14
    simpa only [q14six,middle15] using e14
  obtain ⟨b,ba,e15⟩ := caps_forward_prefix width rows hc base hb
    15 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6 := ba
  have q16 : (rows.getD (base+16) []).take 6=middle16 Z a b := by
    change (rows.getD (base+16) []).take 6=
      (step 15 ((rows.getD (base+15) []).take 6) b.val).take 6 at e15
    simpa only [q15,middle16] using e15
  obtain ⟨c,ca,e16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 6 (by decide) hw 5 (by decide)
  have q17 : (rows.getD (base+17) []).take 5=middle17 Z a b c := by
    change (rows.getD (base+17) []).take 5=
      (step 16 ((rows.getD (base+16) []).take 6) c.val).take 5 at e16
    simpa only [q16,middle17] using e16
  have ports15 := edge_ports width (base+15) _ _
    (actual_edge width rows hc (base+15) (by omega))
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (by omega))
  let d0 := highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5
  have db : d0≤1 := ports17.2.2.2.2.1 5
  let D : Fin 2 := ⟨d0,by omega⟩
  have dcut : D.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5 := rfl
  have rec15 := highCarryAt_eq (rows.getD (base+15) []) (scalarCarry (base+15)) 5
    (by rw [ports15.1]; omega)
  rw [←bcut] at rec15
  have gate15 : ((middle15 Z a).getD 5 0+b.val)/10=1 := by
    rw [←q15,take_getD _ 6 5 (by decide)]
    exact rec15.symm.trans h15
  have rec17 := highCarryAt_eq (rows.getD (base+17) []) (scalarCarry (base+17)) 4
    (by rw [ports17.1]; omega)
  rw [←dcut] at rec17
  have gate17 : ((middle17 Z a b c).getD 4 0+D.val)/10=1 := by
    rw [←q17,take_getD _ 5 4 (by decide)]
    exact rec17.symm.trans h17
  have forced := sixth_necessity Z a b c D gate15 gate17
  have Zeq : Z=(9 : Fin 19) := Fin.ext forced.1
  have aeq : a=(1 : Fin 2) := Fin.ext forced.2
  rw [forced.1] at q14six
  have value14 : (rows.getD (base+14) []).getD 5 0=9 := by
    have h : ((rows.getD (base+14) []).take 6).getD 5 0=9 :=
      congrArg (fun q : List Nat => q.getD 5 0) q14six
    rw [take_getD _ 6 5 (by decide)] at h
    exact h
  have high14 : highCarryAt (rows.getD (base+14) []) (scalarCarry (base+14)) 6=1 :=
    acut.symm.trans forced.2
  have bzero : b.val=0 := by
    have bb := b.isLt
    have bits : b.val=0 ∨ b.val=1 := by omega
    rcases bits with hz | ho
    · exact hz
    · have low14 : lowCarryAt (rows.getD (base+14) [])
          (leftLow (base+14) (cut (base+14))) 6=0 := by
        change (norm ((rows.getD (base+14) []).take 6)
          (leftLow (base+14) (cut (base+14)))).2=0
        rw [q14six]
        exact low14_six _ (leftLow_le_one _ _)
      have digit14 : highDigitAt (rows.getD (base+14) []) (scalarCarry (base+14)) 5=0 := by
        have h := highDigitAt_eq (rows.getD (base+14) []) (scalarCarry (base+14)) 5
          (by rw [ports14.1]; omega)
        rw [value14,high14] at h
        exact h
      have high15 : highCarryAt (rows.getD (base+15) []) (scalarCarry (base+15)) 6=1 :=
        bcut.symm.trans ho
      have prev : base+14-1=base+13 := by omega
      have mod13 : (base+13+1)%240=base+14 := by omega
      have mod14 : (base+14+1)%240=base+15 := by omega
      have edge13 : edgeB width (base+13) (rows.getD (base+13) []) (rows.getD (base+14) [])=true := by
        simpa only [mod13] using actual_edge width rows hc (base+13) (by omega)
      have edge14 : edgeB width (base+14) (rows.getD (base+14) []) (rows.getD (base+15) [])=true := by
        simpa only [mod14] using actual_edge width rows hc (base+14) (by omega)
      have contra := ShiftedColumnTrap.shifted_no_trap width (base+14)
        (rows.getD (base+13) []) (rows.getD (base+14) []) (rows.getD (base+15) [])
        (by simpa only [prev] using edge13) edge14
        (by rw [prev]; rcases hb with rfl | rfl | rfl <;> decide)
        (by rw [prev]; rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        (by rcases hb with rfl | rfl | rfl <;> decide)
        6 (by decide) hw low14 high14
        (by simpa only [mod14] using high15) digit14
      exact False.elim contra
  have beq : b=(0 : Fin 2) := Fin.ext bzero
  rw [Zeq,aeq,beq] at q17 gate17
  have q17five : (rows.getD (base+17) []).take 5=[10,7,6,3,9] :=
    q17.trans (middle_zero_trace c).2.2
  rw [(middle_zero_trace c).2.2] at gate17
  change (9+D.val)/10=1 at gate17
  have dv : D.val=1 := by have h := D.isLt; omega
  have high17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1 :=
    dcut.symm.trans dv
  exact caps_phase17_107639_high_excluded width rows hc base hb (by omega) q17five high17

theorem caps_phase13_low_one_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hone : (rows.getD (base+13) []).getD 4 0=1) : False := by
  obtain ⟨k,v,a,b,c,d,e,_ka,vv,_aa,_ba,ca,_da,ea,_q13,p⟩ :=
    Terminal13LowFifth.caps_phase13_low_fifth_profile
      width rows hc base hb (by omega) k11 hentry
  have vv1 : v.val=1 := vv.trans hone
  rw [vv1] at p
  obtain ⟨cv,ev,q14⟩ := profile_one k.val a.val b.val c.val d.val e.val _ _ _ _ p
  exact caps_phase14_low_one_tail_excluded width rows hc base hb hw q14
    (ca.symm.trans cv) (ea.symm.trans ev)

#print axioms caps_phase17_107639_high_excluded
#print axioms caps_phase14_low_one_tail_excluded
#print axioms caps_phase13_low_one_excluded
end W20ScalarT240.Terminal13LowOne
