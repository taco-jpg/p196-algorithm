import P196.W20ScalarT240.Terminal21FourZeroFifthAlgebra
import P196.W20ScalarT240.Terminal17SixEightElevenFuture

namespace W20ScalarT240.Terminal21FourZeroFifth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤25) : base+t<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [take_getD q n i hi] using value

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

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by omega

private theorem reduced_four_cuts (e f g h : Nat) (q22 q23 q24 q25 : List Nat)
    (p : Terminal21ThirteenLowFourth.ReducedProfile 4 e f g h q22 q23 q24 q25) :
    e=0 ∧ f=0 ∧ g=0 := by
  rcases p.2.2.2 with p | p | p
  · rcases p.1 with s | s <;> omega
  · rcases p.1 with s | s <;> omega
  · rcases p with ⟨choices,gzero,_q23,_q24,_q25⟩
    rcases choices with ⟨_,ezero,fzero,_q22⟩ | s | s
    · exact ⟨ezero,fzero,gzero⟩
    · omega
    · omega

/-- All three quotient gates are the actual depth4 recurrences at21,22,23. -/
theorem caps_phase21_four_fifth_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (q21 : (rows.getD (base+21) []).take 4=[9,5,13,4]) :
    (rows.getD (base+21) []).getD 4 0=0 ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 ∧
    (rows.getD (base+22) []).take 5=[18,11,6,9,0] ∧
    (rows.getD (base+23) []).take 5=[16,11,8,15,9] := by
  have triple : (rows.getD (base+21) []).take 3=[9,5,13] := by
    have cropped : ((rows.getD (base+21) []).take 4).take 3=[9,5,13] :=
      congrArg (List.take 3) q21
    simpa only [List.take_take] using cropped
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  have ports22 := edge_ports width (base+22) _ _
    (actual_edge width rows hc (base+22) (phase_lt base 22 hb (by decide)))
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc (base+23) (phase_lt base 23 hb (by decide)))
  have cut21three : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 3=0 :=
    bit_zero _ (ports21.2.2.2.2.1 3)
      (fun h => Terminal21ThirteenHigh.caps_phase21_thirteen_high_excluded
        width rows hc base hb (Nat.le_trans (by decide) hw) triple h)
  have prior := Terminal21ThirteenLowFourth.caps_phase21_thirteen_low_fourth_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) triple cut21three
  have values := Terminal25TwoValues.caps_phase25_two_values width rows hc base hb
  have reduced : Terminal21ThirteenLowFourth.ActualReducedRows rows base :=
    Terminal21ThirteenLowFourth.profile_reduce _ _ _ _ _ _ _ _ _ prior.1
      (by simpa only [take_getD _ 3 2 (by decide)] using values)
  have value21four : (rows.getD (base+21) []).getD 3 0=4 :=
    take_value _ _ 4 3 (by decide) q21
  change Terminal21ThirteenLowFourth.ReducedProfile
    ((rows.getD (base+21) []).getD 3 0)
    (highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4)
    (highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4)
    (highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4)
    (highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 4)
    ((rows.getD (base+22) []).take 4) ((rows.getD (base+23) []).take 4)
    ((rows.getD (base+24) []).take 4) ((rows.getD (base+25) []).take 3) at reduced
  rw [value21four] at reduced
  have cuts := reduced_four_cuts _ _ _ _ _ _ _ _ reduced
  let x : Nat := (rows.getD (base+21) []).getD 4 0
  have q21five : (rows.getD (base+21) []).take 5=[9,5,13,4,x] := by
    rw [take_succ_getD _ 4
      (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q21]
    rfl
  have xb : x≤18 := ports21.2.2.1 x (List.mem_of_mem_take (by rw [q21five]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 5 (by decide) hw 5 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5 := aa
  have q22 : (rows.getD (base+22) []).take 5=row22 X a := by
    change (rows.getD (base+22) []).take 5=
      (step 21 ((rows.getD (base+21) []).take 5) a.val).take 5 at e21
    rw [q21five] at e21
    exact e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 5 (by decide) hw 5 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5 := ba
  have q23 : (rows.getD (base+23) []).take 5=row23 X a b := by
    change (rows.getD (base+23) []).take 5=
      (step 22 ((rows.getD (base+22) []).take 5) b.val).take 5 at e22
    rw [q22] at e22
    exact e22
  obtain ⟨c,ca,_e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 5 (by decide) hw 5 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5 := ca
  have rec21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 4=
      ((rows.getD (base+21) []).getD 4 0+
        highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [cuts.1,←acut] at rec21
  have gate21 : (X.val+a.val)/10=0 := rec21.symm
  have value22 : (rows.getD (base+22) []).getD 4 0=(row22 X a).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q22
  have rec22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 4=
      ((rows.getD (base+22) []).getD 4 0+
        highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports22.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [cuts.2.1,value22,←bcut] at rec22
  have gate22 : ((row22 X a).getD 4 0+b.val)/10=0 := rec22.symm
  have value23 : (rows.getD (base+23) []).getD 4 0=(row23 X a b).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q23
  have rec23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 4=
      ((rows.getD (base+23) []).getD 4 0+
        highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5)/10 :=
    highCarryAt_eq _ _ 4 (by rw [ports23.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
  rw [cuts.2.2,value23,←ccut] at rec23
  have gate23 : ((row23 X a b).getD 4 0+c.val)/10=0 := rec23.symm
  obtain ⟨xzero,azero,czero,q22zero,q23zero⟩ := zero_next_certificate X a b c gate21 gate22 gate23
  exact ⟨xzero,acut.symm.trans azero,ccut.symm.trans czero,
    q22.trans q22zero,q23.trans q23zero⟩

/-- The delayed reverse digit at the next moving20 column is positive. -/
theorem caps_phase20_one_fifth_positive
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q20 : (rows.getD (base+20) []).take 5=[12,15,9,3,1]) :
    1≤(rows.getD (base+21) []).getD 4 0 := by
  have ports20 := edge_ports width (base+20) _ _
    (actual_edge width rows hc (base+20) (phase_lt base 20 hb (by decide)))
  let x : Nat := (rows.getD (base+20) []).getD 5 0
  have q20six : (rows.getD (base+20) []).take 6=[12,15,9,3,1,x] := by
    rw [take_succ_getD _ 5
      (by rw [ports20.1]; exact Nat.lt_of_lt_of_le (by decide) hw),q20]
    rfl
  have xb : x≤18 := ports20.2.2.1 x (List.mem_of_mem_take (by rw [q20six]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  obtain ⟨d,_dcut,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 6 (by decide) hw 5 (by decide)
  have q21 : (rows.getD (base+21) []).take 5=
      (step 20 [12,15,9,3,1,X.val] d.val).take 5 := by
    change (rows.getD (base+21) []).take 5=
      (step 20 ((rows.getD (base+20) []).take 6) d.val).take 5 at e20
    rw [q20six] at e20
    exact e20
  have positive := moving_twenty_positive X d
  rw [←q21,take_getD _ 5 4 (by decide)] at positive
  exact positive

#print axioms caps_phase21_four_fifth_zero
#print axioms caps_phase20_one_fifth_positive
end W20ScalarT240.Terminal21FourZeroFifth

namespace W20ScalarT240.Terminal17SixEightElevenFuture
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by omega
private theorem below_zero (a : Nat) (ha : a≤0) : a=0 := by omega
private theorem positive_zero_impossible (x : Nat) (hz : x=0) (hp : 1≤x) : False := by omega

private theorem profile_cut_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (a b c d : Fin 2) (p : ActualProfile rows base a b c d) : a.val=1 := by
  rcases bit_cases a.val (Nat.le_of_lt_succ a.isLt) with azero | aone
  · have relation := late_profile_carry _ _ _ _ _ _ _ _ _ p.selected
    have clezero : c.val≤0 := by simpa only [azero] using relation.1
    have czero : c.val=0 := below_zero c.val clezero
    have q20 : (rows.getD (base+20) []).take 5=[12,15,9,3,1] := by
      simpa only [azero,czero,Nat.mul_zero,Nat.add_zero] using p.q20
    have q21 : (rows.getD (base+21) []).take 4=[9,5,13,4] := by
      simpa only [azero,czero,Nat.mul_zero,Nat.add_zero] using p.q21
    have zero := (Terminal21FourZeroFifth.caps_phase21_four_fifth_zero
      width rows hc base hb (Nat.le_trans (by decide) hw) q21).1
    have positive := Terminal21FourZeroFifth.caps_phase20_one_fifth_positive
      width rows hc base hb hw q20
    exact False.elim (positive_zero_impossible _ zero positive)
  · exact aone

/-- The entire actual low phase17 cut5 route is excluded at width>=6. -/
theorem caps_phase17_six_eight_eleven_cut5_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11]) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1 := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase17_six_eight_eleven_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) q17
  exact p.acut.symm.trans (profile_cut_one width rows hc base hb hw a b c d p)

theorem caps_phase17_six_eight_eleven_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q17 : (rows.getD (base+17) []).take 5=[10,7,6,8,11]) :
    ∃ a b c d : Fin 2, ActualProfile rows base a b c d ∧ a.val=1 := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase17_six_eight_eleven_profile
    width rows hc base hb (Nat.le_trans (by decide) hw) q17
  exact ⟨a,b,c,d,p,profile_cut_one width rows hc base hb hw a b c d p⟩

theorem caps_low11_phase13_seven_nine_cut17_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) :
    highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 5=1 := by
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six width rows hc base hb k11 hentry
  obtain ⟨d13,_d13cut,_h13,_h14,_h15,_h17,_q13,_q14,_q15,_q16,q17⟩ :=
    Terminal13LowSevenNine.caps_low11_phase13_seven_nine_future
      width rows hc base hb k11 hentry hfifth hsixth
  exact caps_phase17_six_eight_eleven_cut5_one width rows hc base hb hw q17

#print axioms caps_phase17_six_eight_eleven_cut5_one
#print axioms caps_phase17_six_eight_eleven_high_profile
#print axioms caps_low11_phase13_seven_nine_cut17_one
end W20ScalarT240.Terminal17SixEightElevenFuture
