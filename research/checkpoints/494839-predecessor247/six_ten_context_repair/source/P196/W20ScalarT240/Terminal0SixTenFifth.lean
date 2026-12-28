import P196.W20ScalarT240.Terminal0SixTenFifthAlgebra
import P196.W20ScalarT240.Terminal5SevenSecond
import P196.W20ScalarT240.ColumnNormalization

/-! SAME-row early173610 carry restrictions.
Each phase uses its own actual omitted suffix; no rows at different bases are identified. -/
namespace W20ScalarT240.Terminal0SixTenFifth
open ExceptionalPrefix ActualPrefixForward Terminal76Boundary
open PrefixNextBaseTransport Terminal5SevenSecond ColumnNormalization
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

theorem caps_phase5_nine_cut2
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 2≤width)
    (hentry : (rows.getD (base+5) []).take 2=[7,9]) :
    highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 2=1 := by
  have nine_gate : ∀ c : Nat, c≤1 → 14+(9+c)/10=15 → c=1 := by
    clear hc hb hw hentry
    intro c cb he
    omega
  obtain ⟨c5,c5_actual,e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 2 (by decide) hw 2 (by decide)
  have c5b : c5.val≤1 := Nat.le_of_lt_succ c5.isLt
  have q6 : (rows.getD (base+6) []).take 2=
      [14+(9+c5.val)/10,9%10+(9+c5.val)%10] := by
    change (rows.getD (base+6) []).take 2=
      (step 5 ((rows.getD (base+5) []).take 2) c5.val).take 2 at e5
    rw [hentry,step5_7 9 c5.val (by decide) c5b] at e5
    exact e5
  have hd6 := caps_head_domain width rows hc (base+6)
    (by rcases hb with rfl | rfl | rfl <;> decide)
  have dom6 : headDomain (base+6)=[15] := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have actual6 : headDigit (rows.getD (base+6) [])=15 := by
    simpa only [dom6,List.mem_singleton] using hd6
  have out6 : headDigit ((rows.getD (base+6) []).take 2)=14+(9+c5.val)/10 :=
    congrArg headDigit q6
  rw [take_head _ 2 (by decide)] at out6
  exact c5_actual.symm.trans (nine_gate c5.val c5b (out6.symm.trans actual6))

#print axioms caps_phase5_nine_cut2

theorem caps_phase5_nine_third_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 3≤width)
    (n : Nat) (hentry : (rows.getD (base+5) []).take 3=[7,9,n]) : 9≤n := by
  have lower_gate : ∀ n c : Nat, c≤1 → (n+c)/10=1 → 9≤n := by
    clear hc hb hw hentry
    intro n c cb he
    omega
  have pair : (rows.getD (base+5) []).take 2=[7,9] := by
    have h := congrArg (fun q : List Nat => q.take 2) hentry
    simpa only [List.take_take] using h
  have cut2 := caps_phase5_nine_cut2 width rows hc base hb
    (Nat.le_trans (by decide : 2≤3) hw) pair
  obtain ⟨c5,c5_actual,_e5⟩ := caps_forward_prefix width rows hc base hb
    5 (by decide) 3 (by decide) hw 3 (by decide)
  have cb : c5.val≤1 := Nat.le_of_lt_succ c5.isLt
  have value : (rows.getD (base+5) []).getD 2 0=n := by
    have h : ((rows.getD (base+5) []).take 3).getD 2 0=n :=
      congrArg (fun q : List Nat => q.getD 2 0) hentry
    rw [take_getD _ 3 2 (by decide)] at h
    exact h
  have len5 := (caps_head_data width rows hc (base+5)
    (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have rec := highCarryAt_eq (rows.getD (base+5) []) (scalarCarry (base+5)) 2
    (by rw [len5]; exact Nat.lt_of_lt_of_le (by decide : 2<3) hw)
  have cut3 : highCarryAt (rows.getD (base+5) []) (scalarCarry (base+5)) 3=c5.val :=
    c5_actual.symm
  rw [value,cut3] at rec
  exact lower_gate n c5.val cb (rec.symm.trans cut2)

#print axioms caps_phase5_nine_third_lower

theorem caps_base_173610_low_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (x : Nat) (hx : x≤8)
    (hentry : (rows.getD base []).take 5=[17,3,6,10,x]) :
    highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 3=0 ∧
    (x=4 → highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 4=1) ∧
    (x=8 → highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 4=0) := by
  have low_z : ∀ u a : Nat, u≤8 → a≤1 →
      (u+1)%10+(u+a)/10=u+1 ∧ u+1≤9 := by
    clear hc hb hw hx hentry
    intro u a hu ha
    omega
  have quotient_bound : ∀ u a : Nat, u≤18 → a≤1 → (u+a)/10≤1 := by
    clear hc hb hw hx hentry
    intro u a hu ha
    omega
  have two_mods_bound : ∀ u a : Nat, u%10+(u+a)%10≤18 := by
    clear hc hb hw hx hentry
    intro u a
    have first : u%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt u (by decide))
    have second : (u+a)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt (u+a) (by decide))
    exact Nat.add_le_add first second
  have add_mod_div_bound : ∀ u a k : Nat, u≤18 → a≤1 →
      (u+1)%10+k+(u+a)/10≤10+k := by
    clear hc hb hw hx hentry
    intro u a k hu ha
    have rem : (u+1)%10≤9 := Nat.le_of_lt_succ (Nat.mod_lt (u+1) (by decide))
    have quo : (u+a)/10≤1 := by omega
    omega
  have second_bound : ∀ s g : Nat, s≤1 → g≤1 → 9+2*s+g≤18 := by
    clear hc hb hw hx hentry
    intro s g hs hg
    omega
  obtain ⟨c0,_c0_actual,e0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 5 (by decide) hw 4 (by decide)
  have c0b : c0.val≤1 := Nat.le_of_lt_succ c0.isLt
  let z := (x+1)%10+(x+c0.val)/10
  have z9 : z≤9 := by
    have hz := low_z x c0.val hx c0b
    exact Nat.le_trans (Nat.le_of_eq hz.1) hz.2
  have zb : z≤18 := Nat.le_trans z9 (by decide)
  have q1 : (rows.getD (base+1) []).take 4=[11,9,7,z] := by
    change (rows.getD (base+1) []).take 4=
      (step 0 ((rows.getD base []).take 5) c0.val).take 4 at e0
    rw [hentry,step0_173610 x c0.val (Nat.le_trans hx (by decide)) c0b] at e0
    exact e0
  obtain ⟨c1,c1_actual,e1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
  have c1b : c1.val≤1 := Nat.le_of_lt_succ c1.isLt
  let s := (z+c1.val)/10
  let y := z%10+(z+c1.val)%10
  have sb : s≤1 := quotient_bound z c1.val zb c1b
  have yb : y≤18 := two_mods_bound z c1.val
  have q2 : (rows.getD (base+2) []).take 4=[3,9,15+s,y] := by
    change (rows.getD (base+2) []).take 4=
      (step 1 ((rows.getD (base+1) []).take 4) c1.val).take 4 at e1
    rw [q1,step1_1197 z c1.val zb c1b] at e1
    exact e1
  obtain ⟨c2,_c2_actual,e2⟩ := caps_forward_prefix width rows hc base hb
    2 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
  have c2b : c2.val≤1 := Nat.le_of_lt_succ c2.isLt
  let r := (y+1)%10+5+s+(y+c2.val)/10
  have rb : r≤18 := by
    have bound : r≤10+(5+s) := by
      simpa only [r,Nat.add_assoc] using add_mod_div_bound y c2.val (5+s) yb c2b
    have upper : 10+(5+s)≤18 :=
      Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add_left sb 5) 10) (by decide)
    exact Nat.le_trans bound upper
  have q3 : (rows.getD (base+3) []).take 4=[9,13,5+s,r] := by
    change (rows.getD (base+3) []).take 4=
      (step 2 ((rows.getD (base+2) []).take 4) c2.val).take 4 at e2
    rw [q2,step2_3915 s y c2.val sb yb c2b] at e2
    exact e2
  obtain ⟨c3,_c3_actual,e3⟩ := caps_forward_prefix width rows hc base hb
    3 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 4 (by decide)
  have c3b : c3.val≤1 := Nat.le_of_lt_succ c3.isLt
  let g := (r+c3.val)/10
  let v := r%10+(r+c3.val)%10
  have gb : g≤1 := quotient_bound r c3.val rb c3b
  have vb : v≤18 := two_mods_bound r c3.val
  have q4 : (rows.getD (base+4) []).take 4=[0,7,11+2*s+g,v] := by
    change (rows.getD (base+4) []).take 4=
      (step 3 ((rows.getD (base+3) []).take 4) c3.val).take 4 at e3
    rw [q3,step3_9135 s r c3.val sb rb c3b] at e3
    exact e3
  obtain ⟨c4,_c4_actual,e4⟩ := caps_forward_prefix width rows hc base hb
    4 (by decide) 4 (by decide) (Nat.le_trans (by decide : 4≤5) hw) 3 (by decide)
  have c4b : c4.val≤1 := Nat.le_of_lt_succ c4.isLt
  let n := (v+1)%10+1+2*s+g+(v+c4.val)/10
  have q5 : (rows.getD (base+5) []).take 3=[7,9+2*s+g,n] := by
    change (rows.getD (base+5) []).take 3=
      (step 4 ((rows.getD (base+4) []).take 4) c4.val).take 3 at e4
    rw [q4,step4_0711 s g v c4.val sb gb vb c4b] at e4
    exact e4
  have pair5 : (rows.getD (base+5) []).take 2=[7,9+2*s+g] := by
    have h := congrArg (fun q : List Nat => q.take 2) q5
    simpa only [List.take_take] using h
  have cover := caps_phase5_seven_second_cover width rows hc base hb
    (Nat.le_trans (by decide : 2≤5) hw) (9+2*s+g) (second_bound s g sb gb) pair5
  have s0 : s=0 := phase5_pair_gate s g sb gb cover
  have value1 : (rows.getD (base+1) []).getD 3 0=z := by
    have h : ((rows.getD (base+1) []).take 4).getD 3 0=z :=
      congrArg (fun q : List Nat => q.getD 3 0) q1
    rw [take_getD _ 4 3 (by decide)] at h
    exact h
  have len1 := (caps_head_data width rows hc (base+1)
    (by rcases hb with rfl | rfl | rfl <;> decide)).source_length
  have rec1 := highCarryAt_eq (rows.getD (base+1) []) (scalarCarry (base+1)) 3
    (by rw [len1]; exact Nat.lt_of_lt_of_le (by decide : 3<5) hw)
  have cut14 : highCarryAt (rows.getD (base+1) []) (scalarCarry (base+1)) 4=c1.val :=
    c1_actual.symm
  rw [value1,cut14] at rec1
  refine ⟨rec1.trans s0,?_,?_⟩
  · intro hx4
    have hz4 : z=(4+1)%10+(4+c0.val)/10 := by
      simp only [z,hx4]
    have chain := four_chain c0.val c1.val c2.val c3.val c4.val z s y r g v n
      c0b c1b c2b c3b c4b hz4 rfl rfl rfl rfl rfl rfl
    have nine : (rows.getD (base+5) []).take 3=[7,9,n] := by
      simpa only [s0,chain.1] using q5
    have lower := caps_phase5_nine_third_lower width rows hc base hb
      (Nat.le_trans (by decide : 3≤5) hw) n nine
    exact c1_actual.symm.trans (four_inlet_gate c1.val c3.val n c1b c3b chain.2 lower)
  · intro hx8
    have zero : ((8+1)%10+(8+c0.val)/10+c1.val)/10=0 := by
      simpa only [s,z,hx8] using s0
    exact c1_actual.symm.trans (eight_inlet_gate c0.val c1.val c0b c1b zero)

#print axioms caps_base_173610_low_fifth_profile

theorem caps_next_base_173610_low_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (x : Nat) (hx : x≤8)
    (hentry : (rows.getD ((base+80)%240) []).take 5=[17,3,6,10,x]) :
    highCarryAt (rows.getD (nextBase base+1) []) (scalarCarry (nextBase base+1)) 3=0 ∧
    (x=4 → highCarryAt (rows.getD (nextBase base+1) []) (scalarCarry (nextBase base+1)) 4=1) ∧
    (x=8 → highCarryAt (rows.getD (nextBase base+1) []) (scalarCarry (nextBase base+1)) 4=0) := by
  exact caps_base_173610_low_fifth_profile width rows hc (nextBase base)
    (nextBase_allowed base hb) hw x hx hentry

#print axioms caps_next_base_173610_low_fifth_profile
end W20ScalarT240.Terminal0SixTenFifth
