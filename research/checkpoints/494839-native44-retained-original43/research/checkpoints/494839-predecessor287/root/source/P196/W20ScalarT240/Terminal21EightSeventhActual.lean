import P196.W20ScalarT240.Terminal21EightSeventhAlgebra
import P196.W20ScalarT240.Terminal21EightTenTailActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal21EightSeventh
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)


private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤28) : base+t<240 := by omega


private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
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


private theorem next_phase (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤24) :
    (base+t+1)%240=base+(t+1) := by omega

private theorem previous22 (base : Nat) : base+22-1=base+21 := by omega

private theorem bit_values (c : Fin 2) : c.val=0 ∨ c.val=1 := by
  have bound := c.isLt
  omega

private theorem low_seven (l : Nat) (hl : l≤1) :
    (norm [18,11,6,18,0,18,9] l).2=1 := by
  have bits : l=0 ∨ l=1 := by omega
  rcases bits with rfl | rfl <;> decide

private theorem old_eight_cuts (a b c d q : Nat)
    (h : Terminal21EightTenTail.HighSixthCases 8 a b c d q) :
    a=1 ∧ c=0 ∧ d=1 ∧ q=0 := by
  rcases h with h | h | h | h | h | h <;> omega

theorem caps_phase22_eighteen_nine_dual_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+22) []).take 7=[18,11,6,18,0,18,9])
    (cut22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=0) :
    False := by
  have next21 := next_phase base 21 hb (by decide)
  have next22 := next_phase base 22 hb (by decide)
  have edge21 : edgeB width (base+21) (rows.getD (base+21) [])
      (rows.getD (base+22) [])=true := by
    simpa only [next21] using
      actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide))
  have edge22 : edgeB width (base+22) (rows.getD (base+22) [])
      (rows.getD (base+23) [])=true := by
    simpa only [next22] using
      actual_edge width rows hc (base+22) (phase_lt base 22 hb (by decide))
  have ports22 := edge_ports width (base+22) _ _ edge22
  have lo : lowCarryAt (rows.getD (base+22) [])
      (leftLow (base+22) (cut (base+22))) 7=1 := by
    change (norm ((rows.getD (base+22) []).take 7)
      (leftLow (base+22) (cut (base+22)))).2=1
    rw [hpref]
    exact low_seven _ (leftLow_le_one _ _)
  have value22 : (rows.getD (base+22) []).getD 6 0=9 :=
    take_value _ _ 7 6 (by decide) hpref
  have digit := highDigitAt_eq (rows.getD (base+22) [])
    (scalarCarry (base+22)) 6
    (by rw [ports22.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
  have prev : highDigitAt (rows.getD (base+22) [])
      (scalarCarry (base+22)) 6=9 := by
    simpa only [value22,cut22] using digit
  have clock21 : clock (base+21)=0 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance21 : advance (base+21)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clock22 : clock (base+22)=1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have advance22 : advance (base+22)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+22)
    (rows.getD (base+21) []) (rows.getD (base+22) []) (rows.getD (base+23) [])
    (by simpa only [previous22] using edge21) edge22
    (by simpa only [previous22] using clock21)
    (by simpa only [previous22] using advance21) clock22 advance22
    7 (by decide) hw lo cut22
    (by simpa only [next22] using cut23) prev

structure SeventhProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ z : Fin 19, ∃ A B C D : Fin 2, ∃ q : Fin 19, ∃ E F G H : Fin 2,
    Terminal21EightTenTail.TailActualProfile rows base z A B C D ∧
    Terminal21EightTenTail.FifthActualProfile rows base q E F G H ∧
    (6≤z.val → Terminal21EightTenTail.HighSixthCases z.val A.val B.val C.val D.val q.val) ∧
    z.val=8
  xval : x.val=(rows.getD (base+21) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7
  bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7
  ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7
  dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7
  cut21six : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1
  cut23six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0
  cut24six : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=1
  q21 : (rows.getD (base+21) []).take 7=[9,5,13,8,10,8,x.val]
  q22 : (rows.getD (base+22) []).take 7=seven22 x a
  q23 : (rows.getD (base+23) []).take 7=seven23 x a b
  q24 : (rows.getD (base+24) []).take 7=seven24 x a b c
  q25 : (rows.getD (base+25) []).take 6=six25 x a b c d
  gate21 : (x.val+a.val)/10=1
  gate23 : ((seven23 x a b).getD 6 0+c.val)/10=0
  gate24 : ((seven24 x a b c).getD 6 0+d.val)/10=1
  before_trap : BeforeTrap x a b c d
  selected : Selected x.val a.val b.val c.val d.val
    ((rows.getD (base+25) []).getD 5 0)

theorem caps_phase21_ten_eight_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, SeventhProfile rows base x a b c d := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  obtain ⟨z,A,B,C,D,q,E,F,G,H,old,fifth,old_selected⟩ :=
    Terminal21EightTenTail.caps_phase21_ten_tail_profile
      width rows hc base hb hw6 hpref cut21 cut23 cut24
  have zz : z.val=8 := old.zval.trans hz
  have lower : 6≤z.val := by rw [zz]; decide
  have old_case : Terminal21EightTenTail.HighSixthCases
      8 A.val B.val C.val D.val q.val := by
    simpa only [zz] using old_selected lower
  have old_cuts := old_eight_cuts A.val B.val C.val D.val q.val old_case
  have cut21six : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6=1 :=
    old.acut.symm.trans old_cuts.1
  have cut23six : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 6=0 :=
    old.ccut.symm.trans old_cuts.2.1
  have cut24six : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6=1 :=
    old.dcut.symm.trans old_cuts.2.2.1
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc _ (phase_lt base 21 hb (by decide)))
  have lt6 : 6<width := Nat.lt_of_lt_of_le (by decide : 6<7) hw
  have q21six : (rows.getD (base+21) []).take 6=[9,5,13,8,10,8] := by
    simpa only [zz] using old.q21
  let x0 := (rows.getD (base+21) []).getD 6 0
  have q21seven : (rows.getD (base+21) []).take 7=[9,5,13,8,10,8,x0] := by
    calc
      _ = (rows.getD (base+21) []).take 6 ++ [x0] :=
        take_succ_getD _ 6 (by rw [ports21.1]; exact lt6)
      _ = [9,5,13,8,10,8,x0] :=
        congrArg (fun s : List Nat => s ++ [x0]) q21six
  have xb : x0≤18 := ports21.2.2.1 x0
    (List.mem_of_mem_take (by rw [q21seven]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xval : x.val=(rows.getD (base+21) []).getD 6 0 := rfl
  have q21 : (rows.getD (base+21) []).take 7=[9,5,13,8,10,8,x.val] := q21seven
  obtain ⟨a,aa,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7 := aa
  have q22 : (rows.getD (base+22) []).take 7=seven22 x a := by
    change (rows.getD (base+22) []).take 7=
      (step 21 ((rows.getD (base+21) []).take 7) a.val).take 7 at e21
    simpa only [q21,seven22] using e21
  obtain ⟨b,ba,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7 := ba
  have q23 : (rows.getD (base+23) []).take 7=seven23 x a b := by
    change (rows.getD (base+23) []).take 7=
      (step 22 ((rows.getD (base+22) []).take 7) b.val).take 7 at e22
    simpa only [q22,seven23] using e22
  obtain ⟨c,ca,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 7 (by decide) hw 7 (by decide)
  have ccut : c.val=highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7 := ca
  have q24 : (rows.getD (base+24) []).take 7=seven24 x a b c := by
    change (rows.getD (base+24) []).take 7=
      (step 23 ((rows.getD (base+23) []).take 7) c.val).take 7 at e23
    simpa only [q23,seven24] using e23
  obtain ⟨d,da,e24⟩ := caps_forward_prefix width rows hc base hb
    24 (by decide) 7 (by decide) hw 6 (by decide)
  have dcut : d.val=highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 7 := da
  have q25 : (rows.getD (base+25) []).take 6=six25 x a b c d := by
    change (rows.getD (base+25) []).take 6=
      (step 24 ((rows.getD (base+24) []).take 7) d.val).take 6 at e24
    simpa only [q24,six25] using e24
  have rec21 := highCarryAt_eq (rows.getD (base+21) [])
    (scalarCarry (base+21)) 6 (by rw [ports21.1]; exact lt6)
  rw [←xval,←acut] at rec21
  have gate21 : (x.val+a.val)/10=1 := rec21.symm.trans cut21six
  have ports23 := edge_ports width (base+23) _ _
    (actual_edge width rows hc _ (phase_lt base 23 hb (by decide)))
  have value23 : (rows.getD (base+23) []).getD 6 0=(seven23 x a b).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q23
  have rec23 := highCarryAt_eq (rows.getD (base+23) [])
    (scalarCarry (base+23)) 6 (by rw [ports23.1]; exact lt6)
  rw [value23,←ccut] at rec23
  have gate23 : ((seven23 x a b).getD 6 0+c.val)/10=0 := rec23.symm.trans cut23six
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc _ (phase_lt base 24 hb (by decide)))
  have value24 : (rows.getD (base+24) []).getD 6 0=(seven24 x a b c).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q24
  have rec24 := highCarryAt_eq (rows.getD (base+24) [])
    (scalarCarry (base+24)) 6 (by rw [ports24.1]; exact lt6)
  rw [value24,←dcut] at rec24
  have gate24 : ((seven24 x a b c).getD 6 0+d.val)/10=1 := rec24.symm.trans cut24six
  have checked := certificate x a b c d gate21 gate23 gate24
  have value25 : (rows.getD (base+25) []).getD 5 0=(six25 x a b c d).getD 5 0 :=
    take_value _ _ 6 5 (by decide) q25
  have selected : Selected x.val a.val b.val c.val d.val
      ((rows.getD (base+25) []).getD 5 0) := by
    rcases checked with
      ⟨xx,az,cz,do_,_r22,_r23,_r24,r25⟩ |
      ⟨xx,ao,bo,cz,do_,_r22,_r23,_r24,r25⟩ |
      ⟨xx,ao,bz,r22,_r23,_r24,r25⟩
    · have last : (six25 x a b c d).getD 5 0=0 :=
        congrArg (fun s : List Nat => s.getD 5 0) r25
      exact Or.inl ⟨xx,az,cz,do_,value25.trans last⟩
    · have last : (six25 x a b c d).getD 5 0=0 :=
        congrArg (fun s : List Nat => s.getD 5 0) r25
      exact Or.inr (Or.inl ⟨xx,ao,bo,cz,do_,value25.trans last⟩)
    · have co : c.val=1 := by
        rcases bit_values c with cz | co
        · exact False.elim (caps_phase22_eighteen_nine_dual_excluded
            width rows hc base hb hw (q22.trans r22)
            (bcut.symm.trans bz) (ccut.symm.trans cz))
        · exact co
      have last : (six25 x a b c d).getD 5 0=8+c.val :=
        congrArg (fun s : List Nat => s.getD 5 0) r25
      have nine : (rows.getD (base+25) []).getD 5 0=9 := by
        simpa only [co] using value25.trans last
      exact Or.inr (Or.inr ⟨xx,ao,bz,co,nine⟩)
  refine ⟨x,a,b,c,d,?_⟩
  exact {
    prior := ⟨z,A,B,C,D,q,E,F,G,H,old,fifth,old_selected,zz⟩
    xval := xval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    cut21six := cut21six
    cut23six := cut23six
    cut24six := cut24six
    q21 := q21
    q22 := q22
    q23 := q23
    q24 := q24
    q25 := q25
    gate21 := gate21
    gate23 := gate23
    gate24 := gate24
    before_trap := checked
    selected := selected }

theorem caps_phase21_ten_eight_next_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8) :
    ((rows.getD (base+21) []).getD 6 0=9 ∨
      (rows.getD (base+21) []).getD 6 0=10 ∨
      (rows.getD (base+21) []).getD 6 0=14) ∧
    ((rows.getD (base+25) []).getD 5 0=0 ∨
      (rows.getD (base+25) []).getD 5 0=9) := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase21_ten_eight_seventh_profile
    width rows hc base hb hw hpref cut21 cut23 cut24 hz
  have out := selected_values x.val a.val b.val c.val d.val
    ((rows.getD (base+25) []).getD 5 0) p.selected
  simpa only [p.xval] using out

theorem caps_phase21_ten_eight_return_nine_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (hpref : (rows.getD (base+21) []).take 5=[9,5,13,8,10])
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0)
    (cut23 : highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1)
    (hz : (rows.getD (base+21) []).getD 5 0=8)
    (hy : (rows.getD (base+25) []).getD 5 0=9) :
    ((rows.getD (base+21) []).getD 6 0=9 ∨
      (rows.getD (base+21) []).getD 6 0=14) ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 7=1 ∧
    highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 7=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 7=1 := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase21_ten_eight_seventh_profile
    width rows hc base hb hw hpref cut21 cut23 cut24 hz
  have out := nine_ports x.val a.val b.val c.val d.val
    ((rows.getD (base+25) []).getD 5 0) p.selected hy
  refine ⟨?_,p.acut.symm.trans out.2.1,
    p.bcut.symm.trans out.2.2.1,p.ccut.symm.trans out.2.2.2⟩
  simpa only [p.xval] using out.1

#print axioms caps_phase22_eighteen_nine_dual_excluded
#print axioms caps_phase21_ten_eight_seventh_profile
#print axioms caps_phase21_ten_eight_next_values
#print axioms caps_phase21_ten_eight_return_nine_ports
end W20ScalarT240.Terminal21EightSeventh
