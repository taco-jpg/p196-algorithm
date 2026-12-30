import P196.W20ScalarT240.Terminal13SevenNineTenNextAlgebra
import P196.W20ScalarT240.Terminal13SevenNineSeventhTenEleven
import P196.W20ScalarT240.Terminal17TenSeventhTrapActual

namespace W20ScalarT240.Terminal13SevenNineTenNext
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

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤20) : base+s<240 := by
  omega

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

private theorem low_value (y a : Nat) (gate : (y+a)/10=0) : y<10 := by
  omega

private theorem source_cases (x a c : Nat)
    (h : Terminal13SevenNineTenEleven.FourCases x a c 10) :
    (x=16 ∧ a=0 ∧ c=0) ∨ (x=18 ∧ a=0 ∧ c=1) := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.1,h.2.1,h.2.2.1⟩
  · have impossible : (10 : Nat)=11 := h.2.2.2
    omega
  · exact Or.inr ⟨h.1,h.2.1,h.2.2.1⟩
  · have impossible : (10 : Nat)=11 := h.2.2.2
    omega

private theorem scalar_seven_obstruction (base x a c n : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (h : Terminal13SevenNineTenEleven.FourCases x a c n)
    (xx : x=scalar (base+13)) (aa : a=scalarCarry (base+13)) : False := by
  rcases hb with rfl | rfl | rfl
  · change x=16 at xx
    change a=1 at aa
    rcases h with h | h | h | h <;> omega
  · change x=10 at xx
    rcases h with h | h | h | h <;> omega
  · change x=4 at xx
    rcases h with h | h | h | h <;> omega

/-- The physical last coefficient at width7 is incompatible with the
accepted same-row source13 seventh/cut7 alternatives. -/
theorem caps_low11_phase13_seven_nine_width_eight
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9) : 8≤width := by
  by_cases hw8 : 8≤width
  · exact hw8
  · have eq7 : width=7 := by omega
    subst width
    obtain ⟨x,a,b,c,d,e,p,selected⟩ :=
      Terminal13SevenNineTenEleven.caps_low11_phase13_seven_nine_four_profile
        7 rows hc base hb (by decide) k11 hentry hfifth hsixth
    have ht := phase_lt base 13 hb (by decide)
    have ports := edge_ports 7 (base+13) _ _
      (actual_edge 7 rows hc (base+13) ht)
    have tail := caps_scalar_tail 7 rows hc (base+13) ht
    change (rows.getD (base+13) []).getD 6 0=scalar (base+13) at tail
    have last := highCarryAt_length (rows.getD (base+13) []) (scalarCarry (base+13))
    rw [ports.1] at last
    exact False.elim (scalar_seven_obstruction base x.val a.val c.val
      ((rows.getD (base+17) []).getD 5 0) hb selected
      (p.xval.trans tail) (p.acut.trans last))

structure LaterActualProfile (rows : List (List Nat)) (base : Nat)
    (y : Fin 10) (a b c : Fin 2) : Prop where
  prior : ∃ A B C D : Fin 2, ∃ t : Fin 19, ∃ E F G H : Fin 2,
    Terminal17SixEightElevenTenEleven.ActualProfile rows base 0 A B C D t E F G H
  yval : y.val=(rows.getD (base+17) []).getD 6 0
  acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7
  bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7
  ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7
  q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,y.val]
  q18 : (rows.getD (base+18) []).take 7=Terminal17TenSeventhTrap.row18 y.val a
  q19 : (rows.getD (base+19) []).take 7=Terminal17TenSeventhTrap.row19 y.val a b
  cut17six : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=0
  cut19six : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1
  gate17 : (y.val+a.val)/10=0
  gate19 : ((Terminal17TenSeventhTrap.row19 y.val a b).getD 6 0+c.val)/10=1
  selected : Selected y.val a.val

/-- The generic sixth10 caller retains its complete earlier17..25 profile
and the new, separate actual17/18/19 cut7 witnesses. -/
theorem caps_phase17_ten_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10]) :
    ∃ y : Fin 10, ∃ a b c : Fin 2, LaterActualProfile rows base y a b c := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  have prior := Terminal17SixEightElevenTenEleven.caps_phase17_six_eight_eleven_ten_eleven_profile
    width rows hc base hb hw6 0 q17six
  have future := Terminal17SixEightElevenTenEleven.caps_phase17_six_eight_eleven_ten_future
    width rows hc base hb hw6 q17six
  have cut17six := future.1
  have cut19six := future.2.1
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  let y0 := (rows.getD (base+17) []).getD 6 0
  have q17seven : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,y0] := by
    calc
      _ = (rows.getD (base+17) []).take 6 ++ [y0] :=
        take_succ_getD _ 6
          (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      _ = [10,7,6,8,11,10,y0] :=
        congrArg (fun q : List Nat => q ++ [y0]) q17six
  obtain ⟨a,aa,f17⟩ := caps_forward_prefix width rows hc base hb
    17 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7 := aa
  have rec17 : highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=
      (y0+highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
  rw [cut17six,←acut] at rec17
  have gate17zero : (y0+a.val)/10=0 := rec17.symm
  let y : Fin 10 := ⟨y0,low_value y0 a.val gate17zero⟩
  have yval : y.val=(rows.getD (base+17) []).getD 6 0 := rfl
  have q17 : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,y.val] := q17seven
  have q18 : (rows.getD (base+18) []).take 7=Terminal17TenSeventhTrap.row18 y.val a := by
    change (rows.getD (base+18) []).take 7=
      (step 17 ((rows.getD (base+17) []).take 7) a.val).take 7 at f17
    simpa only [q17,Terminal17TenSeventhTrap.row18] using f17
  obtain ⟨b,ba,f18⟩ := caps_forward_prefix width rows hc base hb
    18 (by decide) 7 (by decide) hw 7 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+18) []) (scalarCarry (base+18)) 7 := ba
  have q19 : (rows.getD (base+19) []).take 7=Terminal17TenSeventhTrap.row19 y.val a b := by
    change (rows.getD (base+19) []).take 7=
      (step 18 ((rows.getD (base+18) []).take 7) b.val).take 7 at f18
    simpa only [q18,Terminal17TenSeventhTrap.row19] using f18
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7,
    Nat.lt_succ_of_le (ports19.2.2.2.2.1 7)⟩
  have ccut : c.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7 := rfl
  have value19 : (rows.getD (base+19) []).getD 6 0=
      (Terminal17TenSeventhTrap.row19 y.val a b).getD 6 0 :=
    take_value _ _ 7 6 (by decide) q19
  have rec19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=
      ((rows.getD (base+19) []).getD 6 0+
        highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7)/10 :=
    highCarryAt_eq _ _ 6
      (by rw [ports19.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
  rw [cut19six,value19,←ccut] at rec19
  have gate19 : ((Terminal17TenSeventhTrap.row19 y.val a b).getD 6 0+c.val)/10=1 :=
    rec19.symm
  have no_three : y.val≠3 := by
    intro hy
    have q17three : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,3] := by
      simpa only [hy] using q17
    exact Terminal17TenSeventhTrap.caps_phase17_ten_three_excluded
      width rows hc base hb hw q17three
  have eight_one : y.val=8 → a.val=1 := by
    intro hy
    have q17eight : (rows.getD (base+17) []).take 7=[10,7,6,8,11,10,8] := by
      simpa only [hy] using q17
    exact acut.trans (Terminal17TenSeventhTrap.caps_phase17_ten_eight_carry_one
      width rows hc base hb hw q17eight)
  exact ⟨y,a,b,c,{
    prior := prior, yval := yval, acut := acut, bcut := bcut, ccut := ccut
    q17 := q17, q18 := q18, q19 := q19
    cut17six := cut17six, cut19six := cut19six
    gate17 := gate17zero, gate19 := gate19
    selected := later_cover y a b c gate17zero gate19 no_three eight_one }⟩

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 19) (a0 b0 c0 d0 e0 : Fin 2)
    (y : Fin 10) (a b c : Fin 2) (i : Fin 2) (z : Fin 19) (d8 : Fin 2) : Prop where
  early : Terminal13SevenNineSeventh.ActualProfile rows base x a0 b0 c0 d0 e0
  source_selected : Terminal13SevenNineTenEleven.FourCases x.val a0.val c0.val 10
  later : LaterActualProfile rows base y a b c
  q16seven : (rows.getD (base+16) []).take 7=[17,2,14,1,7,13,6+9*i.val]
  zval : z.val=(rows.getD (base+16) []).getD 7 0
  dcut : d8.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8
  q16eight : (rows.getD (base+16) []).take 8=[17,2,14,1,7,13,6+9*i.val,z.val]
  q17image : (rows.getD (base+17) []).take 7=
    (step 16 [17,2,14,1,7,13,6+9*i.val,z.val] d8.val).take 7
  lower : 5≤y.val
  selected : LowSelected y.val a.val

/-- The incoming source13 profile and outgoing phase17 profile share the
same phase17 word. Width8 is derived from the physical width7 boundary. -/
theorem caps_low11_phase13_seven_nine_ten_next_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (hten : (rows.getD (base+17) []).getD 5 0=10) :
    ∃ x : Fin 19, ∃ a0 b0 c0 d0 e0 : Fin 2,
      ∃ y : Fin 10, ∃ a b c i : Fin 2, ∃ z : Fin 19, ∃ d8 : Fin 2,
        ActualProfile rows base x a0 b0 c0 d0 e0 y a b c i z d8 := by
  have hw8 := caps_low11_phase13_seven_nine_width_eight
    width rows hc base hb hw k11 hentry hfifth hsixth
  obtain ⟨x,a0,b0,c0,d0,e0,early,selected0⟩ :=
    Terminal13SevenNineTenEleven.caps_low11_phase13_seven_nine_four_profile
      width rows hc base hb hw k11 hentry hfifth hsixth
  have selected : Terminal13SevenNineTenEleven.FourCases x.val a0.val c0.val 10 := by
    simpa only [hten] using selected0
  obtain ⟨i,q16seven⟩ : ∃ i : Fin 2,
      (rows.getD (base+16) []).take 7=[17,2,14,1,7,13,6+9*i.val] := by
    rcases source_cases x.val a0.val c0.val selected with first | second
    · have xx : x=(16 : Fin 19) := Fin.ext first.1
      have aa : a0=(0 : Fin 2) := Fin.ext first.2.1
      have cc : c0=(0 : Fin 2) := Fin.ext first.2.2
      have q16 := early.q16
      rw [xx,aa,cc] at q16
      exact ⟨0,q16.trans (source16_row b0)⟩
    · have xx : x=(18 : Fin 19) := Fin.ext second.1
      have aa : a0=(0 : Fin 2) := Fin.ext second.2.1
      have cc : c0=(1 : Fin 2) := Fin.ext second.2.2
      have q16 := early.q16
      rw [xx,aa,cc] at q16
      exact ⟨1,q16.trans (source18_row b0)⟩
  obtain ⟨oldD,_oldDcut,_q13,_q14,_q15,_q16,q17five⟩ := early.prior13
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  have q17six : (rows.getD (base+17) []).take 6=[10,7,6,8,11,10] := by
    have image := take_succ_getD (rows.getD (base+17) []) 5
      (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 5<7) hw)
    rw [q17five,hten] at image
    exact image
  obtain ⟨y,a,b,c,later⟩ := caps_phase17_ten_seventh_profile
    width rows hc base hb hw q17six
  have ports16 := edge_ports width (base+16) _ _
    (actual_edge width rows hc (base+16) (phase_lt base 16 hb (by decide)))
  let z0 := (rows.getD (base+16) []).getD 7 0
  have q16eight0 : (rows.getD (base+16) []).take 8=
      [17,2,14,1,7,13,6+9*i.val,z0] := by
    calc
      _ = (rows.getD (base+16) []).take 7 ++ [z0] :=
        take_succ_getD _ 7
          (by rw [ports16.1]; exact Nat.lt_of_lt_of_le (by decide : 7<8) hw8)
      _ = [17,2,14,1,7,13,6+9*i.val,z0] :=
        congrArg (fun q : List Nat => q ++ [z0]) q16seven
  have zb : z0≤18 := ports16.2.2.1 z0
    (List.mem_of_mem_take (by rw [q16eight0]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have zval : z.val=(rows.getD (base+16) []).getD 7 0 := rfl
  have q16eight : (rows.getD (base+16) []).take 8=
      [17,2,14,1,7,13,6+9*i.val,z.val] := q16eight0
  obtain ⟨d8,da,f16⟩ := caps_forward_prefix width rows hc base hb
    16 (by decide) 8 (by decide) hw8 7 (by decide)
  have dcut : d8.val=highCarryAt (rows.getD (base+16) []) (scalarCarry (base+16)) 8 := da
  have q17image : (rows.getD (base+17) []).take 7=
      (step 16 [17,2,14,1,7,13,6+9*i.val,z.val] d8.val).take 7 := by
    change (rows.getD (base+17) []).take 7=
      (step 16 ((rows.getD (base+16) []).take 8) d8.val).take 7 at f16
    simpa only [q16eight] using f16
  have value17 : (rows.getD (base+17) []).getD 6 0=
      (step 16 [17,2,14,1,7,13,6+9*i.val,z.val] d8.val).getD 6 0 := by
    have value := take_value _ _ 7 6 (by decide) q17image
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,
      show 6<7 from by decide,↓reduceIte] using value
  have lower : 5≤y.val := by
    rw [later.yval,value17]
    exact moving16_lower i z d8
  exact ⟨x,a0,b0,c0,d0,e0,y,a,b,c,i,z,d8,{
    early := early, source_selected := selected, later := later
    q16seven := q16seven, zval := zval, dcut := dcut
    q16eight := q16eight, q17image := q17image, lower := lower
    selected := remove_four y.val a.val later.selected lower }⟩

theorem caps_low11_phase13_seven_nine_ten_next_cases
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (hten : (rows.getD (base+17) []).getD 5 0=10) :
    ((rows.getD (base+17) []).getD 6 0=8 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=1) ∨
    ((rows.getD (base+17) []).getD 6 0=9 ∧
      highCarryAt (rows.getD (base+17) []) (scalarCarry (base+17)) 7=0) := by
  obtain ⟨x,a0,b0,c0,d0,e0,y,a,b,c,i,z,d8,p⟩ :=
    caps_low11_phase13_seven_nine_ten_next_profile
      width rows hc base hb hw k11 hentry hfifth hsixth hten
  rcases p.selected with first | second
  · exact Or.inl ⟨p.later.yval.symm.trans first.1,p.later.acut.symm.trans first.2⟩
  · exact Or.inr ⟨p.later.yval.symm.trans second.1,p.later.acut.symm.trans second.2⟩

theorem caps_low11_phase13_seven_nine_ten_high_digit
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (hfifth : (rows.getD (base+13) []).getD 4 0=7)
    (hsixth : (rows.getD (base+13) []).getD 5 0=9)
    (hten : (rows.getD (base+17) []).getD 5 0=10) :
    highDigitAt (rows.getD (base+17) []) (scalarCarry (base+17)) 6=9 := by
  obtain ⟨x,a0,b0,c0,d0,e0,y,a,b,c,i,z,d8,p⟩ :=
    caps_low11_phase13_seven_nine_ten_next_profile
      width rows hc base hb hw k11 hentry hfifth hsixth hten
  have ports17 := edge_ports width (base+17) _ _
    (actual_edge width rows hc (base+17) (phase_lt base 17 hb (by decide)))
  rw [highDigitAt_eq _ _ 6
    (by rw [ports17.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)]
  rw [←p.later.yval,←p.later.acut]
  exact reverse_digit_nine y.val a.val p.selected

#print axioms caps_low11_phase13_seven_nine_width_eight
#print axioms caps_phase17_ten_seventh_profile
#print axioms caps_low11_phase13_seven_nine_ten_next_profile
#print axioms caps_low11_phase13_seven_nine_ten_next_cases
#print axioms caps_low11_phase13_seven_nine_ten_high_digit
end W20ScalarT240.Terminal13SevenNineTenNext
