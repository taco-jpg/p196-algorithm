import P196.W20ScalarT240.Terminal61EightTwelveFourteenFifthAlgebra
import P196.W20ScalarT240.Terminal61EightFourthActual
import P196.W20ScalarT240.Terminal65SeventeenFourthActual

namespace W20ScalarT240.Terminal61EightTwelveFourteenFifth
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

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤65) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤64) :
    base+s<240 ∧ (base+s+1)%240=base+(s+1) ∧ (base+s)%4=s%4 := by
  omega

private theorem shifted_checker (base s : Nat) (q z : List Nat) (inward : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s<80) :
    partialEdgeB (base+s) q z inward=partialEdgeB s q z inward := by
  rcases hb with rfl | rfl | rfl
  · simp only [Nat.zero_add]
  · simpa only [Nat.add_comm] using partialEdgeB_add80 s q z inward (by omega)
  · simpa only [Nat.add_comm] using partialEdgeB_add160 s q z inward hs

private theorem actual_forward
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s : Nat) (hs : s≤64) (k : Nat) (hk : 0<k) (hkw : k≤width)
    (r : Nat) (hr : r≤k-advance s) :
    ∃ a : Fin 2,
      a.val=highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k ∧
      (rows.getD (base+(s+1)) []).take r=
        forwardPrefix s ((rows.getD (base+s) []).take k) a.val r := by
  have facts := phase_facts base s hb hs
  have he := actual_edge width rows hc (base+s) facts.1
  have hp := edge_partial_prefix width (base+s) (rows.getD (base+s) [])
    (rows.getD ((base+s+1)%240) []) k he facts.1 hk hkw
  have ha : advance (base+s)=advance s := by
    simp only [advance,facts.2.2]
  rw [facts.2.1,ha] at hp
  rw [shifted_checker base s _ _ _ hb (Nat.lt_of_le_of_lt hs (by decide))] at hp
  let inward := highCarryAt (rows.getD (base+s) []) (scalarCarry (base+s)) k
  have hf := partial_edge_forward s _ _ inward hp
  refine ⟨⟨inward,Nat.lt_succ_of_le hf.1⟩,rfl,?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix,List.take_take,Nat.min_eq_left hr] using cropped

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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]

private theorem bit_cases (a : Nat) (ha : a≤1) : a=0 ∨ a=1 := by
  omega

theorem caps_phase60_eleven_fourteen_three_eighteen_five_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw : 6≤width)
    (hentry : (rows.getD (base+60) []).take 5=[11,14,3,18,5]) :
    (rows.getD (base+61) []).getD 4 0≤15 := by
  have ports := edge_ports width (base+60) _ _
    (actual_edge width rows hc _ (phase_lt base 60 hb (by decide)))
  let w := (rows.getD (base+60) []).getD 5 0
  have q60 : (rows.getD (base+60) []).take 6=[11,14,3,18,5,w] := by
    calc
      _ = (rows.getD (base+60) []).take 5 ++ [w] :=
        take_succ_getD _ 5 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [11,14,3,18,5,w] := congrArg (fun q : List Nat => q ++ [w]) hentry
  have wb : w≤18 := ports.2.2.1 w
    (List.mem_of_mem_take (by rw [q60]; simp))
  obtain ⟨a,acut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=
      (step 60 [11,14,3,18,5,w] a.val).take 5 := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) a.val).take 5 at out60
    simpa only [q60] using out60
  calc
    (rows.getD (base+61) []).getD 4 0 =
        ((step 60 [11,14,3,18,5,w] a.val).take 5).getD 4 0 :=
      take_value _ _ 5 4 (by decide) q61
    _ = w%10+(5+(w+a.val)/10)%10 := incoming60_image w a.val
    _ ≤ 15 := incoming60_upper w a.val wb (Nat.le_of_lt_succ a.isLt)

structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x : Fin 16) (a b c d : Fin 2) : Prop where
  prior : ∃ w : Fin 19, ∃ i j k l : Fin 2,
    Terminal61EightFourth.ActualProfile rows base 12 w i j k l
  later65 : ∃ y z : Fin 19, ∃ A B C D : Fin 2,
    Terminal65Third.ActualProfile rows base y z A B C D
  xval : x.val=(rows.getD (base+61) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5
  bcut : b.val=highCarryAt (rows.getD (base+62) []) (scalarCarry (base+62)) 5
  ccut : c.val=highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5
  dcut : d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5
  q61 : (rows.getD (base+61) []).take 5=[7,8,12,14,x.val]
  q62 : (rows.getD (base+62) []).take 5=row62 x a
  q63 : (rows.getD (base+63) []).take 5=row63 x a b
  q64 : (rows.getD (base+64) []).take 5=row64 x a b c
  q65 : (rows.getD (base+65) []).take 4=row65 x a b c d
  selected : Selected x.val a.val c.val ((rows.getD (base+65) []).getD 3 0)
  cut63four_zero : highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 4=0
  prefix65 : (rows.getD (base+65) []).take 3=[5,17,11]
  eleven65 : ∃ w : Fin 19, ∃ E F G H : Fin 2,
    Terminal65SeventeenFourth.ElevenActualProfile rows base w E F G H
  q69 : (rows.getD (base+69) []).take 3=
    [12,10,(rows.getD (base+69) []).getD 2 0]
  ports69 : ((rows.getD (base+65) []).getD 3 0,
      highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4,
      (rows.getD (base+69) []).getD 2 0)∈
    [(12,0,1),(12,1,3),(13,0,5),(13,1,7)]
  cut67four_one : highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=1
  cut69two_zero : highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=0

theorem caps_phase61_eight_twelve_fourteen_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,8,12,14])
    (hupper : (rows.getD (base+61) []).getD 4 0≤15) :
    ∃ x : Fin 16, ∃ a b c d : Fin 2, ActualProfile rows base x a b c d := by
  have hw : 5≤width := caps_width_five width rows hc
  have entry3 : (rows.getD (base+61) []).take 3=[7,8,12] := by
    have cropped := congrArg (fun q : List Nat => q.take 3) hentry
    simpa only [List.take_take] using cropped
  obtain ⟨w,i,j,k,l,prior⟩ := Terminal61EightFourth.caps_phase61_eight_fourth_profile
    width rows hc base hb 12 (Or.inr rfl) entry3
  have w14 : w.val=14 := prior.wval.trans
    (take_value _ _ 4 3 (by decide) hentry)
  have selected61 : Terminal61EightFourth.Selection 12 14 i.val k.val l.val
      ((rows.getD (base+65) []).getD 2 0) := by
    simpa only [w14] using prior.selection
  obtain ⟨i1,thirdFormula⟩ :=
    Terminal57FiveSeventeenFifthSeventeen.fourteen_selection _ _ _ _ selected61
  have cut61one : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=1 :=
    prior.acut.symm.trans i1
  have entry65 : Terminal61EightFourth.SourceEntry 12 ((14+1)/10)
      ((rows.getD (base+65) []).getD 1 0) := by
    simpa only [w14,i1] using prior.entry
  have second65 := Terminal57FiveSeventeenFifthSeventeen.fourteen_second _ entry65
  have thirdCases : (rows.getD (base+65) []).getD 2 0=11 ∨
      (rows.getD (base+65) []).getD 2 0=12 := by
    rcases bit_cases k.val (Nat.le_of_lt_succ k.isLt) with zero | one
    · exact Or.inl (by simpa only [zero] using thirdFormula)
    · exact Or.inr (by simpa only [one] using thirdFormula)
  obtain ⟨y,z,A,B,C,D,later65⟩ :=
    Terminal65Third.caps_phase65_third_profile width rows hc base hb
  have y17 : y.val=17 := later65.second65_eq.trans second65
  have zCases : z.val=11 ∨ z.val=12 := by
    simpa only [later65.third65_eq] using thirdCases
  have selection65 : Terminal65Third.Selection 17 z.val A.val B.val C.val
      ((rows.getD (base+69) []).getD 1 0) := by
    simpa only [y17] using later65.selection
  have A1 := source65_one z.val A.val B.val C.val _ selection65 zCases
  have cut65one : highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3=1 :=
    later65.carry65_eq.symm.trans A1
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc _ (phase_lt base 65 hb (by decide)))
  have index65 : 3<(rows.getD (base+65) []).length := by
    rw [ports65.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<5) hw
  have rec65 := highCarryAt_eq (rows.getD (base+65) []) (scalarCarry (base+65)) 3 index65
  have lower65 : 9≤(rows.getD (base+65) []).getD 3 0 :=
    cut65_lower _ _ (ports65.2.2.2.2.1 4) (rec65.symm.trans cut65one)
  have ports61 := edge_ports width (base+61) _ _
    (actual_edge width rows hc _ (phase_lt base 61 hb (by decide)))
  let x : Fin 16 := ⟨(rows.getD (base+61) []).getD 4 0,Nat.lt_succ_of_le hupper⟩
  have xval : x.val=(rows.getD (base+61) []).getD 4 0 := rfl
  have q61 : (rows.getD (base+61) []).take 5=[7,8,12,14,x.val] := by
    calc
      _ = (rows.getD (base+61) []).take 4 ++ [x.val] :=
        take_succ_getD _ 4 (by rw [ports61.1]; exact Nat.lt_of_lt_of_le (by decide) hw)
      _ = [7,8,12,14,x.val] := congrArg (fun q : List Nat => q ++ [x.val]) hentry
  obtain ⟨a,acut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 5 (by decide) hw 5 (by decide)
  have q62 : (rows.getD (base+62) []).take 5=row62 x a := by
    change (rows.getD (base+62) []).take 5=
      (step 61 ((rows.getD (base+61) []).take 5) a.val).take 5 at out61
    simpa only [q61,row62] using out61
  obtain ⟨b,bcut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 5 (by decide) hw 5 (by decide)
  have q63 : (rows.getD (base+63) []).take 5=row63 x a b := by
    change (rows.getD (base+63) []).take 5=
      (step 62 ((rows.getD (base+62) []).take 5) b.val).take 5 at out62
    simpa only [q62,row63] using out62
  obtain ⟨c,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw 5 (by decide)
  have q64 : (rows.getD (base+64) []).take 5=row64 x a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c.val).take 5 at out63
    simpa only [q63,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=row65 x a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    simpa only [q64,row65] using out64
  have link61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 4=
      (x.val+a.val)/10 := actual_cut width rows hc (base+61)
    (phase_lt base 61 hb (by decide)) 4 hw _ q61 a acut
  have first : (x.val+a.val)/10=1 := link61.symm.trans cut61one
  have third65_value : (rows.getD (base+65) []).getD 2 0=
      (row65 x a b c d).getD 2 0 := take_value _ _ 4 2 (by decide) q65
  have fourth65_value : (rows.getD (base+65) []).getD 3 0=
      (row65 x a b c d).getD 3 0 := take_value _ _ 4 3 (by decide) q65
  have lower : 9≤(row65 x a b c d).getD 3 0 := by
    simpa only [fourth65_value] using lower65
  have eleven : (row65 x a b c d).getD 2 0=11 →
      (row65 x a b c d).getD 3 0∈[12,13,16,17,18] := by
    intro value
    have z11 : z.val=11 := later65.third65_eq.trans (third65_value.trans value)
    have entry11 : (rows.getD (base+65) []).take 3=[5,17,11] := by
      simpa only [y17,z11] using later65.prefix65
    have allowed := Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_fourth_values
      width rows hc base hb entry11
    simpa only [fourth65_value] using allowed
  have result := certificate x a b c d first lower eleven
  have selected : Selected x.val a.val c.val ((rows.getD (base+65) []).getD 3 0) := by
    simpa only [fourth65_value] using result.1
  have actualThird : (rows.getD (base+65) []).getD 2 0=11 :=
    third65_value.trans result.2
  have z11 : z.val=11 := later65.third65_eq.trans actualThird
  have sum : 11+k.val=11+0 := thirdFormula.symm.trans actualThird
  have k0 : k.val=0 := Nat.add_left_cancel sum
  have prefix65 : (rows.getD (base+65) []).take 3=[5,17,11] := by
    simpa only [y17,z11] using later65.prefix65
  obtain ⟨w65,E,F,G,H,eleven65⟩ :=
    Terminal65SeventeenFourth.caps_phase65_seventeen_eleven_profile
      width rows hc base hb prefix65
  have third69 : (rows.getD (base+69) []).getD 2 0=
      (Terminal65SeventeenFourth.row69 11 w65 E F G H).getD 2 0 :=
    take_value _ _ 3 2 (by decide) eleven65.trace.q69
  have selected65 : Terminal65SeventeenFourth.ElevenSource
      ((rows.getD (base+65) []).getD 3 0)
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4)
      (highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4)
      ((rows.getD (base+69) []).getD 2 0) := by
    rw [third69]
    simpa only [eleven65.trace.wval,eleven65.trace.acut,eleven65.trace.ccut]
      using eleven65.selected
  have values := selected_values _ _ _ _ selected
  have ports69 := eleven_twelve_thirteen _ _ _ _ selected65 values.2
  obtain ⟨u69,z69,E69,F70,G71,H72,later69⟩ := eleven65.later69
  have u0 : u69.val=0 := later69.ucut.trans eleven65.cut69two
  have q69 : (rows.getD (base+69) []).take 3=
      [12,10,(rows.getD (base+69) []).getD 2 0] := by
    simpa only [u0,later69.zval] using later69.q69
  exact ⟨x,a,b,c,d,{
    prior := ⟨w,i,j,k,l,prior⟩
    later65 := ⟨y,z,A,B,C,D,later65⟩
    xval := xval
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := q61
    q62 := q62
    q63 := q63
    q64 := q64
    q65 := q65
    selected := selected
    cut63four_zero := prior.ccut.symm.trans k0
    prefix65 := prefix65
    eleven65 := ⟨w65,E,F,G,H,eleven65⟩
    q69 := q69
    ports69 := ports69.2
    cut67four_one := ports69.1
    cut69two_zero := eleven65.cut69two }⟩

theorem caps_phase61_eight_twelve_fourteen_fifth_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,8,12,14])
    (hupper : (rows.getD (base+61) []).getD 4 0≤15) :
    Selected ((rows.getD (base+61) []).getD 4 0)
      (highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 5)
      (highCarryAt (rows.getD (base+63) []) (scalarCarry (base+63)) 5)
      ((rows.getD (base+65) []).getD 3 0) ∧
    (rows.getD (base+65) []).take 3=[5,17,11] := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase61_eight_twelve_fourteen_fifth_profile
    width rows hc base hb hentry hupper
  exact ⟨by simpa only [p.xval,p.acut,p.ccut] using p.selected,p.prefix65⟩

theorem caps_phase61_eight_twelve_fourteen_fifth_future69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+61) []).take 4=[7,8,12,14])
    (hupper : (rows.getD (base+61) []).getD 4 0≤15) :
    (rows.getD (base+69) []).take 3=
      [12,10,(rows.getD (base+69) []).getD 2 0] ∧
    (((rows.getD (base+65) []).getD 3 0,
       highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4,
       (rows.getD (base+69) []).getD 2 0)∈
      [(12,0,1),(12,1,3),(13,0,5),(13,1,7)]) ∧
    highCarryAt (rows.getD (base+67) []) (scalarCarry (base+67)) 4=1 ∧
    highCarryAt (rows.getD (base+69) []) (scalarCarry (base+69)) 2=0 := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase61_eight_twelve_fourteen_fifth_profile
    width rows hc base hb hentry hupper
  exact ⟨p.q69,p.ports69,p.cut67four_one,p.cut69two_zero⟩

#print axioms caps_phase60_eleven_fourteen_three_eighteen_five_upper
#print axioms caps_phase61_eight_twelve_fourteen_fifth_profile
#print axioms caps_phase61_eight_twelve_fourteen_fifth_ports
#print axioms caps_phase61_eight_twelve_fourteen_fifth_future69
end W20ScalarT240.Terminal61EightTwelveFourteenFifth
