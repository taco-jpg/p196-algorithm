import P196.W20ScalarT240.Terminal57FourthAlgebra
import P196.W20ScalarT240.Terminal57SevenThirdActual
import P196.W20ScalarT240.Terminal57NineThirdActual
import P196.W20ScalarT240.Terminal61ThirdActual

namespace W20ScalarT240.Terminal57Fourth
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

private theorem head_domains (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    headDomain (base+58)=[16] ∧ headDomain (base+59)=[15] ∧
    headDomain (base+60)=[11] ∧ headDomain (base+61)=[7] := by
  rcases hb with rfl | rfl | rfl <;> decide +kernel

private theorem actual_heads (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+58) []).getD 0 0=16 ∧
    (rows.getD (base+59) []).getD 0 0=15 ∧
    (rows.getD (base+60) []).getD 0 0=11 ∧
    (rows.getD (base+61) []).getD 0 0=7 := by
  have domains := head_domains base hb
  have h58 := caps_head_domain width rows hc (base+58) (phase_lt base 58 hb (by decide))
  have h59 := caps_head_domain width rows hc (base+59) (phase_lt base 59 hb (by decide))
  have h60 := caps_head_domain width rows hc (base+60) (phase_lt base 60 hb (by decide))
  have h61 := caps_head_domain width rows hc (base+61) (phase_lt base 61 hb (by decide))
  rw [domains.1] at h58
  rw [domains.2.1] at h59
  rw [domains.2.2.1] at h60
  rw [domains.2.2.2] at h61
  exact ⟨by simpa only [headDigit,List.mem_singleton] using h58,
    by simpa only [headDigit,List.mem_singleton] using h59,
    by simpa only [headDigit,List.mem_singleton] using h60,
    by simpa only [headDigit,List.mem_singleton] using h61⟩

/-- The cut3/cut4 relation is derived on the original row at index3. -/
private theorem actual_cut3
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 4≤width)
    (p : List Nat) (hp : (rows.getD t []).take 4=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 4) :
    highCarryAt (rows.getD t []) (scalarCarry t) 3=(p.getD 3 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 3<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<4) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 3 =
        ((rows.getD t []).getD 3 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 4)/10 :=
      highCarryAt_eq _ _ 3 hi
    _ = (p.getD 3 0+a.val)/10 := by
      rw [take_value _ _ 4 3 (by decide) hp,←ha]

/-- Both old third-column profiles are retained under their exact branch.
The later61 witness retains its complete61/65 history. All four new cut4
inlets refer to the original57..60 rows. -/
structure ActualProfile (rows : List (List Nat)) (base k : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  prior_seven : k=7 → ∃ u : Fin 19, ∃ A B C D : Fin 2,
    Terminal57SevenThird.ActualProfile rows base u A B C D
  prior_nine : k=9 → ∃ u : Fin 19, ∃ A B C D : Fin 2,
    Terminal57NineThird.ActualProfile rows base u A B C D
  later61 : ∃ y z : Fin 19, ∃ e f g h : Fin 2,
    Terminal61Third.ActualProfile rows base y z e f g h
  fourth57_eq : x.val=(rows.getD (base+57) []).getD 3 0
  carry57_eq : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4
  carry58_eq : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 4
  carry59_eq : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 4
  carry60_eq : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 4
  prefix57 : (rows.getD (base+57) []).take 4=source k x
  prefix58 : (rows.getD (base+58) []).take 4=row58 k x a
  prefix59 : (rows.getD (base+59) []).take 4=row59 k x a b
  prefix60 : (rows.getD (base+60) []).take 4=row60 k x a b c
  prefix61 : (rows.getD (base+61) []).take 3=row61 k x a b c d
  cut57_link : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=
    (x.val+a.val)/10
  cut58_link : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 3=
    ((row58 k x a).getD 3 0+b.val)/10
  cut59_link : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3=
    ((row59 k x a b).getD 3 0+c.val)/10
  cut60_link : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3=
    ((row60 k x a b c).getD 3 0+d.val)/10
  selection : Selection k x.val a.val
    ((rows.getD (base+61) []).getD 1 0) ((rows.getD (base+61) []).getD 2 0)

theorem caps_phase57_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k : Nat) (hk : k=7 ∨ k=9)
    (hentry : (rows.getD (base+57) []).take 3=[8,k,if k=7 then 4 else 7]) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base k x a b c d := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have pair57 : (rows.getD (base+57) []).take 2=[8,k] := by
    have p := congrArg (List.take 2) hentry
    simpa only [List.take_take] using p
  have third57 : (rows.getD (base+57) []).getD 2 0=(if k=7 then 4 else 7) :=
    take_value _ _ 3 2 (by decide) hentry
  have beforeSeven : k=7 → ∃ u : Fin 19, ∃ A B C D : Fin 2,
      Terminal57SevenThird.ActualProfile rows base u A B C D := by
    intro h7
    exact Terminal57SevenThird.caps_phase57_seven_third_profile width rows hc base hb
      (by simpa only [h7] using pair57)
  have beforeNine : k=9 → ∃ u : Fin 19, ∃ A B C D : Fin 2,
      Terminal57NineThird.ActualProfile rows base u A B C D := by
    intro h9
    have ht : (rows.getD (base+57) []).getD 2 0=7 := by
      simpa only [h9,↓reduceIte] using third57
    exact Terminal57NineThird.caps_phase57_nine_third_profile width rows hc base hb
      (by simpa only [h9] using pair57) (by rw [ht]; decide)
  obtain ⟨Y,Z,E,F,G,H,later⟩ := Terminal61Third.caps_phase61_third_profile
    width rows hc base hb
  have heads := actual_heads width rows hc base hb
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x0 := (rows.getD (base+57) []).getD 3 0
  have p57raw : (rows.getD (base+57) []).take 4=
      [8,k,if k=7 then 4 else 7,x0] := by
    calc
      _ = (rows.getD (base+57) []).take 3 ++ [x0] :=
        take_succ_getD _ 3 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [8,k,if k=7 then 4 else 7,x0] :=
        congrArg (fun q : List Nat => q ++ [x0]) hentry
  have xb : x0≤18 := ports57.2.2.1 x0
    (List.mem_of_mem_take (by rw [p57raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xeq : x.val=(rows.getD (base+57) []).getD 3 0 := rfl
  have p57 : (rows.getD (base+57) []).take 4=source k x := p57raw
  obtain ⟨a,acut,e57⟩ := actual_forward width rows hc base hb
    57 (by decide) 4 (by decide) hw4 4 (by decide)
  have p58 : (rows.getD (base+58) []).take 4=row58 k x a := by
    change (rows.getD (base+58) []).take 4=
      (step 57 ((rows.getD (base+57) []).take 4) a.val).take 4 at e57
    simpa only [p57,row58] using e57
  obtain ⟨b,bcut,e58⟩ := actual_forward width rows hc base hb
    58 (by decide) 4 (by decide) hw4 4 (by decide)
  have p59 : (rows.getD (base+59) []).take 4=row59 k x a b := by
    change (rows.getD (base+59) []).take 4=
      (step 58 ((rows.getD (base+58) []).take 4) b.val).take 4 at e58
    simpa only [p58,row59] using e58
  obtain ⟨c,ccut,e59⟩ := actual_forward width rows hc base hb
    59 (by decide) 4 (by decide) hw4 4 (by decide)
  have p60 : (rows.getD (base+60) []).take 4=row60 k x a b c := by
    change (rows.getD (base+60) []).take 4=
      (step 59 ((rows.getD (base+59) []).take 4) c.val).take 4 at e59
    simpa only [p59,row60] using e59
  obtain ⟨d,dcut,e60⟩ := actual_forward width rows hc base hb
    60 (by decide) 4 (by decide) hw4 3 (by decide)
  have p61 : (rows.getD (base+61) []).take 3=row61 k x a b c d := by
    change (rows.getD (base+61) []).take 3=
      (step 60 ((rows.getD (base+60) []).take 4) d.val).take 3 at e60
    simpa only [p60,row61] using e60
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=
      (x.val+a.val)/10 := by
    exact actual_cut3 width rows hc _ (phase_lt base 57 hb (by decide))
      hw4 (source k x) p57 a acut
  have cut58 := actual_cut3 width rows hc _ (phase_lt base 58 hb (by decide))
    hw4 (row58 k x a) p58 b bcut
  have cut59 := actual_cut3 width rows hc _ (phase_lt base 59 hb (by decide))
    hw4 (row59 k x a b) p59 c ccut
  have cut60 := actual_cut3 width rows hc _ (phase_lt base 60 hb (by decide))
    hw4 (row60 k x a b c) p60 d dcut
  have value61 : (rows.getD (base+61) []).getD 1 0=
      (row61 k x a b c d).getD 1 0 := take_value _ _ 3 1 (by decide) p61
  have third61 : (rows.getD (base+61) []).getD 2 0=
      (row61 k x a b c d).getD 2 0 := take_value _ _ 3 2 (by decide) p61
  have gate58 : (row58 k x a).getD 0 0=16 :=
    (take_value _ _ 4 0 (by decide) p58).symm.trans heads.1
  have gate59 : (row59 k x a b).getD 0 0=15 :=
    (take_value _ _ 4 0 (by decide) p59).symm.trans heads.2.1
  have gate60 : (row60 k x a b c).getD 0 0=11 :=
    (take_value _ _ 4 0 (by decide) p60).symm.trans heads.2.2.1
  have gate61 : (row61 k x a b c d).getD 0 0=7 :=
    (take_value _ _ 3 0 (by decide) p61).symm.trans heads.2.2.2
  have gateSeven : k=7 → PriorSeven x a b c d := by
    intro h7
    obtain ⟨u,A,B,C,D,prior⟩ := beforeSeven h7
    have u4 : u.val=4 := prior.third57_eq.trans
      (by simpa only [h7,↓reduceIte] using third57)
    have alink : A.val=(x.val+a.val)/10 := prior.carry57_eq.trans cut57
    have blink : B.val=((row58 k x a).getD 3 0+b.val)/10 :=
      prior.carry58_eq.trans cut58
    have rule : Terminal57SevenThird.Selection 4 ((x.val+a.val)/10)
        (((row58 k x a).getD 3 0+b.val)/10)
        ((rows.getD (base+61) []).getD 1 0) := by
      simpa only [u4,alink,blink] using prior.selection
    have cone : ((row59 k x a b).getD 3 0+c.val)/10=1 :=
      cut59.symm.trans (prior.carry59_eq.symm.trans prior.carry59_one)
    unfold PriorSeven
    exact ⟨by simpa only [h7,value61] using rule,
      by simpa only [h7] using cone⟩
  have gateNine : k=9 → PriorNine x a b c d := by
    intro h9
    obtain ⟨u,A,B,C,D,prior⟩ := beforeNine h9
    have alink : A.val=(x.val+a.val)/10 := prior.carry57_eq.trans cut57
    have clink : C.val=((row59 k x a b).getD 3 0+c.val)/10 :=
      prior.carry59_eq.trans cut59
    have dlink : D.val=((row60 k x a b c).getD 3 0+d.val)/10 :=
      prior.carry60_eq.trans cut60
    have rule : Terminal57NineThird.Selection ((x.val+a.val)/10)
        (((row59 k x a b).getD 3 0+c.val)/10)
        (((row60 k x a b c).getD 3 0+d.val)/10)
        ((rows.getD (base+61) []).getD 1 0) := by
      simpa only [alink,clink,dlink] using prior.selection
    unfold PriorNine
    simpa only [h9,value61] using rule
  have actualThirdValues : Terminal61Third.ThirdValues
      ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0) := by
    have values := Terminal61Third.selected_thirds Y.val Z.val E.val
      ((rows.getD (base+65) []).getD 1 0) later.selection
    simpa only [later.second61_eq,later.third61_eq] using values
  have gateThirdValues : Terminal61Third.ThirdValues
      ((row61 k x a b c d).getD 1 0) ((row61 k x a b c d).getD 2 0) := by
    simpa only [value61,third61] using actualThirdValues
  have selected := certificate k x a b c d hk
    gate58 gate59 gate60 gate61 gateSeven gateNine gateThirdValues
  have rule : Selection k x.val a.val
      ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0) := by
    rw [value61,third61]
    exact selected
  refine ⟨x,a,b,c,d,?_⟩
  exact {
    prior_seven := beforeSeven
    prior_nine := beforeNine
    later61 := ⟨Y,Z,E,F,G,H,later⟩
    fourth57_eq := xeq
    carry57_eq := acut
    carry58_eq := bcut
    carry59_eq := ccut
    carry60_eq := dcut
    prefix57 := p57
    prefix58 := p58
    prefix59 := p59
    prefix60 := p60
    prefix61 := p61
    cut57_link := cut57
    cut58_link := cut58
    cut59_link := cut59
    cut60_link := cut60
    selection := rule
  }

theorem caps_phase57_fourth_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k : Nat) (hk : k=7 ∨ k=9)
    (hentry : (rows.getD (base+57) []).take 3=[8,k,if k=7 then 4 else 7]) :
    Selection k ((rows.getD (base+57) []).getD 3 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4)
      ((rows.getD (base+61) []).getD 1 0)
      ((rows.getD (base+61) []).getD 2 0) := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_fourth_profile width rows hc base hb k hk hentry
  simpa only [p.fourth57_eq,p.carry57_eq] using p.selection

theorem caps_phase57_seven_fourth_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,7,4]) :
    10≤(rows.getD (base+57) []).getD 3 0 ∧
    ((rows.getD (base+57) []).getD 3 0=10 →
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 4=1) ∧
    (rows.getD (base+61) []).getD 1 0=6 ∧
    (rows.getD (base+61) []).getD 2 0∈[3,4,8,9] := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_fourth_profile width rows hc base hb
    7 (Or.inl rfl) hentry
  have result := selected_seven 7 x.val a.val
    ((rows.getD (base+61) []).getD 1 0) ((rows.getD (base+61) []).getD 2 0)
    p.selection rfl
  simpa only [p.fourth57_eq,p.carry57_eq] using result

theorem caps_phase57_nine_fourth_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 3=[8,9,7]) :
    (rows.getD (base+57) []).getD 3 0∈[2,3,4,7,8,13,18] ∧
    (rows.getD (base+61) []).getD 1 0∈[6,8] ∧
    ((rows.getD (base+61) []).getD 1 0=8 →
      (rows.getD (base+61) []).getD 2 0=11) := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_fourth_profile width rows hc base hb
    9 (Or.inr rfl) hentry
  have result := selected_nine 9 x.val a.val
    ((rows.getD (base+61) []).getD 1 0) ((rows.getD (base+61) []).getD 2 0)
    p.selection rfl
  simpa only [p.fourth57_eq] using result

#print axioms caps_phase57_fourth_profile
#print axioms caps_phase57_fourth_selection
#print axioms caps_phase57_seven_fourth_selected
#print axioms caps_phase57_nine_fourth_selected
end W20ScalarT240.Terminal57Fourth
