import P196.W20ScalarT240.Terminal56SixFourHigh59Algebra
import P196.W20ScalarT240.Terminal55ThreeFiveSevenActual
import P196.W20ScalarT240.Terminal57SevenFourteenHighCutsActual

namespace W20ScalarT240.Terminal56SixFourHigh59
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


private theorem take_getD (q : List Nat) (n i : Nat) (hi : i<n) :
    (q.take n).getD i 0=q.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte]

private theorem shifted_cell (width t : Nat) (src dst : List Nat)
    (he : edgeB width t src dst=true) (hg : clock t=1) (ha : advance t≠1)
    (i : Nat) (hi0 : 0<i) (hi : i<width) :
    dst.getD i 0=lowDigitAt src (leftLow t (cut t)) i+
      highDigitAt src (scalarCarry t) (i-1) := by
  have h := he
  simp only [edgeB,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨_,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,hout⟩
  simp only [ha,↓reduceIte,Bool.and_eq_true,decide_eq_true_eq] at hout
  have ht : ((rawWindow width t src).take width).getD i 0=dst.getD i 0 :=
    congrArg (fun q : List Nat => q.getD i 0) hout.1
  rw [take_getD _ width i hi] at ht
  have hr := rawWindow_getD width t i src hi
  simp only [hg,Nat.one_ne_zero,show i≠0 by omega,↓reduceIte] at hr
  exact ht.symm.trans hr


private theorem bit_cases (a : Fin 2) : a.val=0 ∨ a.val=1 := by
  have ha := a.isLt
  omega

private theorem sum_lower (a b : Nat) (hb : 7≤b) : 7≤a+b := by omega

private theorem incompatible_bounds (n : Nat) (hlo : 7≤n) (hhi : n≤6) : False := by
  omega

theorem caps_phase57_seven_ten_high59_sixth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+57) []).take 5=[8,9,7,7,10])
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1) :
    (rows.getD (base+57) []).getD 5 0=4 ∨
      (rows.getD (base+57) []).getD 5 0=9 := by
  have entry4 : (rows.getD (base+57) []).take 4=[8,9,7,7] := by
    have cropped := congrArg (List.take 4) hentry
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5),List.take] using cropped
  have hw6 := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_width_six
    width rows hc base hb entry4
  obtain ⟨Z,A,B,C,D,prior⟩ :=
    Terminal57SevenFourthFifth.caps_phase57_seven_fourth_fifth_profile
      width rows hc base hb entry4
  have value10 : (rows.getD (base+57) []).getD 4 0=10 :=
    take_value _ [8,9,7,7,10] 5 4 (by decide) hentry
  have Z10 : Z.val=10 := prior.zval.trans value10
  have shape := ten_rows _ _ _ _ _ _ _ _ prior.scalar Z10
  have h57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=0 :=
    prior.acut.symm.trans shape.1
  have q59five : (rows.getD (base+59) []).take 5=[15,16,14,11,6] :=
    prior.q59.trans shape.2.2.1
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let value := (rows.getD (base+57) []).getD 5 0
  have sixRaw : (rows.getD (base+57) []).take 6=[8,9,7,7,10,value] := by
    calc
      _ = (rows.getD (base+57) []).take 5 ++ [value] :=
        take_succ_getD _ 5 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
      _ = [8,9,7,7,10,value] :=
        congrArg (fun q : List Nat => q ++ [value]) hentry
  have valueBound : value≤18 := ports57.2.2.1 value
    (List.mem_of_mem_take (by rw [sixRaw]; simp))
  let z : Fin 19 := ⟨value,Nat.lt_succ_of_le valueBound⟩
  have q57 : (rows.getD (base+57) []).take 6=[8,9,7,7,10,z.val] := sixRaw
  obtain ⟨a,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have q58 : (rows.getD (base+58) []).take 6=row58 z a := by
    change (rows.getD (base+58) []).take 6=
      (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
    simpa only [q57,row58] using out57
  obtain ⟨b,bcut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have q59 : (rows.getD (base+59) []).take 6=row59 z a b := by
    change (rows.getD (base+59) []).take 6=
      (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
    simpa only [q58,row59] using out58
  obtain ⟨c,ccut,_out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have gate57 : (z.val+a.val)/10=0 := by
    have rec := actual_cut width rows hc (base+57)
      (phase_lt base 57 hb (by decide)) 5 hw6 _ q57 a acut
    change highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=
      (z.val+a.val)/10 at rec
    exact rec.symm.trans h57
  have gate59 : ((row59 z a b).getD 5 0+c.val)/10=1 :=
    (actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
      5 hw6 _ q59 c ccut).symm.trans h59
  rcases ten_certificate z a b c gate57 gate59 with bad | good
  · have value59 : (rows.getD (base+59) []).getD 5 0=9 :=
      (take_value _ (row59 z a b) 6 5 (by decide) q59).trans bad.1
    have ports59 := edge_ports width (base+59) _ _
      (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
    have q59nine : (rows.getD (base+59) []).take 6=[15,16,14,11,6,9] := by
      calc
        _ = (rows.getD (base+59) []).take 5 ++ [(rows.getD (base+59) []).getD 5 0] :=
          take_succ_getD _ 5 (by
            rw [ports59.1]
            exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
        _ = [15,16,14,11,6,9] := by rw [q59five,value59] <;> rfl
    exact False.elim (Terminal57SevenFourteenHighCuts.caps_phase59_six_nine_high_cut_excluded
      width rows hc base hb q59nine (ccut.symm.trans bad.2))
  · exact good.1

/-- The two adjacent shifted54 columns retain the actual low5 recurrence
and the actual high5/high6 recurrence on the same source row. -/
theorem caps_phase55_twelve_seventh_lower
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (h54 : (rows.getD (base+54) []).getD 4 0=4 ∨
      (rows.getD (base+54) []).getD 4 0=13)
    (h55 : (rows.getD (base+55) []).getD 5 0=12) :
    7≤(rows.getD (base+55) []).getD 6 0 := by
  have edge54 := actual_edge width rows hc (base+54) (phase_lt base 54 hb (by decide))
  rw [(phase_facts base 54 hb (by decide)).2.1] at edge54
  have ports54 := edge_ports width (base+54) _ _ edge54
  have hi4 : 4<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<7) hw7
  have hi5 : 5<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<7) hw7
  obtain ⟨i,value54⟩ : ∃ i : Fin 2,
      (rows.getD (base+54) []).getD 4 0=4+9*i.val := by
    rcases h54 with h4 | h13
    · exact ⟨0,h4⟩
    · exact ⟨1,h13⟩
  let uv := (rows.getD (base+54) []).getD 5 0
  have append54 := take_succ_getD (rows.getD (base+54) []) 5 hi5
  have ub : uv≤18 := ports54.2.2.1 uv
    (List.mem_of_mem_take (by rw [append54]; simp [uv]))
  let u : Fin 19 := ⟨uv,Nat.lt_succ_of_le ub⟩
  let l : Fin 2 := ⟨lowCarryAt (rows.getD (base+54) [])
    (leftLow (base+54) (cut (base+54))) 4,Nat.lt_succ_of_le (ports54.2.2.2.1 4)⟩
  let h : Fin 2 := ⟨highCarryAt (rows.getD (base+54) [])
    (scalarCarry (base+54)) 6,Nat.lt_succ_of_le (ports54.2.2.2.2.1 6)⟩
  have low5 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 5=(4+9*i.val+l.val)/10 := by
    have col := column_equations (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) (scalarCarry (base+54)) 4 hi4
    simpa only [value54] using col.1
  have high5 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5=
      (u.val+h.val)/10 :=
    highCarryAt_eq _ _ 5 hi5
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have linked5 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    5 (by decide) (Nat.lt_of_lt_of_le (by decide : 5<7) hw7)
  rw [h55,lowDigitAt_eq _ _ 5 hi5,highDigitAt_eq _ _ 4 hi4,
    value54,low5,high5] at linked5
  have reflected : 7≤highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5 := by
    rw [highDigitAt_eq _ _ 5 hi5]
    exact reflection_lower i u l h linked5.symm
  have linked6 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    6 (by decide) (Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
  rw [linked6]
  exact sum_lower _ _ reflected
theorem caps_phase56_six_fifteen_four_high59_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (hfour : (rows.getD (base+56) []).getD 5 0=4)
    (h59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1) :
    False := by
  have hw7 := Terminal56SixSixth.caps_phase56_six_sixth_width_seven
    width rows hc base hb h56 (Or.inr h15)
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    Terminal55ThreeFiveSeven.caps_phase56_six_fifteen_refined_profile
      width rows hc base hb h56 h15
  have y4 : y.val=4 := p.prior.yval.trans hfour
  have q57 : (rows.getD (base+57) []).take 5=[8,9,7,7,10] :=
    p.prior.q57.trans (profile_four _ _ _ _ p.prior.scalar y4).2
  have image : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=4 :=
    (take_value _ ((step 55 [7,6,3,5,7,v.val] f.val).take 6) 6 5
      (by decide) p.q56).symm.trans hfour
  obtain ⟨v12,f0⟩ := tail_inverse v f p.link55 image
  have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,7,12] := by
    simpa only [v12] using p.q55
  have cut55six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 :=
    p.fcut.symm.trans f0
  have chosen := caps_phase57_seven_ten_high59_sixth_values
    width rows hc base hb q57 h59
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let uv := (rows.getD (base+55) []).getD 6 0
  have sevenRaw : (rows.getD (base+55) []).take 7=[7,6,3,5,7,12,uv] := by
    calc
      _ = (rows.getD (base+55) []).take 6 ++ [uv] :=
        take_succ_getD _ 6 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 6<7) hw7)
      _ = [7,6,3,5,7,12,uv] :=
        congrArg (fun q : List Nat => q ++ [uv]) q55six
  have ub : uv≤18 := ports55.2.2.1 uv
    (List.mem_of_mem_take (by rw [sevenRaw]; simp))
  let u : Fin 19 := ⟨uv,Nat.lt_succ_of_le ub⟩
  have q55seven : (rows.getD (base+55) []).take 7=[7,6,3,5,7,12,u.val] := sevenRaw
  obtain ⟨j,jcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  have q56seven : (rows.getD (base+56) []).take 7=row56seven u j := by
    change (rows.getD (base+56) []).take 7=
      (step 55 ((rows.getD (base+55) []).take 7) j.val).take 7 at out55
    simpa only [q55seven,row56seven] using out55
  obtain ⟨k,kcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have q57six : (rows.getD (base+57) []).take 6=row57six u j k := by
    change (rows.getD (base+57) []).take 6=
      (step 56 ((rows.getD (base+56) []).take 7) k.val).take 6 at out56
    simpa only [q56seven,row57six] using out56
  have gate55 : (u.val+j.val)/10=0 := by
    have rec := actual_cut width rows hc (base+55)
      (phase_lt base 55 hb (by decide)) 6 hw7 _ q55seven j jcut
    change highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=
      (u.val+j.val)/10 at rec
    exact rec.symm.trans cut55six
  have value57 : (rows.getD (base+57) []).getD 5 0=(row57six u j k).getD 5 0 :=
    take_value _ (row57six u j k) 6 5 (by decide) q57six
  have imageChoice : (row57six u j k).getD 5 0=4 ∨ (row57six u j k).getD 5 0=9 := by
    rcases chosen with h4 | h9
    · exact Or.inl (value57.symm.trans h4)
    · exact Or.inr (value57.symm.trans h9)
  have upper : u.val≤6 := two_edge_upper u j k gate55 imageChoice
  have value55 : (rows.getD (base+55) []).getD 5 0=12 :=
    take_value _ [7,6,3,5,7,12] 6 5 (by decide) q55six
  have lower := caps_phase55_twelve_seventh_lower width rows hc base hb
    hw7 p.fifth54 value55
  exact incompatible_bounds u.val lower upper

theorem caps_phase56_six_fifteen_four_cut59_zero
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (hfour : (rows.getD (base+56) []).getD 5 0=4) :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 := by
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  let c : Fin 2 := ⟨highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5,
    Nat.lt_succ_of_le (ports59.2.2.2.2.1 5)⟩
  rcases bit_cases c with c0 | c1
  · exact c0
  · exact False.elim (caps_phase56_six_fifteen_four_high59_excluded
      width rows hc base hb h56 h15 hfour c1)

structure FutureProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2) : Prop where
  prior : Terminal55ThreeFiveSeven.FifteenProfile rows base i y z g A B C D v f
  four : y.val=4
  source12 : v.val=12
  fzero : f.val=0
  cut55six : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0
  cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0
  q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,12]
  q57 : (rows.getD (base+57) []).take 5=[8,9,7,7,10]
  q58 : (rows.getD (base+58) []).take 5=[16,18,14,15,0]
  q59 : (rows.getD (base+59) []).take 5=[15,16,14,11,6]
  q60 : (rows.getD (base+60) []).take 5=[11,14,10,3,13]
  q61 : (rows.getD (base+61) []).take 4=[7,6,4,7]
  cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=1

theorem caps_phase56_six_fifteen_four_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (hfour : (rows.getD (base+56) []).getD 5 0=4) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
      FutureProfile rows base i y z g A B C D v f := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    Terminal55ThreeFiveSeven.caps_phase56_six_fifteen_refined_profile
      width rows hc base hb h56 h15
  have y4 : y.val=4 := p.prior.yval.trans hfour
  have q57 : (rows.getD (base+57) []).take 5=[8,9,7,7,10] :=
    p.prior.q57.trans (profile_four _ _ _ _ p.prior.scalar y4).2
  have image : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=4 :=
    (take_value _ ((step 55 [7,6,3,5,7,v.val] f.val).take 6) 6 5
      (by decide) p.q56).symm.trans hfour
  obtain ⟨v12,f0⟩ := tail_inverse v f p.link55 image
  have q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,12] := by
    simpa only [v12] using p.q55
  have cut59 := caps_phase56_six_fifteen_four_cut59_zero
    width rows hc base hb h56 h15 hfour
  have z10 : z.val=10 := p.prior.later.zval.trans
    (take_value _ [8,9,7,7,10] 5 4 (by decide) q57)
  have shape := ten_rows _ _ _ _ _ _ _ _ p.prior.later.scalar z10
  have C0 : C.val=0 := p.prior.later.ccut.trans cut59
  have q58 : (rows.getD (base+58) []).take 5=[16,18,14,15,0] :=
    p.prior.later.q58.trans shape.2.1
  have q59 : (rows.getD (base+59) []).take 5=[15,16,14,11,6] :=
    p.prior.later.q59.trans shape.2.2.1
  have q60 : (rows.getD (base+60) []).take 5=[11,14,10,3,13] := by
    have image60 := p.prior.later.q60.trans shape.2.2.2.1
    simpa only [C0] using image60
  have q61 : (rows.getD (base+61) []).take 4=[7,6,4,7] := by
    have image61 := p.prior.later.q61.trans shape.2.2.2.2
    simpa only [C0] using image61
  have entry4 : (rows.getD (base+57) []).take 4=[8,9,7,7] := by
    have cropped := congrArg (List.take 4) q57
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5),List.take] using cropped
  have late := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_late_pairs
    width rows hc base hb entry4
  have value61 : (rows.getD (base+61) []).getD 3 0=7 :=
    take_value _ [7,6,4,7] 4 3 (by decide) q61
  rw [value61] at late
  have cut64 := late_seven_one _ late
  exact ⟨i,y,z,g,A,B,C,D,v,f,{
    prior := p
    four := y4
    source12 := v12
    fzero := f0
    cut55six := p.fcut.symm.trans f0
    cut59 := cut59
    q55 := q55
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := q60
    q61 := q61
    cut64 := cut64 }⟩

theorem caps_phase56_six_fifteen_four_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (hfour : (rows.getD (base+56) []).getD 5 0=4) :
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=0 ∧
    (rows.getD (base+61) []).take 4=[7,6,4,7] ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=1 := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    caps_phase56_six_fifteen_four_profile width rows hc base hb h56 h15 hfour
  exact ⟨p.cut55six,p.cut59,p.q61,p.cut64⟩

#print axioms caps_phase57_seven_ten_high59_sixth_values
#print axioms caps_phase55_twelve_seventh_lower
#print axioms caps_phase56_six_fifteen_four_high59_excluded
#print axioms caps_phase56_six_fifteen_four_cut59_zero
#print axioms caps_phase56_six_fifteen_four_profile
#print axioms caps_phase56_six_fifteen_four_future
end W20ScalarT240.Terminal56SixFourHigh59
