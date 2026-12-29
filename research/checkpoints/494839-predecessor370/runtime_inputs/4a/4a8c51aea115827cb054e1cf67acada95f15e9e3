import P196.W20ScalarT240.Terminal57TwoNineRangeAlgebra
import P196.W20ScalarT240.Terminal57SixtyFiveRefined

namespace W20ScalarT240.Terminal57TwoNineRange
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

private theorem actual_cut2
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 3≤width)
    (p : List Nat) (hp : (rows.getD t []).take 3=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 3) :
    highCarryAt (rows.getD t []) (scalarCarry t) 2=(p.getD 2 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 2<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 2<3) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 2 =
        ((rows.getD t []).getD 2 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 3)/10 :=
      highCarryAt_eq _ _ 2 hi
    _ = (p.getD 2 0+a.val)/10 := by
      rw [take_value _ _ 3 2 (by decide) hp,←ha]

private theorem carry61_of_eight (a : Nat)
    (h : Terminal61Two.Selection 8 a) : a=1 := by
  rcases h with ⟨h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ | ⟨_,h⟩
  · omega
  · omega
  · omega
  · exact h

private theorem thirds61_of_eight (z : Nat)
    (h : Terminal57SixtyFive.ThirdValues61 8 z) : z∈[11,12,16,17] := by
  simpa [Terminal57SixtyFive.ThirdValues61] using h

/-- The entire accepted61/65/69 history and every new actual cut3 are retained. -/
structure ActualProfile (rows : List (List Nat)) (base k : Nat)
    (x : Fin 19) (a b c d : Fin 2) : Prop where
  future : Terminal57SixtyFive.Actual61Profile rows base
  third57_eq : x.val=(rows.getD (base+57) []).getD 2 0
  carry57_eq : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3
  carry58_eq : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 3
  carry59_eq : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3
  carry60_eq : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 3
  prefix57 : (rows.getD (base+57) []).take 3=[8,k,x.val]
  prefix58 : (rows.getD (base+58) []).take 3=row58 k x a
  prefix59 : (rows.getD (base+59) []).take 3=row59 k x a b
  prefix60 : (rows.getD (base+60) []).take 3=row60 k x a b c
  prefix61 : (rows.getD (base+61) []).take 2=row61 k x a b c d
  cut57_link : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=
    (x.val+a.val)/10
  cut58_link : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 2=
    ((row58 k x a).getD 2 0+b.val)/10
  cut59_link : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=
    ((row59 k x a b).getD 2 0+c.val)/10
  cut60_link : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 2=
    ((row60 k x a b c).getD 2 0+d.val)/10
  selection : Selected k x a b c d

theorem caps_phase57_new_ranges_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (k : Nat) (hpair : (rows.getD (base+57) []).take 2=[8,k])
    (hentry : EntryDomain k ((rows.getD (base+57) []).getD 2 0)) :
    ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base k x a b c d := by
  have hw3 : 3≤width := Nat.le_trans (by decide : 3≤5) (caps_width_five width rows hc)
  have future := Terminal57SixtyFive.caps_phase61_refined_profile width rows hc base hb
  obtain ⟨Y,Z,E,F,G,H,later⟩ := future.earlier61
  obtain ⟨A,B,C,D,old⟩ := later.earlier61
  have second61 : (rows.getD (base+61) []).getD 1 0∈[1,4,6,8] := by
    simpa only [old.second61_eq] using
      Terminal61Two.selected_values Y.val A.val old.selection
  have heads := actual_heads width rows hc base hb
  have ports57 := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  let x0 := (rows.getD (base+57) []).getD 2 0
  have p57raw : (rows.getD (base+57) []).take 3=[8,k,x0] := by
    calc
      _ = (rows.getD (base+57) []).take 2 ++ [x0] :=
        take_succ_getD _ 2 (by
          rw [ports57.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<3) hw3)
      _ = [8,k,x0] := congrArg (fun q : List Nat => q ++ [x0]) hpair
  have xb : x0≤18 := ports57.2.2.1 x0
    (List.mem_of_mem_take (by rw [p57raw]; simp))
  let x : Fin 19 := ⟨x0,Nat.lt_succ_of_le xb⟩
  have xeq : x.val=(rows.getD (base+57) []).getD 2 0 := rfl
  have p57 : (rows.getD (base+57) []).take 3=[8,k,x.val] := p57raw
  obtain ⟨a,acut,e57⟩ := actual_forward width rows hc base hb
    57 (by decide) 3 (by decide) hw3 3 (by decide)
  have p58 : (rows.getD (base+58) []).take 3=row58 k x a := by
    change (rows.getD (base+58) []).take 3=
      (step 57 ((rows.getD (base+57) []).take 3) a.val).take 3 at e57
    simpa only [p57,row58] using e57
  obtain ⟨b,bcut,e58⟩ := actual_forward width rows hc base hb
    58 (by decide) 3 (by decide) hw3 3 (by decide)
  have p59 : (rows.getD (base+59) []).take 3=row59 k x a b := by
    change (rows.getD (base+59) []).take 3=
      (step 58 ((rows.getD (base+58) []).take 3) b.val).take 3 at e58
    simpa only [p58,row59] using e58
  obtain ⟨c,ccut,e59⟩ := actual_forward width rows hc base hb
    59 (by decide) 3 (by decide) hw3 3 (by decide)
  have p60 : (rows.getD (base+60) []).take 3=row60 k x a b c := by
    change (rows.getD (base+60) []).take 3=
      (step 59 ((rows.getD (base+59) []).take 3) c.val).take 3 at e59
    simpa only [p59,row60] using e59
  obtain ⟨d,dcut,e60⟩ := actual_forward width rows hc base hb
    60 (by decide) 3 (by decide) hw3 2 (by decide)
  have p61 : (rows.getD (base+61) []).take 2=row61 k x a b c d := by
    change (rows.getD (base+61) []).take 2=
      (step 60 ((rows.getD (base+60) []).take 3) d.val).take 2 at e60
    simpa only [p60,row61] using e60
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=
      (x.val+a.val)/10 :=
    actual_cut2 width rows hc _ (phase_lt base 57 hb (by decide))
      hw3 [8,k,x.val] p57 a acut
  have cut58 := actual_cut2 width rows hc _ (phase_lt base 58 hb (by decide))
    hw3 (row58 k x a) p58 b bcut
  have cut59 := actual_cut2 width rows hc _ (phase_lt base 59 hb (by decide))
    hw3 (row59 k x a b) p59 c ccut
  have cut60 := actual_cut2 width rows hc _ (phase_lt base 60 hb (by decide))
    hw3 (row60 k x a b c) p60 d dcut
  have value61 : (rows.getD (base+61) []).getD 1 0=
      (row61 k x a b c d).getD 1 0 := take_value _ _ 2 1 (by decide) p61
  have h58 : (row58 k x a).getD 0 0=16 :=
    (take_value _ _ 3 0 (by decide) p58).symm.trans heads.1
  have h59 : (row59 k x a b).getD 0 0=15 :=
    (take_value _ _ 3 0 (by decide) p59).symm.trans heads.2.1
  have h60 : (row60 k x a b c).getD 0 0=11 :=
    (take_value _ _ 3 0 (by decide) p60).symm.trans heads.2.2.1
  have h61 : (row61 k x a b c d).getD 0 0=7 :=
    (take_value _ _ 2 0 (by decide) p61).symm.trans heads.2.2.2
  have sel := certificate k x a b c d
    (by simpa only [xeq] using hentry) h58 h59 h60 h61
    (by rw [←value61]; exact second61)
  exact ⟨x,a,b,c,d,{
    future := future
    third57_eq := xeq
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
    selection := sel
  }⟩

theorem caps_phase57_nine_new_range_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+57) []).take 2=[8,9])
    (hthird : (rows.getD (base+57) []).getD 2 0∈[11,12,13,14,15]) : False := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_new_ranges_profile width rows hc base hb 9
    hpair (Or.inr ⟨rfl,hthird⟩)
  have impossible : (9 : Nat)=2 := p.selection.1
  omega

/-- All new fixed rows and ports are joined to the complete future on the same rows. -/
structure TwoProfile (rows : List (List Nat)) (base : Nat) : Prop where
  original : ∃ x : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base 2 x a b c d
  prefix57 : (rows.getD (base+57) []).take 3=[8,2,10]
  prefix58 : (rows.getD (base+58) []).take 3=[16,5,0]
  prefix59 : (rows.getD (base+59) []).take 3=[15,12,5]
  prefix60 : (rows.getD (base+60) []).take 3=[11,5,12]
  prefix61 : (rows.getD (base+61) []).take 2=[7,8]
  carry57_three_zero :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 3=0
  carry59_three_one :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 3=1
  carry57_two_one :
    highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=1
  carry58_two_zero :
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 2=0
  carry59_two_zero :
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=0
  carry60_two_one :
    highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 2=1
  carry61_two_one :
    highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 2=1
  third61_values : (rows.getD (base+61) []).getD 2 0∈[11,12,16,17]

theorem caps_phase57_two_new_range_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hpair : (rows.getD (base+57) []).take 2=[8,2])
    (hthird : (rows.getD (base+57) []).getD 2 0∈[9,10,11,12,13,14,15,16,17]) :
    TwoProfile rows base := by
  obtain ⟨x,a,b,c,d,p⟩ := caps_phase57_new_ranges_profile width rows hc base hb 2
    hpair (Or.inl ⟨rfl,hthird⟩)
  rcases p.selection with ⟨_,hx,ha,hc59,h58,h59,h60,h61⟩
  have q57 : (rows.getD (base+57) []).take 3=[8,2,10] := by
    simpa only [hx] using p.prefix57
  have q58 : (rows.getD (base+58) []).take 3=[16,5,0] := p.prefix58.trans h58
  have q59 : (rows.getD (base+59) []).take 3=[15,12,5] := p.prefix59.trans h59
  have q60 : (rows.getD (base+60) []).take 3=[11,5,12] := p.prefix60.trans h60
  have q61 : (rows.getD (base+61) []).take 2=[7,8] := p.prefix61.trans h61
  have links := selected_links b d
  have cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 2=1 := by
    calc
      _ = (x.val+a.val)/10 := p.cut57_link
      _ = 1 := by rw [hx,ha]
  have cut58 : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 2=0 := by
    calc
      _ = ((row58 2 x a).getD 2 0+b.val)/10 := p.cut58_link
      _ = (0+b.val)/10 := by rw [h58]; rfl
      _ = 0 := links.2.1
  have cut59 : highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 2=0 := by
    calc
      _ = ((row59 2 x a b).getD 2 0+c.val)/10 := p.cut59_link
      _ = 0 := by rw [h59,hc59]; rfl
  have cut60 : highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 2=1 := by
    calc
      _ = ((row60 2 x a b c).getD 2 0+d.val)/10 := p.cut60_link
      _ = (12+d.val)/10 := by rw [h60]; rfl
      _ = 1 := links.2.2.2
  have second61 : (rows.getD (base+61) []).getD 1 0=8 :=
    take_value _ _ 2 1 (by decide) q61
  obtain ⟨Y,Z,A,B,C,D,prior⟩ := p.future.earlier61
  obtain ⟨E,F,G,H,old⟩ := prior.earlier61
  have sel61 : Terminal61Two.Selection 8 E.val := by
    simpa only [old.second61_eq,second61] using old.selection
  have cut61 : highCarryAt (rows.getD (base+61) []) (scalarCarry (base+61)) 2=1 :=
    old.carry61_eq.symm.trans (carry61_of_eight E.val sel61)
  have thirds := Terminal57SixtyFive.caps_phase61_refined_thirds width rows hc base hb
  rw [second61] at thirds
  exact {
    original := ⟨x,a,b,c,d,p⟩
    prefix57 := q57
    prefix58 := q58
    prefix59 := q59
    prefix60 := q60
    prefix61 := q61
    carry57_three_zero := p.carry57_eq.symm.trans ha
    carry59_three_one := p.carry59_eq.symm.trans hc59
    carry57_two_one := cut57
    carry58_two_zero := cut58
    carry59_two_zero := cut59
    carry60_two_one := cut60
    carry61_two_one := cut61
    third61_values := thirds61_of_eight _ thirds
  }

#print axioms caps_phase57_new_ranges_profile
#print axioms caps_phase57_nine_new_range_excluded
#print axioms caps_phase57_two_new_range_profile
end W20ScalarT240.Terminal57TwoNineRange
