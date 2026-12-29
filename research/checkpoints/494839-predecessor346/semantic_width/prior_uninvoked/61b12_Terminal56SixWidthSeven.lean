import P196.W20ScalarT240.Terminal56SixFifthThreeActual
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal56SixWidthSeven
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
  Terminal56SixIncoming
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

private theorem phase54_head
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (rows.getD (base+54) []).getD 0 0=5 := by
  have h45 : (base+54)%80≠45 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have head := caps_head_bulk_except45 width rows hc (base+54)
    (phase_lt base 54 hb (by decide)) h45
  have fixed : (leftRow (base+54)).getD (cut (base+54)%20) 0=5 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  exact head.trans fixed

private theorem source54_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h55 : (rows.getD (base+55) []).take 4=[7,6,3,5]) :
    ∃ y z v : Fin 19, ∃ t b : Fin 2,
      t.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 2 ∧
      b.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4 ∧
      (rows.getD (base+54) []).take 4=[5,y.val,z.val,v.val] ∧
      (y.val=1 ∨ y.val=10) ∧
      (step 54 [5,y.val,z.val,v.val] b.val).take 4=[7,6,3,5] := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) (caps_width_five width rows hc)
  have hw2 : 2≤width := Nat.le_trans (by decide : 2≤4) hw4
  have ports54 := edge_ports width (base+54) _ _
    (actual_edge width rows hc _ (phase_lt base 54 hb (by decide)))
  have head54 := phase54_head width rows hc base hb
  let yv := (rows.getD (base+54) []).getD 1 0
  let zv := (rows.getD (base+54) []).getD 2 0
  let vv := (rows.getD (base+54) []).getD 3 0
  have one54 : (rows.getD (base+54) []).take 1=[5] := by
    have one := take_succ_getD (rows.getD (base+54) []) 0 (by
      rw [ports54.1]
      exact Nat.lt_of_lt_of_le (by decide : 0<4) hw4)
    simpa only [List.take_zero,List.nil_append,head54] using one
  have two54 : (rows.getD (base+54) []).take 2=[5,yv] := by
    calc
      _ = (rows.getD (base+54) []).take 1 ++ [yv] :=
        take_succ_getD _ 1 (by
          rw [ports54.1]
          exact Nat.lt_of_lt_of_le (by decide : 1<4) hw4)
      _ = [5,yv] := congrArg (fun q : List Nat => q ++ [yv]) one54
  have three54 : (rows.getD (base+54) []).take 3=[5,yv,zv] := by
    calc
      _ = (rows.getD (base+54) []).take 2 ++ [zv] :=
        take_succ_getD _ 2 (by
          rw [ports54.1]
          exact Nat.lt_of_lt_of_le (by decide : 2<4) hw4)
      _ = [5,yv,zv] := congrArg (fun q : List Nat => q ++ [zv]) two54
  have four54 : (rows.getD (base+54) []).take 4=[5,yv,zv,vv] := by
    calc
      _ = (rows.getD (base+54) []).take 3 ++ [vv] :=
        take_succ_getD _ 3 (by
          rw [ports54.1]
          exact Nat.lt_of_lt_of_le (by decide : 3<4) hw4)
      _ = [5,yv,zv,vv] := congrArg (fun q : List Nat => q ++ [vv]) three54
  have byv : yv≤18 := ports54.2.2.1 yv
    (List.mem_of_mem_take (by rw [four54]; simp))
  have bzv : zv≤18 := ports54.2.2.1 zv
    (List.mem_of_mem_take (by rw [four54]; simp))
  have bvv : vv≤18 := ports54.2.2.1 vv
    (List.mem_of_mem_take (by rw [four54]; simp))
  let y : Fin 19 := ⟨yv,Nat.lt_succ_of_le byv⟩
  let z : Fin 19 := ⟨zv,Nat.lt_succ_of_le bzv⟩
  let v : Fin 19 := ⟨vv,Nat.lt_succ_of_le bvv⟩
  have q54two : (rows.getD (base+54) []).take 2=[5,y.val] := two54
  have q54four : (rows.getD (base+54) []).take 4=[5,y.val,z.val,v.val] := four54
  have q55two : (rows.getD (base+55) []).take 2=[7,6] := by
    have cropped := congrArg (List.take 2) h55
    simpa only [List.take_take] using cropped
  obtain ⟨t,tcut,out54two⟩ := actual_forward width rows hc base hb
    54 (by decide) 2 (by decide) hw2 2 (by decide)
  have pairImage : (step 54 [5,y.val] t.val).take 2=[7,6] := by
    change (rows.getD (base+55) []).take 2=
      (step 54 ((rows.getD (base+54) []).take 2) t.val).take 2 at out54two
    rw [q54two] at out54two
    exact out54two.symm.trans q55two
  have selected := pair_inverse y t pairImage
  obtain ⟨b,bcut,out54four⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw4 4 (by decide)
  have image : (step 54 [5,y.val,z.val,v.val] b.val).take 4=[7,6,3,5] := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) b.val).take 4 at out54four
    rw [q54four] at out54four
    exact out54four.symm.trans h55
  exact ⟨y,z,v,t,b,tcut,bcut,q54four,selected,image⟩

private theorem getD_bound (q : List Nat) (i : Nat)
    (hq : ∀ x∈q, x≤18) : q.getD i 0≤18 := by
  induction q generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => exact hq x (by simp)
    | succ i =>
      exact ih i (by
        intro y hy
        exact hq y (by simp only [List.mem_cons]; exact Or.inr hy))

private theorem high_at_six (q : List Nat) (inward : Nat) (hlen : q.length=6) :
    highCarryAt q inward 6=inward := by
  change (norm (q.drop 6).reverse inward).2=inward
  rw [←hlen,List.drop_length]
  rfl

private theorem physical_inlet (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (hw : width=6) (t : Nat) (ht : t<240) :
    highCarryAt (rows.getD t []) (scalarCarry t) 6=scalarCarry t := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  exact high_at_six _ _ (ports.1.trans hw)

private theorem physical_value (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (hw : width=6) (t : Nat) (ht : t<240) :
    (rows.getD t []).getD 5 0=scalar t := by
  simpa only [tailDigit,hw] using caps_scalar_tail width rows hc t ht

private theorem width_six (width : Nat) (hw : 6≤width) (hn : ¬7≤width) :
    width=6 := by omega

private theorem small_source (u c : Nat) (cut : (u+c)/10=0) : u≤9 := by
  omega

private theorem last55_image (u s c : Nat) (hu : u≤9) :
    ((step 55 [7,6,3,5,u,s] c).take 6).getD 5 0=
      s%10+(s+c)%10 := by
  change (s+u/10)%10+(s+c)%10=s%10+(s+c)%10
  have hzero : u/10=0 := by omega
  simp only [hzero,Nat.add_zero]

private theorem physical_base (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160)
    (image : scalar (base+55)%10+
      (scalar (base+55)+scalarCarry (base+55))%10=scalar (base+56)) :
    base=160 := by
  rcases hb with rfl | rfl | rfl
  · change 13=14 at image
    exact False.elim ((by decide : ¬13=14) image)
  · change 1=2 at image
    exact False.elim ((by decide : ¬1=2) image)
  · rfl

private theorem physical160_fifth (v u L : Nat)
    (hv : v=3 ∨ v=12) (hu : u≤18) (hL : L≤1)
    (last : (2+(u+(v+L)/10)/10)%10+u%10=4) :
    (u+(v+L)/10)%10+(v+u/10)%10=5 := by
  have hq0 : u/10≤1 := by omega
  have hq1 : (u+1)/10≤1 := by omega
  rcases hv with rfl | rfl
  · have low : (3+L)/10=0 := by omega
    rw [low,Nat.add_zero] at last ⊢
    have lo : (2+u/10)%10=2+u/10 := by omega
    have hi : (3+u/10)%10=3+u/10 := by omega
    rw [lo] at last
    rw [hi]
    omega
  · have low : (12+L)/10=1 := by omega
    rw [low] at last ⊢
    have lo : (2+(u+1)/10)%10=2+(u+1)/10 := by omega
    have hi : (12+u/10)%10=2+u/10 := by omega
    rw [lo] at last
    rw [hi]
    have q0 : u/10=0 ∨ u/10=1 := by omega
    have q1 : (u+1)/10=0 ∨ (u+1)/10=1 := by omega
    rcases q0 with q0 | q0 <;> rcases q1 with q1 | q1 <;> omega

private theorem ten_not_selected : 10∉([6,7,12,15,16] : List Nat) := by
  decide


private theorem base160_fifth_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (hw : width=6)
    (h55 : (rows.getD (160+55) []).take 4=[7,6,3,5]) :
    (rows.getD (160+56) []).getD 4 0=10 := by
  have hb : 160=0 ∨ 160=80 ∨ 160=160 := Or.inr (Or.inr rfl)
  have hw5 : 5≤width := by simpa only [hw] using (by decide : 5≤6)
  obtain ⟨y,z,v,t,b,tcut,bcut,q54,hy,image54⟩ :=
    source54_profile width rows hc 160 hb h55
  have selected := Terminal56SixFifthThree.source_fourth y.val z v b hy image54
  have edge54raw := actual_edge width rows hc (160+54) (by decide)
  have ports54 := edge_ports width (160+54) _ _ edge54raw
  have edge54 : edgeB width (160+54) (rows.getD (160+54) [])
      (rows.getD (160+55) [])=true := by
    simpa only [show (160+54+1)%240=160+55 by decide] using edge54raw
  have idx3 : 3<(rows.getD (160+54) []).length := by
    rw [ports54.1,hw]
    decide
  have idx4 : 4<(rows.getD (160+54) []).length := by
    rw [ports54.1,hw]
    decide
  have idx5 : 5<(rows.getD (160+54) []).length := by
    rw [ports54.1,hw]
    decide
  let u := (rows.getD (160+54) []).getD 4 0
  let L := lowCarryAt (rows.getD (160+54) [])
    (leftLow (160+54) (cut (160+54))) 3
  have hu : u≤18 := getD_bound _ 4 ports54.2.2.1
  have hL : L≤1 := ports54.2.2.2.1 3
  have value54four : (rows.getD (160+54) []).getD 3 0=v.val :=
    take_value _ [5,y.val,z.val,v.val] 4 3 (by decide) q54
  have value54six : (rows.getD (160+54) []).getD 5 0=2 :=
    physical_value width rows hc hw (160+54) (by decide)
  have value55six : (rows.getD (160+55) []).getD 5 0=4 :=
    physical_value width rows hc hw (160+55) (by decide)
  have high54six : highCarryAt (rows.getD (160+54) []) (scalarCarry (160+54)) 6=0 :=
    physical_inlet width rows hc hw (160+54) (by decide)
  have high54five : highCarryAt (rows.getD (160+54) []) (scalarCarry (160+54)) 5=0 := by
    have eq := highCarryAt_eq (rows.getD (160+54) []) (scalarCarry (160+54)) 5 idx5
    simpa only [value54six,high54six] using eq
  have low4 : lowCarryAt (rows.getD (160+54) [])
      (leftLow (160+54) (cut (160+54))) 4=(v.val+L)/10 := by
    simpa only [value54four] using
      (lowCarryAt_succ (rows.getD (160+54) []) (leftLow (160+54) (cut (160+54))) 3 idx3)
  have low5 : lowCarryAt (rows.getD (160+54) [])
      (leftLow (160+54) (cut (160+54))) 5=(u+(v.val+L)/10)/10 := by
    simpa only [low4] using
      (lowCarryAt_succ (rows.getD (160+54) []) (leftLow (160+54) (cut (160+54))) 4 idx4)
  have high4 : highCarryAt (rows.getD (160+54) []) (scalarCarry (160+54)) 4=u/10 := by
    simpa only [high54five,Nat.add_zero] using
      (highCarryAt_eq (rows.getD (160+54) []) (scalarCarry (160+54)) 4 idx4)
  have cell5 := shifted_cell width (160+54) _ _ edge54 (by decide) (by decide)
    4 (by decide) (by simpa only [hw] using (by decide : 4<6))
  have cell6 := shifted_cell width (160+54) _ _ edge54 (by decide) (by decide)
    5 (by decide) (by simpa only [hw] using (by decide : 5<6))
  change (rows.getD (160+55) []).getD 4 0=
    lowDigitAt (rows.getD (160+54) []) (leftLow (160+54) (cut (160+54))) 4+
    highDigitAt (rows.getD (160+54) []) (scalarCarry (160+54)) 3 at cell5
  change (rows.getD (160+55) []).getD 5 0=
    lowDigitAt (rows.getD (160+54) []) (leftLow (160+54) (cut (160+54))) 5+
    highDigitAt (rows.getD (160+54) []) (scalarCarry (160+54)) 4 at cell6
  rw [lowDigitAt_eq _ _ 4 idx4,highDigitAt_eq _ _ 3 idx3,
    low4,high4,value54four] at cell5
  rw [lowDigitAt_eq _ _ 5 idx5,highDigitAt_eq _ _ 4 idx4,
    low5,high54five,value54six,value55six] at cell6
  have fifthImage : (rows.getD (160+55) []).getD 4 0=
      (u+(v.val+L)/10)%10+(v.val+u/10)%10 := cell5
  have lastImage : (2+(u+(v.val+L)/10)/10)%10+u%10=4 := by
    simpa only [Nat.add_zero] using cell6.symm
  have fifth55 : (rows.getD (160+55) []).getD 4 0=5 :=
    fifthImage.trans (physical160_fifth v.val u L selected hu hL lastImage)
  have ports55 := edge_ports width (160+55) _ _
    (actual_edge width rows hc (160+55) (by decide))
  have idx55four : 4<(rows.getD (160+55) []).length := by
    rw [ports55.1,hw]
    decide
  have idx55five : 5<(rows.getD (160+55) []).length := by
    rw [ports55.1,hw]
    decide
  have high55six : highCarryAt (rows.getD (160+55) []) (scalarCarry (160+55)) 6=0 :=
    physical_inlet width rows hc hw (160+55) (by decide)
  have high55five : highCarryAt (rows.getD (160+55) []) (scalarCarry (160+55)) 5=0 := by
    have eq := highCarryAt_eq (rows.getD (160+55) []) (scalarCarry (160+55)) 5 idx55five
    simpa only [value55six,high55six] using eq
  have q55five : (rows.getD (160+55) []).take 5=[7,6,3,5,5] := by
    calc
      _ = (rows.getD (160+55) []).take 4 ++ [(rows.getD (160+55) []).getD 4 0] :=
        take_succ_getD _ 4 idx55four
      _ = (rows.getD (160+55) []).take 4 ++ [5] :=
        congrArg (fun n : Nat => (rows.getD (160+55) []).take 4 ++ [n]) fifth55
      _ = [7,6,3,5,5] := congrArg (fun q : List Nat => q ++ [5]) h55
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc 160 hb
    55 (by decide) 5 (by decide) hw5 5 (by decide)
  have c0 : c.val=0 := ccut.trans high55five
  have q56five : (rows.getD (160+56) []).take 5=
      (step 55 [7,6,3,5,5] 0).take 5 := by
    change (rows.getD (160+56) []).take 5=
      (step 55 ((rows.getD (160+55) []).take 5) c.val).take 5 at out55
    rw [q55five,c0] at out55
    exact out55
  exact take_value _ _ 5 4 (by decide) q56five


private theorem width_six_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (hw : width=6) : False := by
  obtain ⟨w,x,d,e,a,b,prior⟩ :=
    Terminal56SixIncoming.caps_phase56_six_incoming_profile width rows hc base hb h56
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc (base+55) (phase_lt base 55 hb (by decide)))
  have idx4 : 4<(rows.getD (base+55) []).length := by
    rw [ports55.1,hw]
    decide
  have idx5 : 5<(rows.getD (base+55) []).length := by
    rw [ports55.1,hw]
    decide
  let u := (rows.getD (base+55) []).getD 4 0
  have cutFour : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 :=
    prior.bcut.symm.trans prior.bzero
  have rec := highCarryAt_eq (rows.getD (base+55) []) (scalarCarry (base+55)) 4 idx4
  have gate : (u+highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5)/10=0 := by
    simpa only [cutFour] using rec.symm
  have hu : u≤9 := small_source u _ gate
  have value55 := physical_value width rows hc hw (base+55)
    (phase_lt base 55 hb (by decide))
  have value56 := physical_value width rows hc hw (base+56)
    (phase_lt base 56 hb (by decide))
  have inlet55 := physical_inlet width rows hc hw (base+55)
    (phase_lt base 55 hb (by decide))
  have q55five : (rows.getD (base+55) []).take 5=[7,6,3,5,u] := by
    calc
      _ = (rows.getD (base+55) []).take 4 ++ [u] := take_succ_getD _ 4 idx4
      _ = [7,6,3,5,u] := congrArg (fun q : List Nat => q ++ [u]) prior.q55
  have q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,u,scalar (base+55)] := by
    calc
      _ = (rows.getD (base+55) []).take 5 ++ [(rows.getD (base+55) []).getD 5 0] :=
        take_succ_getD _ 5 idx5
      _ = (rows.getD (base+55) []).take 5 ++ [scalar (base+55)] :=
        congrArg (fun n : Nat => (rows.getD (base+55) []).take 5 ++ [n]) value55
      _ = [7,6,3,5,u,scalar (base+55)] :=
        congrArg (fun q : List Nat => q ++ [scalar (base+55)]) q55five
  have hw6 : 6≤width := by simpa only [hw] using (Nat.le_refl 6)
  obtain ⟨c,ccut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have cval : c.val=scalarCarry (base+55) := ccut.trans inlet55
  have q56six : (rows.getD (base+56) []).take 6=
      (step 55 [7,6,3,5,u,scalar (base+55)] (scalarCarry (base+55))).take 6 := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) c.val).take 6 at out55
    rw [q55six,cval] at out55
    exact out55
  have cell := take_value (rows.getD (base+56) [])
    ((step 55 [7,6,3,5,u,scalar (base+55)] (scalarCarry (base+55))).take 6)
    6 5 (by decide) q56six
  rw [last55_image u _ _ hu] at cell
  have selectedBase := physical_base base hb (cell.symm.trans value56)
  have h55at160 : (rows.getD (160+55) []).take 4=[7,6,3,5] := by
    simpa only [selectedBase] using prior.q55
  have h56at160 : (rows.getD (160+56) []).take 3=[14,12,6] := by
    simpa only [selectedBase] using h56
  have fifthTen := base160_fifth_ten width rows hc hw h55at160
  have values := Terminal56SixFifthThree.caps_phase56_six_fifth_selected
    width rows hc 160 (Or.inr (Or.inr rfl)) h56at160
  exact ten_not_selected (by simpa only [fifthTen] using values)

/-- The original56-six caller supplies every physical boundary hypothesis. -/
theorem caps_phase56_six_width_seven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6]) : 7≤width := by
  have hw6 := Terminal56SixFifthThree.caps_phase56_six_width_six width rows hc base hb h56
  by_cases h : 7≤width
  · exact h
  · exact False.elim (width_six_excluded width rows hc base hb h56 (width_six width hw6 h))

#print axioms physical_base
#print axioms physical160_fifth
#print axioms base160_fifth_ten
#print axioms width_six_excluded
#print axioms caps_phase56_six_width_seven
end W20ScalarT240.Terminal56SixWidthSeven
