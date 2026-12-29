import P196.W20ScalarT240.Terminal55ThreeFiveSevenAlgebra
import P196.W20ScalarT240.Terminal56SixFifthThreeActual
import P196.W20ScalarT240.Terminal56SixSixthActual

namespace W20ScalarT240.Terminal55ThreeFiveSeven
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


private theorem sum_upper (lo hi : Nat) (hl : lo<10) (hh : hi≤5) :
    lo+hi≤14 := by omega

/-- The same shifted54 edge binds its fourth/fifth high carries to the
fifth55 coefficient; its sixth low digit is then bounded independently. -/
theorem caps_phase55_three_five_seven_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (h55 : (rows.getD (base+55) []).take 5=[7,6,3,5,7]) :
    ((rows.getD (base+54) []).getD 4 0=4 ∨
      (rows.getD (base+54) []).getD 4 0=13) ∧
    highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4≤5 ∧
    (rows.getD (base+55) []).getD 5 0≤14 := by
  have four55 : (rows.getD (base+55) []).take 4=[7,6,3,5] := by
    have cropped := congrArg (List.take 4) h55
    simpa only [List.take_take] using cropped
  obtain ⟨Y,Z,V,T,B,tcut,bcut,q54,hy,image54⟩ :=
    source54_profile width rows hc base hb four55
  have chosen := Terminal56SixFifthThree.source_fourth Y.val Z V B hy image54
  have edge54raw := actual_edge width rows hc (base+54) (phase_lt base 54 hb (by decide))
  have next54 := (phase_facts base 54 hb (by decide)).2.1
  have edge54 : edgeB width (base+54) (rows.getD (base+54) [])
      (rows.getD (base+55) [])=true := by
    simpa only [next54] using edge54raw
  have ports54 := edge_ports width (base+54) _ _ edge54
  have hi3 : 3<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 3<6) hw6
  have hi4 : 4<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<6) hw6
  have hi5 : 5<(rows.getD (base+54) []).length := by
    rw [ports54.1]
    exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6
  have valueV : (rows.getD (base+54) []).getD 3 0=V.val :=
    take_value _ [5,Y.val,Z.val,V.val] 4 3 (by decide) q54
  let u := (rows.getD (base+54) []).getD 4 0
  have five54 : (rows.getD (base+54) []).take 5=[5,Y.val,Z.val,V.val,u] := by
    calc
      _ = (rows.getD (base+54) []).take 4 ++ [u] := take_succ_getD _ 4 hi4
      _ = [5,Y.val,Z.val,V.val,u] := congrArg (fun q : List Nat => q ++ [u]) q54
  have uBound : u≤18 := ports54.2.2.1 u
    (List.mem_of_mem_take (by rw [five54]; simp))
  have low4 : lowCarryAt (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) 4=
      (V.val+lowCarryAt (rows.getD (base+54) [])
        (leftLow (base+54) (cut (base+54))) 3)/10 := by
    have col := column_equations (rows.getD (base+54) [])
      (leftLow (base+54) (cut (base+54))) (scalarCarry (base+54)) 3 hi3
    simpa only [valueV] using col.1
  have high4 : highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=
      (u+highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5)/10 :=
    highCarryAt_eq _ _ 4 hi4
  have value55 : (rows.getD (base+55) []).getD 4 0=7 :=
    take_value _ [7,6,3,5,7] 5 4 (by decide) h55
  have clock54 : clock (base+54)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advance54 : advance (base+54)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have linked4 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    4 (by decide) (Nat.lt_of_lt_of_le (by decide : 4<6) hw6)
  rw [value55,lowDigitAt_eq _ _ 4 hi4,highDigitAt_eq _ _ 3 hi3,
    valueV,low4,high4] at linked4
  have limited := seven_reflection V.val u
    (lowCarryAt (rows.getD (base+54) []) (leftLow (base+54) (cut (base+54))) 3)
    (highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 5)
    chosen uBound (ports54.2.2.2.1 3) (ports54.2.2.2.2.1 5) linked4.symm
  have reflected : highDigitAt (rows.getD (base+54) [])
      (scalarCarry (base+54)) 4≤5 := by
    rw [highDigitAt_eq _ _ 4 hi4]
    exact limited.2
  have linked5 := shifted_cell width (base+54) _ _ edge54 clock54 advance54
    5 (by decide) (Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
  have upper : (rows.getD (base+55) []).getD 5 0≤14 := by
    rw [linked5]
    exact sum_upper _ _ (lowDigitAt_lt_ten _ _ 5 hi5) reflected
  exact ⟨limited.1,reflected,upper⟩

structure FifteenProfile (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2) : Prop where
  prior : Terminal56SixSixth.ActualProfile rows base i y z g A B C D
  x15 : (rows.getD (base+56) []).getD 4 0=15
  vval : v.val=(rows.getD (base+55) []).getD 5 0
  fcut : f.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6
  q55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,v.val]
  q56 : (rows.getD (base+56) []).take 6=
    (step 55 [7,6,3,5,7,v.val] f.val).take 6
  cut55five : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1
  link55 : (v.val+f.val)/10=1
  vbound : v.val≤14
  fifth54 : (rows.getD (base+54) []).getD 4 0=4 ∨
    (rows.getD (base+54) []).getD 4 0=13
  reflected54 : highDigitAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4≤5
  selected : (y.val,
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5,A.val)∈
      [(3,0,1),(4,0,0),(8,0,1)]

theorem caps_phase56_six_fifteen_refined_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
      FifteenProfile rows base i y z g A B C D v f := by
  have hw6 := Terminal56SixFifthThree.caps_phase56_six_width_six width rows hc base hb h56
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤6) hw6
  obtain ⟨i,y,z,g,A,B,C,D,prior⟩ :=
    Terminal56SixSixth.caps_phase56_six_sixth_profile width rows hc base hb h56 (Or.inr h15)
  obtain ⟨w,x,d,e,a,b,old,_xi⟩ := prior.incoming
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let uv := (rows.getD (base+55) []).getD 4 0
  have fiveRaw : (rows.getD (base+55) []).take 5=[7,6,3,5,uv] := by
    calc
      _ = (rows.getD (base+55) []).take 4 ++ [uv] :=
        take_succ_getD _ 4 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 4<5) hw5)
      _ = [7,6,3,5,uv] := congrArg (fun q : List Nat => q ++ [uv]) old.q55
  have uBound : uv≤18 := ports55.2.2.1 uv
    (List.mem_of_mem_take (by rw [fiveRaw]; simp))
  let u : Fin 19 := ⟨uv,Nat.lt_succ_of_le uBound⟩
  have fiveU : (rows.getD (base+55) []).take 5=[7,6,3,5,u.val] := fiveRaw
  obtain ⟨c55,cutC,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 5 (by decide) hw5 5 (by decide)
  have gate55 : (u.val+c55.val)/10=0 := by
    have rec := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      4 hw5 _ fiveU c55 cutC
    exact rec.symm.trans (old.bcut.symm.trans old.bzero)
  have image55 : (rows.getD (base+56) []).take 5=
      (step 55 [7,6,3,5,u.val] c55.val).take 5 := by
    change (rows.getD (base+56) []).take 5=
      (step 55 ((rows.getD (base+55) []).take 5) c55.val).take 5 at out55
    rw [fiveU] at out55
    exact out55
  have target15 : ((step 55 [7,6,3,5,u.val] c55.val).take 5).getD 4 0=15 :=
    (take_value _ _ 5 4 (by decide) image55).symm.trans h15
  obtain ⟨u7,cOne⟩ := fifth_fifteen u c55 gate55 target15
  have five55 : (rows.getD (base+55) []).take 5=[7,6,3,5,7] := by
    simpa only [u7] using fiveU
  have cut55five : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 5=1 :=
    cutC.symm.trans cOne
  have incoming54 := caps_phase55_three_five_seven_incoming width rows hc base hb hw6 five55
  let vv := (rows.getD (base+55) []).getD 5 0
  have sixRaw : (rows.getD (base+55) []).take 6=[7,6,3,5,7,vv] := by
    calc
      _ = (rows.getD (base+55) []).take 5 ++ [vv] :=
        take_succ_getD _ 5 (by
          rw [ports55.1]
          exact Nat.lt_of_lt_of_le (by decide : 5<6) hw6)
      _ = [7,6,3,5,7,vv] := congrArg (fun q : List Nat => q ++ [vv]) five55
  have vBound : vv≤18 := ports55.2.2.1 vv
    (List.mem_of_mem_take (by rw [sixRaw]; simp))
  let v : Fin 19 := ⟨vv,Nat.lt_succ_of_le vBound⟩
  have six55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,v.val] := sixRaw
  obtain ⟨f,fcut,out55six⟩ := actual_forward width rows hc base hb
    55 (by decide) 6 (by decide) hw6 6 (by decide)
  have link55 : (v.val+f.val)/10=1 := by
    have rec := actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      5 hw6 _ six55 f fcut
    exact rec.symm.trans cut55five
  have six56 : (rows.getD (base+56) []).take 6=
      (step 55 [7,6,3,5,7,v.val] f.val).take 6 := by
    change (rows.getD (base+56) []).take 6=
      (step 55 ((rows.getD (base+55) []).take 6) f.val).take 6 at out55six
    rw [six55] at out55six
    exact out55six
  have vsmall : v.val≤14 := incoming54.2.2
  have value56 := take_value _ _ 6 5 (by decide) six56
  have ysmall : y.val≤9 := by
    rw [prior.yval,value56]
    exact next_bound v f link55 vsmall
  have selected := restricted_triples _ _ _ _ prior.scalar ysmall
  exact ⟨i,y,z,g,A,B,C,D,v,f,{
    prior := prior
    x15 := h15
    vval := rfl
    fcut := fcut
    q55 := six55
    q56 := six56
    cut55five := cut55five
    link55 := link55
    vbound := vsmall
    fifth54 := incoming54.1
    reflected54 := incoming54.2.1
    selected := selected }⟩

theorem caps_phase56_six_fifteen_sixth_selected
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15) :
    (rows.getD (base+56) []).getD 5 0∈[3,4,8] ∧
    highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 5=0 := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,p⟩ :=
    caps_phase56_six_fifteen_refined_profile width rows hc base hb h56 h15
  simpa only [p.prior.yval] using restricted_values _ _ _ p.selected

#print axioms caps_phase55_three_five_seven_incoming
#print axioms caps_phase56_six_fifteen_refined_profile
#print axioms caps_phase56_six_fifteen_sixth_selected
end W20ScalarT240.Terminal55ThreeFiveSeven
