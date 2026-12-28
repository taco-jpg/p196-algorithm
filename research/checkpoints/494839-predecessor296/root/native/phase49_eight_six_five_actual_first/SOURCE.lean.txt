import P196.W20ScalarT240.Terminal49EightSixFiveAlgebra
import P196.W20ScalarT240.Terminal49AfterFive
import P196.W20ScalarT240.OuterThird53Ports
import P196.W20ScalarT240.Terminal57SevenThirdActual
import P196.W20ScalarT240.Terminal57NineThirdActual
import P196.W20ScalarT240.Terminal57TwoNineRangeActual

namespace W20ScalarT240.Terminal49EightSixFive
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤57) : base+s<240 := by omega

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value := congrArg (fun s : List Nat => s.getD i 0) hp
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

private theorem actual_cut4
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 4=(p.getD 4 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : 4<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (by decide : 4<5) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) 4 =
        ((rows.getD t []).getD 4 0+
          highCarryAt (rows.getD t []) (scalarCarry t) 5)/10 :=
      highCarryAt_eq _ _ 4 hi
    _ = (p.getD 4 0+a.val)/10 := by
      rw [take_value _ _ 5 4 (by decide) hp,←ha]

private theorem actual_cut2_deep
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (hw : 5≤width)
    (p : List Nat) (hp : (rows.getD t []).take 5=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) 5) :
    highCarryAt (rows.getD t []) (scalarCarry t) 2=
      (p.getD 2 0+(p.getD 3 0+(p.getD 4 0+a.val)/10)/10)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have h2 : 2<(rows.getD t []).length := by rw [ports.1]; omega
  have h3 : 3<(rows.getD t []).length := by rw [ports.1]; omega
  have h4 : 4<(rows.getD t []).length := by rw [ports.1]; omega
  rw [highCarryAt_eq _ _ 2 h2,highCarryAt_eq _ _ 3 h3,
    highCarryAt_eq _ _ 4 h4,←ha]
  rw [take_value _ _ 5 2 (by decide) hp,take_value _ _ 5 3 (by decide) hp,
    take_value _ _ 5 4 (by decide) hp]

private theorem base_index (base : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) :
    ∃ k : Fin 3, base=80*k.val := by
  rcases hb with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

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

/-- Only the exterior checker is transported; the omitted suffix and scalar
inlet remain at the original time. Moving phase64 crops two cells to one. -/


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

/-- All eight actual suffix witnesses refer to the SAME rows and base. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (z : Fin 19) (a b c d e f g h : Fin 2) : Prop where
  prior : ∃ u v : Fin 2, ∃ x y : Fin 19, ∃ A B C D : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base u v x y A B C D
  fifth49 : z.val=(rows.getD (base+49) []).getD 4 0
  cut49 : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5
  cut50 : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5
  cut51 : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5
  cut52 : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5
  cut53 : e.val=highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4
  cut54 : f.val=highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4
  cut55 : g.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4
  cut56 : h.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 4
  q49 : (rows.getD (base+49) []).take 5=[10,8,6,5,z.val]
  q50 : (rows.getD (base+50) []).take 5=row50 z a
  q51 : (rows.getD (base+51) []).take 5=row51 z a b
  q52 : (rows.getD (base+52) []).take 5=row52 z a b c
  q53 : (rows.getD (base+53) []).take 4=row53 z a b c d
  q54 : (rows.getD (base+54) []).take 4=row54 (row53 z a b c d) e
  q55 : (rows.getD (base+55) []).take 4=row55 (row53 z a b c d) e f
  q56 : (rows.getD (base+56) []).take 4=row56 (row53 z a b c d) e f g
  q57 : (rows.getD (base+57) []).take 3=row57 (row53 z a b c d) e f g h
  incoming : row53 z a b c d∈incoming53
  middle : GoodMiddle (row53 z a b c d) e f g h
  selected : FifthSelection z.val a.val

theorem caps_phase49_eight_six_five_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,8,6,5]) :
    ∃ z : Fin 19, ∃ a b c d e f g h : Fin 2, ActualProfile rows base z a b c d e f g h := by
  have hw : 5≤width := caps_width_five width rows hc
  obtain ⟨u,v,x,y,A,B,C,D,prior⟩ :=
    Terminal49HistoryJoin.caps_phase49_joined_profile width rows hc base hb
  have second : 6+2*v.val-5*u.val=8 :=
    (take_value _ _ 4 1 (by decide) prior.prior.q49).symm.trans
      (take_value _ _ 4 1 (by decide) hentry)
  have ub := u.isLt
  have vb := v.isLt
  have u0 : u.val=0 := by omega
  have v1 : v.val=1 := by omega
  have x6 : x.val=6 := prior.prior.xval.trans
    (take_value _ _ 4 2 (by decide) hentry)
  have y5 : y.val=5 := prior.prior.yval.trans
    (take_value _ _ 4 3 (by decide) hentry)
  have choice : A.val=1 ∧ (rows.getD (base+53) []).getD 2 0∈[4,5,6,7] := by
    simpa [Terminal49FourthFuture.FourthCover,u0,v1,x6,y5] using prior.prior.selected
  have one49 : highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 4=1 :=
    prior.prior.acut.symm.trans choice.1
  have one51 : highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 2=1 :=
    prior.prior.vcut.symm.trans v1
  have pair50 : (rows.getD (base+50) []).take 2=[0,17] := by
    simpa only [u0,v1] using prior.prior.pair50
  have pair51 : (rows.getD (base+51) []).take 2=[6,8] := by
    simpa only [v1] using prior.prior.pair51
  have pair52 : (rows.getD (base+52) []).take 2=[13,17] := by
    simpa only [v1] using prior.prior.pair52
  have ports49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (phase_lt base 49 hb (by decide)))
  let z0 := (rows.getD (base+49) []).getD 4 0
  have q49raw : (rows.getD (base+49) []).take 5=[10,8,6,5,z0] := by
    rw [take_succ_getD _ 4
      (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw),hentry]
    rfl
  have zb : z0≤18 := ports49.2.2.1 z0
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q49 : (rows.getD (base+49) []).take 5=[10,8,6,5,z.val] := q49raw
  obtain ⟨a,acut,e49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 5 (by decide) hw 5 (by decide)
  have q50 : (rows.getD (base+50) []).take 5=row50 z a := by
    change (rows.getD (base+50) []).take 5=
      (step 49 ((rows.getD (base+49) []).take 5) a.val).take 5 at e49
    simpa only [q49,row50] using e49
  obtain ⟨b,bcut,e50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 5 (by decide) hw 5 (by decide)
  have q51 : (rows.getD (base+51) []).take 5=row51 z a b := by
    change (rows.getD (base+51) []).take 5=
      (step 50 ((rows.getD (base+50) []).take 5) b.val).take 5 at e50
    simpa only [q50,row51] using e50
  obtain ⟨c,ccut,e51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 5 (by decide) hw 5 (by decide)
  have q52 : (rows.getD (base+52) []).take 5=row52 z a b c := by
    change (rows.getD (base+52) []).take 5=
      (step 51 ((rows.getD (base+51) []).take 5) c.val).take 5 at e51
    simpa only [q51,row52] using e51
  obtain ⟨d,dcut,e52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 5 (by decide) hw 4 (by decide)
  have q53 : (rows.getD (base+53) []).take 4=row53 z a b c d := by
    change (rows.getD (base+53) []).take 4=
      (step 52 ((rows.getD (base+52) []).take 5) d.val).take 4 at e52
    simpa only [q52,row53] using e52
  have cut49 := actual_cut4 width rows hc _ (phase_lt base 49 hb (by decide))
    hw [10,8,6,5,z.val] q49 a acut
  have gate49 : (z.val+a.val)/10=1 := cut49.symm.trans one49
  have cut51 := actual_cut2_deep width rows hc _ (phase_lt base 51 hb (by decide))
    hw (row51 z a b) q51 c ccut
  have gate51 :
      ((row51 z a b).getD 2 0+
        ((row51 z a b).getD 3 0+((row51 z a b).getD 4 0+c.val)/10)/10)/10=1 :=
    cut51.symm.trans one51
  have p50 : (row50 z a).take 2=[0,17] := by
    have crop : (rows.getD (base+50) []).take 2=(row50 z a).take 2 := by
      simpa only [List.take_take] using congrArg (List.take 2) q50
    exact crop.symm.trans pair50
  have p51 : (row51 z a b).take 2=[6,8] := by
    have crop : (rows.getD (base+51) []).take 2=(row51 z a b).take 2 := by
      simpa only [List.take_take] using congrArg (List.take 2) q51
    exact crop.symm.trans pair51
  have p52 : (row52 z a b c).take 2=[13,17] := by
    have crop : (rows.getD (base+52) []).take 2=(row52 z a b c).take 2 := by
      simpa only [List.take_take] using congrArg (List.take 2) q52
    exact crop.symm.trans pair52
  have joint : OuterJoint53To61.JointPair
      ((row53 z a b c d).getD 1 0) ((row53 z a b c d).getD 2 0) := by
    have h := prior.prior.joint53
    rw [take_value _ _ 4 1 (by decide) q53,take_value _ _ 4 2 (by decide) q53] at h
    exact h
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 : 53+80*lap.val=base+53 := by omega
  have time55 : 55+80*lap.val=base+55 := by omega
  have time56 : 56+80*lap.val=base+56 := by omega
  have obstruction := OuterThird53Ports.caps_fourth_obstructions width rows
    (Nat.le_trans (by decide : 4≤5) hw) hc lap
  dsimp only at obstruction
  rw [time53] at obstruction
  have lower53 : (row53 z a b c d).getD 2 0=4 →
      9≤(row53 z a b c d).getD 3 0 := by
    intro ht
    have actualThird : (rows.getD (base+53) []).getD 2 0=4 :=
      (take_value _ _ 4 2 (by decide) q53).trans ht
    have bound := (obstruction.1 (Or.inl (by rw [actualThird]))).1
    rw [take_value _ _ 4 3 (by decide) q53] at bound
    exact bound
  have incoming := incoming_certificate z a b c d gate49 gate51 p50 p51 p52 joint lower53
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  obtain ⟨e,ecut,out53⟩ := actual_forward width rows hc base hb
    53 (by decide) 4 (by decide) hw4 4 (by decide)
  have q54 : (rows.getD (base+54) []).take 4=row54 (row53 z a b c d) e := by
    change (rows.getD (base+54) []).take 4=
      (step 53 ((rows.getD (base+53) []).take 4) e.val).take 4 at out53
    simpa only [q53,row54] using out53
  obtain ⟨f,fcut,out54⟩ := actual_forward width rows hc base hb
    54 (by decide) 4 (by decide) hw4 4 (by decide)
  have q55 : (rows.getD (base+55) []).take 4=row55 (row53 z a b c d) e f := by
    change (rows.getD (base+55) []).take 4=
      (step 54 ((rows.getD (base+54) []).take 4) f.val).take 4 at out54
    simpa only [q54,row55] using out54
  obtain ⟨g,gcut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 4 (by decide) hw4 4 (by decide)
  have q56 : (rows.getD (base+56) []).take 4=row56 (row53 z a b c d) e f g := by
    change (rows.getD (base+56) []).take 4=
      (step 55 ((rows.getD (base+55) []).take 4) g.val).take 4 at out55
    simpa only [q55,row56] using out55
  obtain ⟨h,hcut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 4 (by decide) hw4 3 (by decide)
  have q57 : (rows.getD (base+57) []).take 3=row57 (row53 z a b c d) e f g h := by
    change (rows.getD (base+57) []).take 3=
      (step 56 ((rows.getD (base+56) []).take 4) h.val).take 3 at out56
    simpa only [q56,row57] using out56
  have history := OuterThird53Ports.caps_high_port_history width rows
    (Nat.le_trans (by decide : 3≤5) hw) hc lap
  rw [time53,time55,time56] at history
  change OuterThird53Ports.CarryHistory ((rows.getD (base+53) []).getD 2 0)
    (highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 3)
    (highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 3)
    (highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 3) at history
  have link53 := actual_cut3 width rows hc _ (phase_lt base 53 hb (by decide)) hw4 _ q53 e ecut
  have link55 := actual_cut3 width rows hc _ (phase_lt base 55 hb (by decide)) hw4 _ q55 g gcut
  have link56 := actual_cut3 width rows hc _ (phase_lt base 56 hb (by decide)) hw4 _ q56 h hcut
  rw [take_value _ _ 4 2 (by decide) q53,link53,link55,link56] at history
  have alternatives := middle_certificate _ incoming.1 e f g h history
  rcases alternatives with good | badNine | badSeven
  · refine ⟨z,a,b,c,d,e,f,g,h,?_⟩
    exact {
      prior := ⟨u,v,x,y,A,B,C,D,prior⟩
      fifth49 := rfl
      cut49 := acut
      cut50 := bcut
      cut51 := ccut
      cut52 := dcut
      cut53 := ecut
      cut54 := fcut
      cut55 := gcut
      cut56 := hcut
      q49 := q49
      q50 := q50
      q51 := q51
      q52 := q52
      q53 := q53
      q54 := q54
      q55 := q55
      q56 := q56
      q57 := q57
      incoming := incoming.1
      middle := good
      selected := incoming.2 good.1
    }
  · exfalso
    have cropped : (rows.getD (base+57) []).take 2=
        (row57 (row53 z a b c d) e f g h).take 2 := by
      simpa only [List.take_take] using congrArg (List.take 2) q57
    have pair := cropped.trans badNine.1
    have values : (rows.getD (base+57) []).getD 2 0∈[8,9,10,11,12,13,14,15] := by
      rw [take_value _ _ 3 2 (by decide) q57]
      exact badNine.2
    rcases bad_nine_split _ values with ⟨oldRange,neSeven⟩ | newRange
    · exact neSeven (Terminal57NineThird.caps_phase57_nine_third_seven width rows hc base hb pair oldRange)
    · exact Terminal57TwoNineRange.caps_phase57_nine_new_range_excluded width rows hc base hb pair newRange
  · exfalso
    have cropped : (rows.getD (base+57) []).take 2=
        (row57 (row53 z a b c d) e f g h).take 2 := by
      simpa only [List.take_take] using congrArg (List.take 2) q57
    have pair := cropped.trans badSeven.1
    have values := (Terminal57SevenThird.caps_phase57_seven_selected_values width rows hc base hb pair).1
    rw [take_value _ _ 3 2 (by decide) q57] at values
    exact badSeven.2 values

theorem caps_phase49_eight_six_five_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,8,6,5]) :
    (rows.getD (base+53) []).take 4=[12,10,4,9] ∧
    (rows.getD (base+57) []).take 3=[8,7,4] ∧
    highCarryAt (rows.getD (base+53) []) (scalarCarry (base+53)) 4=1 ∧
    highCarryAt (rows.getD (base+54) []) (scalarCarry (base+54)) 4=0 ∧
    highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 4=0 ∧
    FifthSelection ((rows.getD (base+49) []).getD 4 0)
      (highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5) := by
  obtain ⟨z,a,b,c,d,e,f,g,h,p⟩ := caps_phase49_eight_six_five_profile width rows hc base hb hentry
  refine ⟨p.q53.trans p.middle.1,p.q57.trans p.middle.2.2.2.2.2.2.2,
    p.cut53.symm.trans p.middle.2.1,p.cut54.symm.trans p.middle.2.2.1,
    p.cut55.symm.trans p.middle.2.2.2.1,?_⟩
  simpa only [p.fifth49,p.cut49] using p.selected

theorem caps_phase49_eight_six_five_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,8,6,5]) :
    (rows.getD (base+49) []).getD 4 0∈[10,13,15,17] := by
  have h := (caps_phase49_eight_six_five_future width rows hc base hb hentry).2.2.2.2.2
  simp only [FifthSelection,List.mem_cons,List.not_mem_nil,or_false] at h ⊢
  omega

#print axioms caps_phase49_eight_six_five_profile
#print axioms caps_phase49_eight_six_five_future
#print axioms caps_phase49_eight_six_five_fifth_values
end W20ScalarT240.Terminal49EightSixFive
