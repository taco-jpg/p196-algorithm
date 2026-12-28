import P196.W20ScalarT240.Terminal49EightSixFourAlgebra
import P196.W20ScalarT240.Terminal49AfterFive
import P196.W20ScalarT240.OuterThird53Ports

namespace W20ScalarT240.Terminal49EightSixFour
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤53) : base+s<240 := by omega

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

/-- Original actual49 entry is excluded using the accepted53 obstruction. -/
theorem caps_phase49_eight_six_four_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hentry : (rows.getD (base+49) []).take 4=[10,8,6,4]) : False := by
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
  have y4 : y.val=4 := prior.prior.yval.trans
    (take_value _ _ 4 3 (by decide) hentry)
  have choice : A.val=1 ∧ (rows.getD (base+53) []).getD 2 0∈[4,5,6,7] := by
    simpa [Terminal49FourthFuture.FourthCover,u0,v1,x6,y4] using prior.prior.selected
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
  have q49raw : (rows.getD (base+49) []).take 5=[10,8,6,4,z0] := by
    rw [take_succ_getD _ 4
      (by rw [ports49.1]; exact Nat.lt_of_lt_of_le (by decide) hw),hentry]
    rfl
  have zb : z0≤18 := ports49.2.2.1 z0
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let z : Fin 19 := ⟨z0,Nat.lt_succ_of_le zb⟩
  have q49 : (rows.getD (base+49) []).take 5=[10,8,6,4,z.val] := q49raw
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
    hw [10,8,6,4,z.val] q49 a acut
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
  have fixed : (rows.getD (base+53) []).take 4=[12,10,7,14] :=
    q53.trans (certificate z a b c d gate49 gate51 p50 p51 p52 joint)
  have third : (rows.getD (base+53) []).getD 2 0=7 :=
    take_value _ _ 4 2 (by decide) fixed
  have fourth : (rows.getD (base+53) []).getD 3 0=14 :=
    take_value _ _ 4 3 (by decide) fixed
  obtain ⟨lap,hlap⟩ := base_index base hb
  have time53 : 53+80*lap.val=base+53 := by omega
  have obstruction := OuterThird53Ports.caps_fourth_obstructions width rows
    (Nat.le_trans (by decide : 4≤5) hw) hc lap
  dsimp only at obstruction
  rw [time53] at obstruction
  have lower : (rows.getD (base+53) []).getD 3 0≤9 :=
    (obstruction.2 (Or.inr (by rw [third]; decide))).1
  rw [fourth] at lower
  omega

#print axioms caps_phase49_eight_six_four_excluded
end W20ScalarT240.Terminal49EightSixFour

