import P196.W20ScalarT240.Terminal49LowTenElevenAlgebra
import P196.W20ScalarT240.Terminal49LowSixClosed
import P196.W20ScalarT240.Terminal49AfterFive
import P196.W20ScalarT240.Terminal49HighTenElevenActual
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal49LowTenEleven
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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


structure ActualProfile (rows : List (List Nat)) (base : Nat)
    (x y z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ olda oldb oldc oldd : Fin 2,
    Terminal49HistoryJoin.JoinedProfile rows base 0 1 x y olda oldb oldc oldd
  zval : z.val=(rows.getD (base+49) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5
  q49 : (rows.getD (base+49) []).take 5=[10,8,x.val,y.val,z.val]
  q50 : (rows.getD (base+50) []).take 5=row50 x y z a
  q51 : (rows.getD (base+51) []).take 5=row51 x y z a b
  q52 : (rows.getD (base+52) []).take 5=row52 x y z a b c
  q53 : (rows.getD (base+53) []).take 4=row53 x y z a b c d
  selected : Profile x y z a b c d

/-- The new fifth column is attached to the SAME accepted low49 history. -/
theorem caps_phase49_low_ten_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 2=[10,8])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    ∃ x y z : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base x y z a b c d := by
  obtain ⟨u,x,y,olda,oldb,oldc,oldd,prior⟩ :=
    Terminal49LowSixClosed.caps_phase49_high51_profile width rows hc base hb
  have second : 6+2*(1 : Fin 2).val-5*u.val=8 :=
    (take_value _ _ 4 1 (by decide) prior.prior.q49).symm.trans
      (take_value _ _ 2 1 (by decide) entry49)
  have ub := u.isLt
  have hu : u.val=0 := by change 8-5*u.val=8 at second; omega
  have eu : u=(0 : Fin 2) := Fin.ext hu
  subst u
  have hx : x.val∈[6,7,8,9] := by
    rw [prior.prior.xval]
    exact Terminal49AfterFive.caps_phase49_third_refined width rows hc base hb
  have val53 : (rows.getD (base+53) []).getD 2 0=10 :=
    take_value _ _ 4 2 (by decide) entry53
  have sel := prior.prior.selected
  rw [val53] at sel
  have small := source_ten x.val y.val olda.val hx sel
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (by omega))
  have ports51 := edge_ports width (base+51) _ _
    (actual_edge width rows hc _ (by omega))
  let z := (rows.getD (base+49) []).getD 4 0
  have q49raw : (rows.getD (base+49) []).take 5=[10,8,x.val,y.val,z] := by
    rw [take_succ_getD _ 4 (by rw [ports49.1]; omega),prior.prior.q49]
    rfl
  have zb : z≤18 := ports49.2.2.1 z
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let Z : Fin 19 := ⟨z,by omega⟩
  have q49 : (rows.getD (base+49) []).take 5=[10,8,x.val,y.val,Z.val] := q49raw
  obtain ⟨a,acut,out49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 5 (by decide) hw5 5 (by decide)
  have q50 : (rows.getD (base+50) []).take 5=row50 x y Z a := by
    change (rows.getD (base+50) []).take 5=
      (step 49 ((rows.getD (base+49) []).take 5) a.val).take 5 at out49
    simpa only [q49,row50] using out49
  obtain ⟨b,bcut,out50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 5 (by decide) hw5 5 (by decide)
  have q51 : (rows.getD (base+51) []).take 5=row51 x y Z a b := by
    change (rows.getD (base+51) []).take 5=
      (step 50 ((rows.getD (base+50) []).take 5) b.val).take 5 at out50
    simpa only [q50,row51] using out50
  obtain ⟨c,ccut,out51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 5 (by decide) hw5 5 (by decide)
  have q52 : (rows.getD (base+52) []).take 5=row52 x y Z a b c := by
    change (rows.getD (base+52) []).take 5=
      (step 51 ((rows.getD (base+51) []).take 5) c.val).take 5 at out51
    simpa only [q51,row52] using out51
  obtain ⟨d,dcut,out52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 5 (by decide) hw5 4 (by decide)
  have q53 : (rows.getD (base+53) []).take 4=row53 x y Z a b c d := by
    change (rows.getD (base+53) []).take 4=
      (step 52 ((rows.getD (base+52) []).take 5) d.val).take 4 at out52
    simpa only [q52,row53] using out52
  have rec49 := actual_cut width rows hc (base+49) (by omega) 4 hw5 _ q49 a acut
  have g49 : (Z.val+a.val)/10=olda.val := rec49.symm.trans prior.prior.acut.symm
  have hs : Allowed x.val y.val ((Z.val+a.val)/10) := by
    rw [g49]
    exact small
  have r4 := actual_cut width rows hc (base+51) (by omega) 4 hw5 _ q51 c ccut
  have r3 := highCarryAt_eq (rows.getD (base+51) []) (scalarCarry (base+51)) 3
    (by rw [ports51.1]; omega)
  rw [r4,take_value _ _ 5 3 (by decide) q51] at r3
  have r2 := highCarryAt_eq (rows.getD (base+51) []) (scalarCarry (base+51)) 2
    (by rw [ports51.1]; omega)
  rw [r3,take_value _ _ 5 2 (by decide) q51] at r2
  have h51carry : (norm ((row51 x y Z a b).drop 2).reverse c.val).2=1 := by
    change ((row51 x y Z a b).getD 2 0+
      ((row51 x y Z a b).getD 3 0+
        ((row51 x y Z a b).getD 4 0+c.val)/10)/10)/10=1
    exact r2.symm.trans prior.prior.vcut.symm
  have h50 : (row50 x y Z a).take 2=[0,17] := by
    rw [←q50,List.take_take]
    exact prior.prior.pair50
  have h51 : (row51 x y Z a b).take 2=[6,8] := by
    rw [←q51,List.take_take]
    exact prior.prior.pair51
  have h52 : (row52 x y Z a b c).take 2=[13,17] := by
    rw [←q52,List.take_take]
    exact prior.prior.pair52
  have h53 : row53 x y Z a b c d=[12,14,10,11] := q53.symm.trans entry53
  exact ⟨x,y,Z,a,b,c,d,{
    prior := ⟨olda,oldb,oldc,oldd,prior⟩
    zval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q49 := q49
    q50 := q50
    q51 := q51
    q52 := q52
    q53 := q53
    selected := certificate x y Z a b c d hs h51carry h50 h51 h52 h53
  }⟩

/-- This consequence uses the exhaustive accepted low/high49 disjunction.
No high49 premise is required from the caller. -/
theorem caps_phase53_ten_eleven_rows52
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    (rows.getD (base+52) []).take 5∈
      [[13,17,6,13,7],[13,17,6,13,16],[13,17,15,13,16]] := by
  rcases Terminal49LowSixClosed.caps_phase49_remaining_pairs
    width rows hc base hb with hlow | hhigh
  · obtain ⟨x,y,z,a,b,c,d,p⟩ :=
      caps_phase49_low_ten_eleven_profile width rows hc base hb hlow.1 entry53
    rw [p.q52]
    exact p.selected.2.2.1
  · have h52 := (Terminal49HighTenEleven.caps_phase49_ten_eleven_rows
      width rows hc base hb hhigh.1 entry53).2.2.2.1
    rw [h52]
    simp

theorem caps_phase53_ten_eleven_fourth52
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    (rows.getD (base+52) []).getD 3 0=13 := by
  have h := caps_phase53_ten_eleven_rows52 width rows hc base hb entry53
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h | h | h
  all_goals exact take_value _ _ 5 3 (by decide) h

#print axioms caps_phase49_low_ten_eleven_profile
#print axioms caps_phase53_ten_eleven_rows52
#print axioms caps_phase53_ten_eleven_fourth52
end W20ScalarT240.Terminal49LowTenEleven
