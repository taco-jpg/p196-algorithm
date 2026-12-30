import P196.W20ScalarT240.Terminal49HighTenElevenAlgebra
import P196.W20ScalarT240.Terminal49ThreeNineActual
import P196.W20ScalarT240.ActualPrefixForward
import P196.W20ScalarT240.WidthFive

namespace W20ScalarT240.Terminal49HighTenEleven
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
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
    (y z : Fin 19) (a b c d : Fin 2) : Prop where
  prior : ∃ olda oldb oldc oldd : Fin 2,
    Terminal49ThreeNine.ActualProfile rows base y olda oldb oldc oldd
  zval : z.val=(rows.getD (base+49) []).getD 4 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 5
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5
  dcut : d.val=highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 5
  q49 : (rows.getD (base+49) []).take 5=[10,3,9,y.val,z.val]
  q50 : (rows.getD (base+50) []).take 5=row50 y z a
  q51 : (rows.getD (base+51) []).take 5=row51 y z a b
  q52 : (rows.getD (base+52) []).take 5=row52 y z a b c
  q53 : (rows.getD (base+53) []).take 4=row53 y z a b c d
  selected : Profile y z a b c d

/-- Both hypotheses refer to the same actual rows and base. Width five follows
from the accepted global width theorem; no new width premise is added. -/
theorem caps_phase49_ten_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    ∃ y z : Fin 19, ∃ a b c d : Fin 2, ActualProfile rows base y z a b c d := by
  obtain ⟨y,olda,oldb,oldc,oldd,prior⟩ :=
    Terminal49ThreeNine.caps_phase49_three_nine_profile width rows hc base hb entry49
  have val53 : (rows.getD (base+53) []).getD 2 0=10 :=
    take_value _ _ 4 2 (by decide) entry53
  have sel := prior.selected
  rw [val53] at sel
  have small := source_ten y.val olda.val oldb.val oldc.val _
    (by have h:=oldc.isLt; omega) sel
  have hw5 : 5≤width := caps_width_five width rows hc
  have ports49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (by omega))
  let z := (rows.getD (base+49) []).getD 4 0
  have q49raw : (rows.getD (base+49) []).take 5=[10,3,9,y.val,z] := by
    rw [take_succ_getD _ 4 (by rw [ports49.1]; omega),prior.prior.prior.q49]
    rfl
  have zb : z≤18 := ports49.2.2.1 z
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let Z : Fin 19 := ⟨z,by omega⟩
  have q49 : (rows.getD (base+49) []).take 5=[10,3,9,y.val,Z.val] := q49raw
  obtain ⟨a,acut,out49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 5 (by decide) hw5 5 (by decide)
  have q50 : (rows.getD (base+50) []).take 5=row50 y Z a := by
    change (rows.getD (base+50) []).take 5=
      (step 49 ((rows.getD (base+49) []).take 5) a.val).take 5 at out49
    simpa only [q49,row50] using out49
  obtain ⟨b,bcut,out50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 5 (by decide) hw5 5 (by decide)
  have q51 : (rows.getD (base+51) []).take 5=row51 y Z a b := by
    change (rows.getD (base+51) []).take 5=
      (step 50 ((rows.getD (base+50) []).take 5) b.val).take 5 at out50
    simpa only [q50,row51] using out50
  obtain ⟨c,ccut,out51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 5 (by decide) hw5 5 (by decide)
  have q52 : (rows.getD (base+52) []).take 5=row52 y Z a b c := by
    change (rows.getD (base+52) []).take 5=
      (step 51 ((rows.getD (base+51) []).take 5) c.val).take 5 at out51
    simpa only [q51,row52] using out51
  obtain ⟨d,dcut,out52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 5 (by decide) hw5 4 (by decide)
  have q53 : (rows.getD (base+53) []).take 4=row53 y Z a b c d := by
    change (rows.getD (base+53) []).take 4=
      (step 52 ((rows.getD (base+52) []).take 5) d.val).take 4 at out52
    simpa only [q52,row53] using out52
  have rec49 := actual_cut width rows hc (base+49) (by omega) 4 hw5 _ q49 a acut
  have g49 : (Z.val+a.val)/10=olda.val := rec49.symm.trans prior.prior.prior.acut.symm
  have rec51 := actual_cut width rows hc (base+51) (by omega) 4 hw5 _ q51 c ccut
  have g51 : ((row51 y Z a b).getD 4 0+c.val)/10=oldc.val :=
    rec51.symm.trans prior.prior.prior.ccut.symm
  have gates : (y.val=11 ∧ (Z.val+a.val)/10=0 ∧
      ((row51 y Z a b).getD 4 0+c.val)/10=1) ∨
    (y.val=13 ∧ (Z.val+a.val)/10=1 ∧
      ((row51 y Z a b).getD 4 0+c.val)/10=0) := by
    rw [g49,g51]
    exact small
  have h50 : (row50 y Z a).take 3=[0,8,9] := by
    rw [←q50,List.take_take]
    exact prior.prefix50
  have h51 : (row51 y Z a b).take 3=[6,8,17] := by
    rw [←q51,List.take_take]
    exact prior.prefix51
  have h52 : (row52 y Z a b c).take 3=[13,17,15] := by
    rw [←q52,List.take_take]
    exact prior.prefix52
  have h53 : row53 y Z a b c d=[12,14,10,11] := q53.symm.trans entry53
  exact ⟨y,Z,a,b,c,d,{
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
    selected := certificate y Z a b c d gates h50 h51 h52 h53
  }⟩

theorem caps_phase49_ten_eleven_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11]) :
    (rows.getD (base+49) []).take 5=[10,3,9,13,9] ∧
    (rows.getD (base+50) []).take 5=[0,8,9,7,0] ∧
    (rows.getD (base+51) []).take 5=[6,8,17,16,7] ∧
    (rows.getD (base+52) []).take 5=[13,17,15,13,16] ∧
    highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 5=1 ∧
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 5=1 := by
  obtain ⟨y,z,a,b,c,d,p⟩ := caps_phase49_ten_eleven_profile width rows hc base hb entry49 entry53
  rcases p.selected with ⟨hy,hz,ha,hc',h50,h51,h52,_⟩
  exact ⟨by simpa only [hy,hz] using p.q49,
    p.q50.trans h50,p.q51.trans h51,p.q52.trans h52,p.acut.symm.trans ha,p.ccut.symm.trans hc'⟩

#print axioms caps_phase49_ten_eleven_profile
#print axioms caps_phase49_ten_eleven_rows
end W20ScalarT240.Terminal49HighTenEleven
