import P196.W20ScalarT240.Terminal49HighTenElevenSixthAlgebra
import P196.W20ScalarT240.Terminal49HighTenElevenActual

namespace W20ScalarT240.Terminal49HighTenElevenSixth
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
    (x : Fin 19) (a b c : Fin 2) : Prop where
  prior : ∃ y z : Fin 19, ∃ A B C D : Fin 2,
    Terminal49HighTenEleven.ActualProfile rows base y z A B C D
  xval : x.val=(rows.getD (base+49) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+49) []) (scalarCarry (base+49)) 6
  bcut : b.val=highCarryAt (rows.getD (base+50) []) (scalarCarry (base+50)) 6
  ccut : c.val=highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 6
  dcut : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0
  q49 : (rows.getD (base+49) []).take 6=[10,3,9,13,9,x.val]
  q50 : (rows.getD (base+50) []).take 6=row50 x a
  q51 : (rows.getD (base+51) []).take 6=row51 x a b
  q52 : (rows.getD (base+52) []).take 6=row52 x a b c
  q53 : (rows.getD (base+53) []).take 5=row53 x a b c
  selected : Profile x a b c

/-- Additional52 premises stay explicit for the original56 attachment.
All rows, carries and the complete old high49 profile use the SAME base. -/
theorem caps_phase49_ten_eleven_sixth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11])
    (entry52 : (rows.getD (base+52) []).take 6=[13,17,15,13,16,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0) :
    ∃ x : Fin 19, ∃ a b c : Fin 2, ActualProfile rows base x a b c := by
  have prior := Terminal49HighTenEleven.caps_phase49_ten_eleven_profile
    width rows hc base hb entry49 entry53
  rcases Terminal49HighTenEleven.caps_phase49_ten_eleven_rows
    width rows hc base hb entry49 entry53 with ⟨old49,old50,old51,old52,cut49,cut51⟩
  have ports52 := edge_ports width (base+52) _ _
    (actual_edge width rows hc _ (by omega))
  have hw6 : 6≤width := by
    have hl := congrArg List.length entry52
    simp only [List.length_take,ports52.1,List.length_cons,List.length_nil] at hl
    omega
  have ports49 := edge_ports width (base+49) _ _
    (actual_edge width rows hc _ (by omega))
  let x := (rows.getD (base+49) []).getD 5 0
  have q49raw : (rows.getD (base+49) []).take 6=[10,3,9,13,9,x] := by
    rw [take_succ_getD _ 5 (by rw [ports49.1]; omega),old49]
    rfl
  have xb : x≤18 := ports49.2.2.1 x
    (List.mem_of_mem_take (by rw [q49raw]; simp))
  let X : Fin 19 := ⟨x,by omega⟩
  have q49 : (rows.getD (base+49) []).take 6=[10,3,9,13,9,X.val] := q49raw
  obtain ⟨a,acut,out49⟩ := caps_forward_prefix width rows hc base hb
    49 (by decide) 6 (by decide) hw6 6 (by decide)
  have q50 : (rows.getD (base+50) []).take 6=row50 X a := by
    change (rows.getD (base+50) []).take 6=
      (step 49 ((rows.getD (base+49) []).take 6) a.val).take 6 at out49
    simpa only [q49,row50] using out49
  obtain ⟨b,bcut,out50⟩ := caps_forward_prefix width rows hc base hb
    50 (by decide) 6 (by decide) hw6 6 (by decide)
  have q51 : (rows.getD (base+51) []).take 6=row51 X a b := by
    change (rows.getD (base+51) []).take 6=
      (step 50 ((rows.getD (base+50) []).take 6) b.val).take 6 at out50
    simpa only [q50,row51] using out50
  obtain ⟨c,ccut,out51⟩ := caps_forward_prefix width rows hc base hb
    51 (by decide) 6 (by decide) hw6 6 (by decide)
  have q52 : (rows.getD (base+52) []).take 6=row52 X a b c := by
    change (rows.getD (base+52) []).take 6=
      (step 51 ((rows.getD (base+51) []).take 6) c.val).take 6 at out51
    simpa only [q51,row52] using out51
  obtain ⟨d,dcut,out52⟩ := caps_forward_prefix width rows hc base hb
    52 (by decide) 6 (by decide) hw6 5 (by decide)
  have dz : d=(0 : Fin 2) := Fin.ext (dcut.trans cut52)
  subst d
  have q53 : (rows.getD (base+53) []).take 5=row53 X a b c := by
    change (rows.getD (base+53) []).take 5=
      (step 52 ((rows.getD (base+52) []).take 6) 0).take 5 at out52
    simpa only [q52,row53] using out52
  have r49 := actual_cut width rows hc (base+49) (by omega) 5 hw6 _ q49 a acut
  have g49 : (X.val+a.val)/10=1 := r49.symm.trans cut49
  have r51 := actual_cut width rows hc (base+51) (by omega) 5 hw6 _ q51 c ccut
  have g51 : ((row51 X a b).getD 5 0+c.val)/10=1 := r51.symm.trans cut51
  have h50 : (row50 X a).take 5=[0,8,9,7,0] := by
    rw [←q50,List.take_take]
    exact old50
  have h51 : (row51 X a b).take 5=[6,8,17,16,7] := by
    rw [←q51,List.take_take]
    exact old51
  have h52 : (row52 X a b c).take 5=[13,17,15,13,16] := by
    rw [←q52,List.take_take]
    exact old52
  have tail52 : (row52 X a b c).getD 5 0=9 := by
    rw [←q52,entry52]
    rfl
  exact ⟨X,a,b,c,{
    prior := prior
    xval := rfl
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := cut52
    q49 := q49
    q50 := q50
    q51 := q51
    q52 := q52
    q53 := q53
    selected := certificate X a b c g49 g51 h50 h51 h52 tail52
  }⟩

theorem caps_phase49_ten_eleven_sixth_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry49 : (rows.getD (base+49) []).take 3=[10,3,9])
    (entry53 : (rows.getD (base+53) []).take 4=[12,14,10,11])
    (entry52 : (rows.getD (base+52) []).take 6=[13,17,15,13,16,9])
    (cut52 : highCarryAt (rows.getD (base+52) []) (scalarCarry (base+52)) 6=0) :
    (rows.getD (base+51) []).take 6=[6,8,17,16,7,9] ∧
    (rows.getD (base+52) []).take 6=[13,17,15,13,16,9] ∧
    (rows.getD (base+53) []).take 5=[12,14,10,11,6] ∧
    highCarryAt (rows.getD (base+51) []) (scalarCarry (base+51)) 6=1 := by
  obtain ⟨x,a,b,c,p⟩ := caps_phase49_ten_eleven_sixth_profile
    width rows hc base hb entry49 entry53 entry52 cut52
  rcases p.selected with ⟨sel,h51,h52,h53⟩
  exact ⟨p.q51.trans h51,p.q52.trans h52,p.q53.trans h53,
    p.ccut.symm.trans (port_cut51 _ _ _ _ sel)⟩

#print axioms caps_phase49_ten_eleven_sixth_profile
#print axioms caps_phase49_ten_eleven_sixth_rows
end W20ScalarT240.Terminal49HighTenElevenSixth
