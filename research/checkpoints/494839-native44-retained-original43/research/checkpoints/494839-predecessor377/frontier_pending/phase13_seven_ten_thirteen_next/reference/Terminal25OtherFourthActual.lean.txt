import P196.W20ScalarT240.Terminal25OtherFourthAlgebra
import P196.W20ScalarT240.Terminal25TenElevenFourthActual

namespace W20ScalarT240.Terminal25OtherFourth
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
open Terminal25TenElevenFourth
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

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

def ActualProfile (rows : List (List Nat)) (base v : Nat) : Prop :=
  Profile v ((rows.getD (base+25) []).getD 3 0)
    (highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4)
    (highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4)
    (highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4)
    (highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2)
    ((rows.getD (base+26) []).take 4) ((rows.getD (base+27) []).take 4)
    ((rows.getD (base+28) []).take 4) ((rows.getD (base+29) []).take 3)

theorem caps_phase25_other_fourth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (j : Fin 3)
    (hentry : (rows.getD (base+25) []).take 3=[8,12,sourceThird j]) :
    ActualProfile rows base (sourceThird j) := by
  have ports := edge_ports width (base+25) _ _
    (actual_edge width rows hc (base+25) (by omega))
  let x := (rows.getD (base+25) []).getD 3 0
  have q25 : (rows.getD (base+25) []).take 4=[8,12,sourceThird j,x] := by
    calc
      _ = (rows.getD (base+25) []).take 3 ++ [x] :=
        take_succ_getD _ 3 (by rw [ports.1]; omega)
      _ = [8,12,sourceThird j,x] :=
        congrArg (fun q : List Nat => q ++ [x]) hentry
  have xb : x≤18 := ports.2.2.1 x (List.mem_of_mem_take (by rw [q25]; simp))
  let X : Fin 19 := ⟨x,Nat.lt_succ_of_le xb⟩
  have xval : X.val=(rows.getD (base+25) []).getD 3 0 := rfl
  obtain ⟨a,b,c,d,h,p⟩ :=
    caps_phase25_fourth_transport width rows hc base hb hw (sourceThird j) X.val q25
  have result := certificate j X a b c d h p.entry p.relative
  unfold ActualProfile
  simpa only [xval,p.acut,p.ccut,p.dcut,p.hcut,p.q26,p.q27,p.q28,p.q29] using result

theorem caps_phase25_sixteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+25) []).take 3=[8,12,16]) : False := by
  have p := caps_phase25_other_fourth_profile width rows hc base hb hw 2 hentry
  exact profile_sixteen_excluded _ _ _ _ _ _ _ _ _ p

theorem caps_phase25_fifteen_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+25) []).take 3=[8,12,15]) :
    highCarryAt (rows.getD (base+27) []) (scalarCarry (base+27)) 4=1 ∧
    highCarryAt (rows.getD (base+28) []) (scalarCarry (base+28)) 4=0 ∧
    highCarryAt (rows.getD (base+29) []) (scalarCarry (base+29)) 2=0 ∧
    (((rows.getD (base+25) []).getD 3 0=12 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=1) ∨
     ((rows.getD (base+25) []).getD 3 0=17 ∧
      highCarryAt (rows.getD (base+25) []) (scalarCarry (base+25)) 4=0)) ∧
    (rows.getD (base+27) []).take 4=[14,13,8,9] ∧
    (rows.getD (base+28) []).take 4=[9,7,18,9] ∧
    (rows.getD (base+29) []).take 3=[17,16,8] := by
  have p := caps_phase25_other_fourth_profile width rows hc base hb hw 1 hentry
  exact profile_fifteen_future _ _ _ _ _ _ _ _ _ p

theorem caps_phase25_fourteen_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 4≤width)
    (hentry : (rows.getD (base+25) []).take 3=[8,12,14]) :
    ActualProfile rows base 14 := by
  exact caps_phase25_other_fourth_profile width rows hc base hb hw 0 hentry

#print axioms caps_phase25_other_fourth_profile
#print axioms caps_phase25_sixteen_excluded
#print axioms caps_phase25_fifteen_future
#print axioms caps_phase25_fourteen_profile
end W20ScalarT240.Terminal25OtherFourth
