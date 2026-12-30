import P196.W20ScalarT240.Terminal21NineSmallAlgebra
import P196.W20ScalarT240.Terminal17ElevenCommonFutureActual

namespace W20ScalarT240.Terminal21NineSmall
open ExceptionalPrefix Terminal76Boundary ActualPrefixForward ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase_lt (base t : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (ht : t≤24) : base+t<240 := by omega

private theorem quotient_zero_lt (v a : Nat) (h : (v+a)/10=0) : v<10 := by omega

private theorem bit_cases (c : Fin 2) : c.val=0 ∨ c.val=1 := by
  have bound := c.isLt
  omega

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

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem carry_gate (q : List Nat) (input i oldCut nextCut value : Nat)
    (hi : i<q.length) (hold : highCarryAt q input i=oldCut)
    (hnext : highCarryAt q input (i+1)=nextCut) (hvalue : q.getD i 0=value) :
    (value+nextCut)/10=oldCut := by
  have recurrence := highCarryAt_eq q input i hi
  rw [hold,hnext,hvalue] at recurrence
  exact recurrence.symm

theorem caps_phase19_twelve_zero_sixth_upper
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q19six : (rows.getD (base+19) []).take 6=[6,7,14,11,6,12])
    (cut19 : highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=0) :
    (rows.getD (base+21) []).getD 5 0≤14 := by
  have ports19 := edge_ports width (base+19) _ _
    (actual_edge width rows hc (base+19) (phase_lt base 19 hb (by decide)))
  let v := (rows.getD (base+19) []).getD 6 0
  obtain ⟨a,araw,e19⟩ := caps_forward_prefix width rows hc base hb
    19 (by decide) 7 (by decide) hw 7 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 7 := araw
  have gate : (v+a.val)/10=0 := carry_gate _ _ 6 0 a.val v
    (by rw [ports19.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
    cut19 acut.symm rfl
  let V : Fin 10 := ⟨v,quotient_zero_lt v a.val gate⟩
  have q19 : (rows.getD (base+19) []).take 7=[6,7,14,11,6,12,V.val] := by
    calc
      _ = (rows.getD (base+19) []).take 6 ++ [V.val] :=
        take_succ_getD _ 6 (by rw [ports19.1]; exact Nat.lt_of_lt_of_le (by decide : 6<7) hw)
      _ = [6,7,14,11,6,12,V.val] := congrArg (fun q : List Nat => q ++ [V.val]) q19six
  have q20 : (rows.getD (base+20) []).take 7=seed20 V a := by
    change (rows.getD (base+20) []).take 7=
      (step 19 ((rows.getD (base+19) []).take 7) a.val).take 7 at e19
    rw [q19] at e19
    exact e19
  obtain ⟨b,_braw,e20⟩ := caps_forward_prefix width rows hc base hb
    20 (by decide) 7 (by decide) hw 6 (by decide)
  have q21 : (rows.getD (base+21) []).take 6=seed21 V a b := by
    change (rows.getD (base+21) []).take 6=
      (step 20 ((rows.getD (base+20) []).take 7) b.val).take 6 at e20
    rw [q20] at e20
    exact e20
  have value21 := take_value _ _ 6 5 (by decide) q21
  rw [value21]
  exact zero19_upper V a b gate

theorem caps_phase21_951389_small_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q21five : (rows.getD (base+21) []).take 5=[9,5,13,8,9])
    (upper : (rows.getD (base+21) []).getD 5 0≤14)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=1)
    (cut22 : highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 5=1)
    (cut24 : highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1) : False := by
  have ports21 := edge_ports width (base+21) _ _
    (actual_edge width rows hc (base+21) (phase_lt base 21 hb (by decide)))
  let y : Fin 15 := ⟨(rows.getD (base+21) []).getD 5 0,Nat.lt_succ_of_le upper⟩
  have q21 : (rows.getD (base+21) []).take 6=[9,5,13,8,9,y.val] := by
    calc
      _ = (rows.getD (base+21) []).take 5 ++ [y.val] :=
        take_succ_getD _ 5 (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
      _ = [9,5,13,8,9,y.val] := congrArg (fun q : List Nat => q ++ [y.val]) q21five
  obtain ⟨a,araw,e21⟩ := caps_forward_prefix width rows hc base hb
    21 (by decide) 6 (by decide) hw 6 (by decide)
  have acut : a.val=highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 6 := araw
  have q22 : (rows.getD (base+22) []).take 6=next22 y a := by
    change (rows.getD (base+22) []).take 6=
      (step 21 ((rows.getD (base+21) []).take 6) a.val).take 6 at e21
    rw [q21] at e21
    exact e21
  obtain ⟨b,braw,e22⟩ := caps_forward_prefix width rows hc base hb
    22 (by decide) 6 (by decide) hw 6 (by decide)
  have bcut : b.val=highCarryAt (rows.getD (base+22) []) (scalarCarry (base+22)) 6 := braw
  have q23 : (rows.getD (base+23) []).take 6=next23 y a b := by
    change (rows.getD (base+23) []).take 6=
      (step 22 ((rows.getD (base+22) []).take 6) b.val).take 6 at e22
    rw [q22] at e22
    exact e22
  have gate21 : (y.val+a.val)/10=1 := carry_gate _ _ 5 1 a.val y.val
    (by rw [ports21.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
    cut21 acut.symm rfl
  have ports22 := edge_ports width (base+22) _ _
    (actual_edge width rows hc (base+22) (phase_lt base 22 hb (by decide)))
  have gate22 : ((next22 y a).getD 5 0+b.val)/10=1 := carry_gate _ _ 5 1 b.val _
    (by rw [ports22.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
    cut22 bcut.symm (take_value _ _ 6 5 (by decide) q22)
  have selected := small_nine_rows y a b gate21 gate22
  have literal23 : (rows.getD (base+23) []).take 6=[16,11,8,15,9,0] :=
    q23.trans selected.2
  obtain ⟨c,_craw,e23⟩ := caps_forward_prefix width rows hc base hb
    23 (by decide) 6 (by decide) hw 6 (by decide)
  have q24 : (rows.getD (base+24) []).take 6=[14,3,18,10,9,1+c.val] := by
    change (rows.getD (base+24) []).take 6=
      (step 23 ((rows.getD (base+23) []).take 6) c.val).take 6 at e23
    rw [literal23] at e23
    exact e23.trans (last_step c)
  have ports24 := edge_ports width (base+24) _ _
    (actual_edge width rows hc (base+24) (phase_lt base 24 hb (by decide)))
  let d : Fin 2 := ⟨highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 6,
    Nat.lt_succ_of_le (ports24.2.2.2.2.1 6)⟩
  have impossible : (1+c.val+d.val)/10=1 := carry_gate _ _ 5 1 d.val (1+c.val)
    (by rw [ports24.1]; exact Nat.lt_of_lt_of_le (by decide : 5<6) hw)
    cut24 rfl (take_value _ _ 6 5 (by decide) q24)
  exact (by decide : (0 : Nat)≠1) ((last_zero c d).symm.trans impossible)

theorem caps_low11_high13_eleven_cut19_six_one
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    highCarryAt (rows.getD (base+19) []) (scalarCarry (base+19)) 6=1 := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal17ElevenCommonFuture.caps_low11_high13_eleven_common_future
      width rows hc base hb k11 hentry h13one hv
  rcases bit_cases c with c0 | c1
  · have q19 : (rows.getD (base+19) []).take 6=[6,7,14,11,6,12] := by
      rcases p.source with s | s
      · have xx : x=(8 : Fin 19) := Fin.ext s.1
        have aa : a=(1 : Fin 2) := Fin.ext s.2
        have q := p.original.q19
        rw [xx,aa] at q
        exact q.trans (Terminal17ElevenCommonFuture.eight_rows b c d).2.1
      · exact (Terminal17ElevenNinePorts.caps_low11_high13_eleven_sixth_nine_profile
          width rows hc base hb k11 hentry h13one hv
          (p.original.xval.symm.trans s.1)).q19
    have hw7 := Terminal11LowWidthExtension.caps_low11_high13_width_seven
      width rows hc base hb k11 hentry h13one
    have upper := caps_phase19_twelve_zero_sixth_upper width rows hc base hb hw7 q19
      (p.original.ccut.symm.trans c0)
    have cuts : e.val=1 ∧ f.val=1 := by
      rcases p.carry_selection with s | s
      · exact ⟨s.2.2.1,s.2.2.2⟩
      · exact False.elim ((by decide : (0 : Nat)≠1) (c0.symm.trans s.1))
    have q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,9] := by
      simpa only [p.tlink,c0,Nat.add_zero] using p.q21
    exact False.elim (caps_phase21_951389_small_excluded width rows hc base hb
      (Nat.le_trans (by decide : 6≤7) hw7) q21 upper
      (p.original.ecut.symm.trans cuts.1) (p.original.fcut.symm.trans cuts.2)
      (p.hcut.symm.trans p.last24))
  · exact p.original.ccut.symm.trans c1

theorem caps_low11_high13_eleven_phase21_ten
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=11) :
    (rows.getD (base+21) []).take 5=[9,5,13,8,10] ∧
    highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 ∧
    highCarryAt (rows.getD (base+23) []) (scalarCarry (base+23)) 5=0 ∧
    highCarryAt (rows.getD (base+24) []) (scalarCarry (base+24)) 5=1 := by
  obtain ⟨x,t,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal17ElevenCommonFuture.caps_low11_high13_eleven_common_future
      width rows hc base hb k11 hentry h13one hv
  have c1 := p.original.ccut.trans
    (caps_low11_high13_eleven_cut19_six_one width rows hc base hb k11 hentry h13one hv)
  have selected : t.val=10 ∧ e.val=0 := by
    rcases p.carry_selection with s | s
    · exact False.elim ((by decide : (1 : Nat)≠0) (c1.symm.trans s.1))
    · exact s.2
  have q21 : (rows.getD (base+21) []).take 5=[9,5,13,8,10] := by
    simpa only [selected.1] using p.q21
  exact ⟨q21,p.original.ecut.symm.trans selected.2,
    p.gcut.symm.trans p.last23,p.hcut.symm.trans p.last24⟩

#print axioms caps_phase19_twelve_zero_sixth_upper
#print axioms caps_phase21_951389_small_excluded
#print axioms caps_low11_high13_eleven_cut19_six_one
#print axioms caps_low11_high13_eleven_phase21_ten
end W20ScalarT240.Terminal21NineSmall
