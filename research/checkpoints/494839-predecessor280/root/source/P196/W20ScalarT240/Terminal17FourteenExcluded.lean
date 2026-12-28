import P196.W20ScalarT240.Terminal17FourteenFutureActual
import P196.W20ScalarT240.MovingColumnDualTrap

namespace W20ScalarT240.Terminal17FourteenExcluded
open ColumnNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+20)-1=base+19 ∧ (base+19+1)%240=base+20 ∧
    (base+20+1)%240=base+21 ∧ base+19<240 ∧ base+20<240 ∧
    clock ((base+20)-1)=0 ∧ advance ((base+20)-1)≠1 ∧
    clock (base+20)=1 ∧ advance (base+20)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem width_lt (width : Nat) (hw : 6≤width) : 5<width := by omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem low_exit_one (l : Nat) (hl : l≤1) :
    (norm [12,15,9,3,10,9] l).2=1 := by
  have cases_l : l=0 ∨ l=1 := by omega
  rcases cases_l with rfl | rfl <;> rfl

private theorem selected_rows : ∀ b : Fin 2,
    Terminal17HighSixth.row20 (2 : Fin 5) (13 : Fin 19) 1 b 1=[12,15,9,3,10,9] ∧
    Terminal17HighSixth.row20 (2 : Fin 5) (18 : Fin 19) 0 b 1=[12,15,9,3,10,9] := by
  decide +kernel

private theorem selected_row20 (x : Fin 19) (a b c : Fin 2)
    (source_case : (x.val=13 ∧ a.val=1) ∨ (x.val=18 ∧ a.val=0))
    (middle : c.val=1) :
    Terminal17HighSixth.row20 (2 : Fin 5) x a b c=[12,15,9,3,10,9] := by
  have cc : c=1 := Fin.ext middle
  rcases source_case with s | s
  · have xx : x=13 := Fin.ext s.1
    have aa : a=1 := Fin.ext s.2
    simpa only [xx,aa,cc] using (selected_rows b).1
  · have xx : x=18 := Fin.ext s.1
    have aa : a=0 := Fin.ext s.2
    simpa only [xx,aa,cc] using (selected_rows b).2

theorem caps_phase20_dual_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (q20 : (rows.getD (base+20) []).take 6=[12,15,9,3,10,9])
    (cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0)
    (cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0) :
    False := by
  obtain ⟨prev,next19,next20,lt19,lt20,clockA,advanceA,clockB,advanceB⟩ :=
    phases base hb
  have edgeA0 := actual_edge width rows hc (base+19) lt19
  have edgeA : edgeB width ((base+20)-1) (rows.getD (base+19) [])
      (rows.getD (base+20) [])=true := by
    simpa only [prev,next19] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+20) lt20
  have edgeB' : edgeB width (base+20) (rows.getD (base+20) [])
      (rows.getD (base+21) [])=true := by
    simpa only [next20] using edgeB0
  have lo : lowCarryAt (rows.getD (base+20) [])
      (leftLow (base+20) (cut (base+20))) 6=1 := by
    change (norm ((rows.getD (base+20) []).take 6)
      (leftLow (base+20) (cut (base+20)))).2=1
    rw [q20]
    exact low_exit_one _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+20) (rows.getD (base+20) [])
    (rows.getD (base+21) []) edgeB'
  have value20 : (rows.getD (base+20) []).getD 5 0=9 :=
    take_value _ _ 6 5 (by decide) q20
  have prevB : highDigitAt (rows.getD (base+20) [])
      (scalarCarry (base+20)) 5=9 := by
    rw [highDigitAt_eq _ _ 5 (by rw [ports.1]; exact width_lt width hw)]
    change ((rows.getD (base+20) []).getD 5 0+
      highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6)%10=9
    rw [value20,cut20]
  have nextCut : highCarryAt (rows.getD (base+21) [])
      (scalarCarry ((base+20+1)%240)) (6-1)=0 := by
    simpa only [next20] using cut21
  exact MovingColumnDualTrap.moving_no_dual_trap width (base+20)
    (rows.getD (base+19) []) (rows.getD (base+20) []) (rows.getD (base+21) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    6 (by decide) hw lo cut20 nextCut prevB

theorem caps_low11_high13_fourteen_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (k11 : Fin 2)
    (hentry : (rows.getD (base+11) []).take 3=[1,7,5*k11.val])
    (h13one : highCarryAt (rows.getD (base+13) []) (scalarCarry (base+13)) 4=1)
    (hv : (rows.getD (base+17) []).getD 4 0=14) : False := by
  obtain ⟨x,a,b,c,d,e,f,g,h,p⟩ :=
    Terminal17FourteenFuture.caps_low11_high13_fourteen_profile
      width rows hc base hb k11 hentry h13one hv
  have q20 : (rows.getD (base+20) []).take 6=[12,15,9,3,10,9] :=
    p.original.q20.trans (selected_row20 x a b c p.source_case p.middle_one)
  have cut20 : highCarryAt (rows.getD (base+20) []) (scalarCarry (base+20)) 6=0 :=
    p.original.dcut.symm.trans p.next_zero
  have cut21 : highCarryAt (rows.getD (base+21) []) (scalarCarry (base+21)) 5=0 :=
    p.original.ecut.symm.trans p.tail_zero
  have hw := Terminal11LowWidthBoundary.caps_low11_width_six
    width rows hc base hb k11 hentry
  exact caps_phase20_dual_nine_excluded width rows hc base hb hw q20 cut20 cut21

#print axioms caps_phase20_dual_nine_excluded
#print axioms caps_low11_high13_fourteen_excluded
end W20ScalarT240.Terminal17FourteenExcluded
