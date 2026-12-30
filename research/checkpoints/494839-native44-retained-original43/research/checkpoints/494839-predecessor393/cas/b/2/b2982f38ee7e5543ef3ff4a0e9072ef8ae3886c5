import P196.W20ScalarT240.Terminal56SixFifteenEightHighFutureAlgebra
import P196.W20ScalarT240.Terminal56SixFifteenEightSeventhActual
import P196.W20ScalarT240.Terminal61SixFourSevenFifthActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal56SixFifteenEightHighFuture
open ExceptionalPrefix ColumnNormalization Terminal76Boundary ActualPrefixForward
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

private theorem other_zero (B C : Nat) (hop : B+C=1) (hB : B=1) : C=0 := by
  omega

private theorem bit_zero (a : Nat) (ha : a≤1) (hne : a≠1) : a=0 := by
  omega

private theorem low_prefix_exit (inward : Nat) (h : inward≤1) :
    (norm [14,12,6,10,15,8,9] inward).2=0 := by
  have hcases : inward=0 ∨ inward=1 := by omega
  rcases hcases with rfl | rfl <;> rfl

private theorem moving_phases (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) :
    (base+56)-1=base+55 ∧ (base+55+1)%240=base+56 ∧
    (base+56+1)%240=base+57 ∧ base+55<240 ∧ base+56<240 ∧
    clock ((base+56)-1)=0 ∧ advance ((base+56)-1)≠1 ∧
    clock (base+56)=1 ∧ advance (base+56)=1 := by
  rcases hb with rfl | rfl | rfl <;> decide

private theorem actual_trap
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,15,8,9])
    (cut56 : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=1)
    (cut57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=1) :
    False := by
  obtain ⟨prev,next55,next56,lt55,lt56,clockA,advanceA,clockB,advanceB⟩ :=
    moving_phases base hb
  have edgeA0 := actual_edge width rows hc (base+55) lt55
  have edgeA : edgeB width ((base+56)-1) (rows.getD (base+55) [])
      (rows.getD (base+56) [])=true := by
    simpa only [prev,next55] using edgeA0
  have edgeB0 := actual_edge width rows hc (base+56) lt56
  have edgeB' : edgeB width (base+56) (rows.getD (base+56) [])
      (rows.getD (base+57) [])=true := by
    simpa only [next56] using edgeB0
  have lo : lowCarryAt (rows.getD (base+56) [])
      (leftLow (base+56) (cut (base+56))) 7=0 := by
    change (norm ((rows.getD (base+56) []).take 7)
      (leftLow (base+56) (cut (base+56)))).2=0
    rw [q56]
    exact low_prefix_exit _ (leftLow_le_one _ _)
  have ports := edge_ports width (base+56) _ _ edgeB'
  have value56 : (rows.getD (base+56) []).getD 6 0=9 :=
    take_value _ [14,12,6,10,15,8,9] 7 6 (by decide) q56
  have prevB : highDigitAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6=0 := by
    rw [highDigitAt_eq _ _ 6 (by rw [ports.1]; exact Nat.lt_of_lt_of_le (by decide) hw)]
    change ((rows.getD (base+56) []).getD 6 0+
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7)%10=0
    rw [value56,cut56]
  have nextCut : highCarryAt (rows.getD (base+57) [])
      (scalarCarry ((base+56+1)%240)) (7-1)=1 := by
    simpa only [next56] using cut57
  exact MovingColumnTrap.moving_no_trap width (base+56)
    (rows.getD (base+55) []) (rows.getD (base+56) []) (rows.getD (base+57) [])
    edgeA edgeB' clockA advanceA clockB advanceB
    7 (by decide) hw lo cut56 nextCut prevB

private theorem caps_high_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (t u w : Fin 19) (a b c : Fin 2)
    (ueq : u.val=Terminal56SixFifteenEightSeventh.sixth58 t.val a.val)
    (weq : w.val=Terminal56SixFifteenEightSeventh.sixth59 u.val b.val)
    (q59 : (rows.getD (base+59) []).take 6=[15,16,14,11,6,w.val])
    (ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6) :
    ∃ d : Fin 2,
      d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6 ∧
      (rows.getD (base+60) []).take 6=row60 t a b c ∧
      (rows.getD (base+61) []).take 5=row61 t a b c d := by
  obtain ⟨c0,ccut0,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have hc0 : c0=c := Fin.ext (ccut0.trans ccut.symm)
  have ww : w.val=Terminal56SixFifteenEightSeventh.sixth59
      (Terminal56SixFifteenEightSeventh.sixth58 t.val a.val) b.val := by
    rw [weq,ueq]
  have q60 : (rows.getD (base+60) []).take 6=row60 t a b c := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) c0.val).take 6 at out59
    simpa only [q59,hc0,ww,row60] using out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=row61 t a b c d := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) d.val).take 5 at out60
    simpa only [q60,row61] using out60
  exact ⟨d,dcut,q60,q61⟩

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2)
    (r s t u w : Fin 19) (alpha beta a b c d : Fin 2) : Prop where
  prior : Terminal56SixFifteenEightSeventh.ActualProfile
    width rows base i y z g A B C D v f r s t u w alpha beta a b c
  later : ∃ x : Fin 19, ∃ a61 b62 c63 : Fin 2,
    Terminal61SixFourSevenFifth.ActualProfile rows base x a61 b62 c63
  high : B.val=1
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  q60 : (rows.getD (base+60) []).take 6=row60 t a b c
  q61 : (rows.getD (base+61) []).take 5=row61 t a b c d
  row60_literal : row60 t a b c=[11,14,10,3,13,(row60 t a b c).getD 5 0]
  row61_literal : row61 t a b c d=[7,6,4,7,(row61 t a b c d).getD 4 0]
  eighteen_zero : t.val=18 → a.val=0
  selected : Selection t.val a.val c.val ((row60 t a b c).getD 5 0)
    ((row61 t a b c d).getD 4 0)

/-- The high58 branch retains the complete corrected incoming profile and
the complete new actual61 fifth profile. No free inlet is added. -/
theorem caps_phase56_six_fifteen_eight_high_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8)
    (hhigh : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
    ∃ r s t u w : Fin 19, ∃ alpha beta a b c d : Fin 2,
      ActualProfile width rows base i y z g A B C D v f r s t u w alpha beta a b c d := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩ :=
    Terminal56SixFifteenEightSeventh.caps_phase56_six_fifteen_eight_seventh_profile
      width rows hc base hb h56 h15 h8
  have hB : B.val=1 := p.prior.prior.prior.later.bcut.trans hhigh
  have hC : C.val=0 := other_zero _ _ p.opposite hB
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) p.prior.width_eight
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) p.prior.width_eight
  have q59 : (rows.getD (base+59) []).take 6=[15,16,14,11,6,w.val] := by
    simpa only [hB] using p.q59
  obtain ⟨d,dcut,q60,q61⟩ := caps_high_rows width rows hc base hb hw6
    t u w a b c p.u_eq p.w_eq q59 p.c_cut
  have q61four : (rows.getD (base+61) []).take 4=[7,6,4,7] := by
    simpa only [hB] using p.q61
  obtain ⟨x,a61,b62,c63,L⟩ :=
    Terminal61SixFourSevenFifth.caps_phase61_six_four_seven_fifth_profile
      width rows hc base hb q61four
  have lower_actual : 11≤(rows.getD (base+61) []).getD 4 0 := by
    simpa only [L.xval] using L.lower
  have value61 : (rows.getD (base+61) []).getD 4 0=(row61 t a b c d).getD 4 0 :=
    take_value _ (row61 t a b c d) 5 4 (by decide) q61
  have lower : 11≤(row61 t a b c d).getD 4 0 := by
    rw [←value61]
    exact lower_actual
  have high : (Terminal56SixFifteenEightSeventh.sixth58 t.val a.val+b.val)/10=1 := by
    rw [←p.u_eq]
    exact p.cut58.trans hB
  have low : (Terminal56SixFifteenEightSeventh.sixth59
      (Terminal56SixFifteenEightSeventh.sixth58 t.val a.val) b.val+c.val)/10=0 := by
    rw [←p.u_eq,←p.w_eq]
    exact p.cut59.trans hC
  have scalar := certificate t a b c d p.cut57 high low lower
  have port : t.val=18 → a.val=0 := by
    intro ht
    have fixed := eighteen_inverse s beta (p.t_eq.symm.trans ht)
    have q56nine : (rows.getD (base+56) []).take 7=[14,12,6,10,15,8,9] := by
      simpa only [fixed.1] using p.q56
    have cut56one : highCarryAt (rows.getD (base+56) [])
        (scalarCarry (base+56)) 7=1 := p.beta_cut.symm.trans fixed.2
    have noone : a.val≠1 := by
      intro ha
      exact actual_trap width rows hc base hb hw7 q56nine cut56one (p.a_cut.symm.trans ha)
    exact bit_zero a.val (Nat.le_of_lt_succ a.isLt) noone
  exact ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,d,{
    prior := p
    later := ⟨x,a61,b62,c63,L⟩
    high := hB
    dcut := dcut
    q60 := q60
    q61 := q61
    row60_literal := scalar.2.1
    row61_literal := scalar.2.2
    eighteen_zero := port
    selected := selected_of_raw _ _ _ _ _ scalar.1 port }⟩

theorem caps_phase56_six_fifteen_eight_high_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8)
    (hhigh : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1) :
    Selection ((rows.getD (base+57) []).getD 5 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6)
      ((rows.getD (base+60) []).getD 5 0) ((rows.getD (base+61) []).getD 4 0) := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,d,p⟩ :=
    caps_phase56_six_fifteen_eight_high_profile width rows hc base hb h56 h15 h8 hhigh
  have value60 : (rows.getD (base+60) []).getD 5 0=(row60 t a b c).getD 5 0 :=
    take_value _ (row60 t a b c) 6 5 (by decide) p.q60
  have value61 : (rows.getD (base+61) []).getD 4 0=(row61 t a b c d).getD 4 0 :=
    take_value _ (row61 t a b c d) 5 4 (by decide) p.q61
  simpa only [p.prior.tval,p.prior.a_cut,p.prior.c_cut,←value60,←value61] using p.selected

#print axioms caps_phase56_six_fifteen_eight_high_profile
#print axioms caps_phase56_six_fifteen_eight_high_values
end W20ScalarT240.Terminal56SixFifteenEightHighFuture
