import P196.W20ScalarT240.Terminal56SixFifteenEightLowFutureAlgebra
import P196.W20ScalarT240.Terminal56SixFifteenEightHighClosedActual
import P196.W20ScalarT240.Terminal61SixFourSixFifthActual

namespace W20ScalarT240.Terminal56SixFifteenEightLowFuture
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
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤69) : base+s<240 := by
  omega

private theorem phase_facts (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤68) :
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
    (s : Nat) (hs : s≤68) (k : Nat) (hk : 0<k) (hkw : k≤width)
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


private theorem prefix_width (q p : List Nat) (width n : Nat)
    (hlen : q.length=width) (hp : q.take n=p) (plen : p.length=n) : n≤width := by
  have measured := congrArg List.length hp
  have hm : Nat.min n width=n := by
    simpa only [List.length_take,hlen,plen] using measured
  exact hm.symm.trans_le (Nat.min_le_right n width)

/-- The complete original low58 witness and complete generic61 future
remain attached to the same rows. The60 cut6 inlet is new and independent. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (t : Fin 19) (a b c d : Fin 2) (x : Fin 19) (e f g h j : Fin 2) : Prop where
  prior : ∃ i : Fin 2, ∃ y z : Fin 19, ∃ G A B C D : Fin 2,
    ∃ v : Fin 19, ∃ f0 : Fin 2, ∃ r s u w : Fin 19, ∃ alpha beta : Fin 2,
      Terminal56SixFifteenEightHighClosed.LowProfile
        width rows base i y z G A B C D v f0 r s t u w alpha beta a b c
  future : Terminal61SixFourSixFifth.ActualProfile rows base x e f g h j
  tval : t.val=(rows.getD (base+57) []).getD 5 0
  acut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  bcut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  ccut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  dcut : d.val=highCarryAt (rows.getD (base+60) []) (scalarCarry (base+60)) 6
  q59 : (rows.getD (base+59) []).take 6=
    [15,16,14,11,5,tail59 t.val a.val b.val]
  q60 : (rows.getD (base+60) []).take 6=row60 t a b c
  q61 : (rows.getD (base+61) []).take 5=row61 t a b c d
  x_eq : x.val=(row61 t a b c d).getD 4 0
  selected : Profile t.val a.val c.val (row60 t a b c) (row61 t a b c d)

theorem caps_phase56_six_fifteen_eight_low_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    ∃ t : Fin 19, ∃ a b c d : Fin 2, ∃ x : Fin 19, ∃ e f g h j : Fin 2,
      ActualProfile width rows base t a b c d x e f g h j := by
  obtain ⟨i,y,z,G,A,B,C,D,v,f0,r,s,t,u,w,alpha,beta,a,b,c,p⟩ :=
    Terminal56SixFifteenEightHighClosed.caps_phase56_six_fifteen_eight_low_profile
      width rows hc base hb h56 h15 h8
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc _ (phase_lt base 59 hb (by decide)))
  have hw6 : 6≤width := prefix_width _ _ width 6 ports59.1 p.prior.q59 rfl
  have q59 : (rows.getD (base+59) []).take 6=
      [15,16,14,11,5,tail59 t.val a.val b.val] := by
    simpa only [p.zero58,Nat.add_zero,p.prior.w_eq,p.prior.u_eq,tail59] using p.prior.q59
  obtain ⟨cc,ccut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 6 (by decide) hw6 6 (by decide)
  have ceq : cc=c := Fin.ext (ccut.trans p.prior.c_cut.symm)
  subst cc
  have q60 : (rows.getD (base+60) []).take 6=row60 t a b c := by
    change (rows.getD (base+60) []).take 6=
      (step 59 ((rows.getD (base+59) []).take 6) c.val).take 6 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨d,dcut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 6 (by decide) hw6 5 (by decide)
  have q61 : (rows.getD (base+61) []).take 5=row61 t a b c d := by
    change (rows.getD (base+61) []).take 5=
      (step 60 ((rows.getD (base+60) []).take 6) d.val).take 5 at out60
    rw [q60] at out60
    exact out60
  obtain ⟨x,e,f,g,h,j,future⟩ :=
    Terminal61SixFourSixFifth.caps_phase61_six_four_six_fifth_profile
      width rows hc base hb p.q61
  have xeq : x.val=(row61 t a b c d).getD 4 0 :=
    future.trace.xval.trans (take_value _ _ 5 4 (by decide) q61)
  have values := Terminal61SixFourSixFifth.profile_values
    _ _ _ _ _ _ _ _ _ _ future.selected
  rw [xeq] at values
  have late : Terminal56SixFifteenEightSeventh.LateProfile
      t.val a.val b.val c.val 0 1 := by
    simpa only [p.zero58,p.one59] using p.prior.late
  exact ⟨t,a,b,c,d,x,e,f,g,h,j,{
    prior := ⟨i,y,z,G,A,B,C,D,v,f0,r,s,u,w,alpha,beta,p⟩
    future := future
    tval := p.prior.tval
    acut := p.prior.a_cut
    bcut := p.prior.b_cut
    ccut := p.prior.c_cut
    dcut := dcut
    q59 := q59
    q60 := q60
    q61 := q61
    x_eq := xeq
    selected := certificate t a b c d late values }⟩

theorem caps_phase56_six_fifteen_eight_low_selection
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    Selection ((rows.getD (base+57) []).getD 5 0)
      (highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6)
      (highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6)
      ((rows.getD (base+60) []).getD 5 0)
      ((rows.getD (base+61) []).getD 4 0) := by
  obtain ⟨t,a,b,c,d,x,e,f,g,h,j,p⟩ :=
    caps_phase56_six_fifteen_eight_low_future_profile width rows hc base hb h56 h15 h8
  have hsel := p.selected.1
  have v60 := take_value _ _ 6 5 (by decide) p.q60
  have v61 := take_value _ _ 5 4 (by decide) p.q61
  rw [←v60,←v61,p.tval,p.acut,p.ccut] at hsel
  exact hsel

theorem caps_phase56_six_fifteen_eight_low_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    (rows.getD (base+57) []).getD 5 0∈[9,10,11,12,13] ∧
      (rows.getD (base+61) []).getD 4 0∈[4,5,6,8,9,10,11] := by
  exact selection_values _ _ _ _ _
    (caps_phase56_six_fifteen_eight_low_selection width rows hc base hb h56 h15 h8)

#print axioms caps_phase56_six_fifteen_eight_low_future_profile
#print axioms caps_phase56_six_fifteen_eight_low_selection
#print axioms caps_phase56_six_fifteen_eight_low_values
end W20ScalarT240.Terminal56SixFifteenEightLowFuture
