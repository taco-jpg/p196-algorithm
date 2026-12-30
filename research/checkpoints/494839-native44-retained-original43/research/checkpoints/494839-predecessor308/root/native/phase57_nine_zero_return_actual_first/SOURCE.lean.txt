import P196.W20ScalarT240.Terminal57NineZeroReturnAlgebra
import P196.W20ScalarT240.Terminal57FiveReturnGlobalActual
import P196.W20ScalarT240.Terminal55SevenNineForwardActual
import P196.W20ScalarT240.Terminal55SevenEighthActual

namespace W20ScalarT240.Terminal57NineZeroReturn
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


theorem caps_phase57_nine_zero_return_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 2)
    (hsource : (rows.getD (base+57) []).take 7=seed i)
    (hzero : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0) : False := by
  have ep := edge_ports width (base+57) _ _
    (actual_edge width rows hc _ (phase_lt base 57 hb (by decide)))
  have hlen : ((rows.getD (base+57) []).take 7).length=7 :=
    (congrArg List.length hsource).trans (source_facts i).1
  have hw : 7≤width := by
    rw [List.length_take,ep.1] at hlen
    omega
  have hw6 : 6≤width := Nat.le_trans (by decide) hw
  have hfive : (rows.getD (base+57) []).getD 2 0=5 :=
    (take_value _ _ 7 2 (by decide) hsource).trans (source_facts i).2
  obtain ⟨a0,acut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 7 (by decide) hw 7 (by decide)
  have ha0 : a0.val=0 := acut.trans hzero
  have q58 : (rows.getD (base+58) []).take 7=row58 i := by
    change (rows.getD (base+58) []).take 7=(step 57 ((rows.getD (base+57) []).take 7) a0.val).take 7 at out57
    rw [hsource,ha0] at out57
    exact out57
  obtain ⟨a,acut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 7 (by decide) hw 7 (by decide)
  have q59 : (rows.getD (base+59) []).take 7=row59 i a := by
    change (rows.getD (base+59) []).take 7=(step 58 ((rows.getD (base+58) []).take 7) a.val).take 7 at out58
    rw [q58] at out58
    exact out58
  obtain ⟨b,bcut,out59⟩ := actual_forward width rows hc base hb
    59 (by decide) 7 (by decide) hw 7 (by decide)
  have q60 : (rows.getD (base+60) []).take 7=row60 i a b := by
    change (rows.getD (base+60) []).take 7=(step 59 ((rows.getD (base+59) []).take 7) b.val).take 7 at out59
    rw [q59] at out59
    exact out59
  obtain ⟨c,ccut,out60⟩ := actual_forward width rows hc base hb
    60 (by decide) 7 (by decide) hw 6 (by decide)
  have q61 : (rows.getD (base+61) []).take 6=row61 i a b c := by
    change (rows.getD (base+61) []).take 6=(step 60 ((rows.getD (base+60) []).take 7) c.val).take 6 at out60
    rw [q60] at out60
    exact out60
  obtain ⟨d,dcut,out61⟩ := actual_forward width rows hc base hb
    61 (by decide) 6 (by decide) hw6 6 (by decide)
  have q62 : (rows.getD (base+62) []).take 6=row62 i a b c d := by
    change (rows.getD (base+62) []).take 6=(step 61 ((rows.getD (base+61) []).take 6) d.val).take 6 at out61
    rw [q61] at out61
    exact out61
  obtain ⟨e,ecut,out62⟩ := actual_forward width rows hc base hb
    62 (by decide) 6 (by decide) hw6 6 (by decide)
  have q63 : (rows.getD (base+63) []).take 6=row63 i a b c d e := by
    change (rows.getD (base+63) []).take 6=(step 62 ((rows.getD (base+62) []).take 6) e.val).take 6 at out62
    rw [q62] at out62
    exact out62
  obtain ⟨f,fcut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 6 (by decide) hw6 6 (by decide)
  have q64 : (rows.getD (base+64) []).take 6=row64 i a b c d e f := by
    change (rows.getD (base+64) []).take 6=(step 63 ((rows.getD (base+63) []).take 6) f.val).take 6 at out63
    rw [q63] at out63
    exact out63
  obtain ⟨g,gcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 6 (by decide) hw6 5 (by decide)
  have q65 : (rows.getD (base+65) []).take 5=row65 i a b c d e f g := by
    change (rows.getD (base+65) []).take 5=(step 64 ((rows.getD (base+64) []).take 6) g.val).take 5 at out64
    rw [q64] at out64
    exact out64
  have G := Terminal57FiveReturnGlobal.caps_phase57_five_return_profile width rows hc base hb hfive
  have result := G.returns
  change Allowed ((rows.getD (base+61) []).getD 2 0) ((rows.getD (base+61) []).getD 3 0)
    ((rows.getD (base+65) []).getD 1 0) ((rows.getD (base+65) []).getD 2 0) at result
  rw [take_value _ _ 6 2 (by decide) q61,take_value _ _ 6 3 (by decide) q61,
    take_value _ _ 5 1 (by decide) q65,take_value _ _ 5 2 (by decide) q65] at result
  exact certificate i a b c d e f g result

#print axioms caps_phase57_nine_zero_return_excluded

theorem caps_phase57_five_incoming_three_three_nine_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hv : (rows.getD (base+56) []).getD 4 0=3)
    (hu : (rows.getD (base+56) []).getD 5 0=3)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    : False := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,aa,beta,gamma,delta,epsilon,zeta,p⟩ :=
    Terminal55SevenEighth.caps_phase57_five_incoming_eighth_profile
      width rows hc base hb hfive hhigh
  let old := p.prior.prior.prior
  have ports := Terminal55SevenNineForward.caps_phase57_five_high_incoming_three_three_nine_ports
    width rows hc base hb hfive hhigh hv hu hs
  have hbeta := ports.1
  have hgamma := ports.2
  have vval : v.val=3 := old.prior.prior.prior.previous.vval.trans hv
  have uval : u.val=3 := old.prior.prior.uval.trans hu
  have sval : s.val=9 := old.sval.trans hs
  have betaval : beta.val=0 := old.beta_cut.trans hbeta
  have gammaval : gamma.val=0 := old.gamma_cut.trans hgamma
  have corner := p.equal_zero sval betaval gammaval
  have bval : b.val=0 := by
    have h : (9+0)/10=b.val := by simpa only [sval,betaval] using old.cut56_link
    exact h.symm
  have kval : k.val=12 := by
    rw [old.k_eq,uval,sval,betaval]
    rfl
  have source : (rows.getD (base+57) []).take 7=seed 0 := by
    simpa [seed,vval,uval,bval,kval,corner.2.2.1,Terminal55SevenSixth.fifth57] using p.q57
  have zero : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 :=
    p.zeta_cut.symm.trans corner.2.2.2
  exact caps_phase57_nine_zero_return_excluded width rows hc base hb 0 source zero

#print axioms caps_phase57_five_incoming_three_three_nine_excluded

theorem caps_phase57_five_incoming_seven_two_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hv : (rows.getD (base+56) []).getD 4 0=7)
    (hu : (rows.getD (base+56) []).getD 5 0=2)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (hbeta : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=0)
    (hgamma : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=0)
    : False := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,aa,beta,gamma,delta,epsilon,zeta,p⟩ :=
    Terminal55SevenEighth.caps_phase57_five_incoming_eighth_profile
      width rows hc base hb hfive hhigh
  let old := p.prior.prior.prior
  have vval : v.val=7 := old.prior.prior.prior.previous.vval.trans hv
  have uval : u.val=2 := old.prior.prior.uval.trans hu
  have sval : s.val=9 := old.sval.trans hs
  have betaval : beta.val=0 := old.beta_cut.trans hbeta
  have gammaval : gamma.val=0 := old.gamma_cut.trans hgamma
  have corner := p.equal_zero sval betaval gammaval
  have bval : b.val=0 := by
    have h : (9+0)/10=b.val := by simpa only [sval,betaval] using old.cut56_link
    exact h.symm
  have kval : k.val=11 := by
    rw [old.k_eq,uval,sval,betaval]
    rfl
  have source : (rows.getD (base+57) []).take 7=seed 1 := by
    simpa [seed,vval,uval,bval,kval,corner.2.2.1,Terminal55SevenSixth.fifth57] using p.q57
  have zero : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=0 :=
    p.zeta_cut.symm.trans corner.2.2.2
  exact caps_phase57_nine_zero_return_excluded width rows hc base hb 1 source zero

#print axioms caps_phase57_five_incoming_seven_two_nine_zero_excluded

end W20ScalarT240.Terminal57NineZeroReturn
