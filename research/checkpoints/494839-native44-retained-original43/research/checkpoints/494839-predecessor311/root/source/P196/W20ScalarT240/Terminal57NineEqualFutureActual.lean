import P196.W20ScalarT240.Terminal57NineEqualFutureAlgebra
import P196.W20ScalarT240.Terminal55SevenEighthActual

namespace W20ScalarT240.Terminal57NineEqualFuture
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


theorem caps_phase57_nine_equal_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 5)
    (hsource : (rows.getD (base+57) []).take 7=seed i)
    (hport : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=(inlet i).val) : Allowed i (rows.getD (base+65) [])
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) := by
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
  have ha0 : a0.val=(inlet i).val := acut.trans hport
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
  have E := actual_edge width rows hc (base+65) (phase_lt base 65 hb (by decide))
  have P := edge_ports width (base+65) _ _ E
  have h3 : 3<(rows.getD (base+65) []).length := by
    rw [P.1]
    omega
  let h : Fin 2 := ⟨highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4,
    Nat.lt_succ_of_le (P.2.2.2.2.1 4)⟩
  have link3 := highCarryAt_eq (rows.getD (base+65) []) (scalarCarry (base+65)) 3 h3
  change highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 3=
    ((rows.getD (base+65) []).getD 3 0+h.val)/10 at link3
  rw [take_value _ _ 5 3 (by decide) q65] at link3
  have result := Terminal65ThirdCarryPorts.caps_phase65_third_carry_ports width rows hc base hb
  rw [take_value _ _ 5 1 (by decide) q65,take_value _ _ 5 2 (by decide) q65,link3] at result
  have finite := certificate i a b c d e f g h result
  have four : (rows.getD (base+65) []).take 4=(row65 i a b c d e f g).take 4 := by
    have cropped := congrArg (List.take 4) q65
    simpa only [List.take_take,Nat.min_eq_left (by decide : 4≤5)] using cropped
  constructor
  · rw [four]
    exact finite.1
  · intro hnine
    have same : (row65 i a b c d e f g).getD 3 0=9 :=
      (take_value _ _ 5 3 (by decide) q65).symm.trans hnine
    exact finite.2 same

#print axioms caps_phase57_nine_equal_future

theorem caps_phase57_five_incoming_nine_equal_future_case
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (i : Fin 5)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hv : (rows.getD (base+56) []).getD 4 0=sourceV i)
    (hu : (rows.getD (base+56) []).getD 5 0=sourceU i)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (hbeta : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=(inlet i).val)
    (hgamma : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6=(inlet i).val)
    : Allowed i (rows.getD (base+65) [])
      (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) := by
  obtain ⟨m,y,v,z,u,r,s,k,x,t,l,A,B,a,b,e,aa,beta,gamma,delta,epsilon,zeta,p⟩ :=
    Terminal55SevenEighth.caps_phase57_five_incoming_eighth_profile
      width rows hc base hb hfive hhigh
  let old := p.prior.prior.prior
  have vval : v.val=sourceV i := old.prior.prior.prior.previous.vval.trans hv
  have uval : u.val=sourceU i := old.prior.prior.uval.trans hu
  have sval : s.val=9 := old.sval.trans hs
  have betaval : beta.val=(inlet i).val := old.beta_cut.trans hbeta
  have gammaval : gamma.val=(inlet i).val := old.gamma_cut.trans hgamma
  have corner : l.val=9 ∧ zeta.val=(inlet i).val := by
    have values : (inlet i).val=0 ∨ (inlet i).val=1 := by omega
    rcases values with hv | hv
    · have C := p.equal_zero sval (betaval.trans hv) (gammaval.trans hv)
      exact ⟨C.2.2.1,C.2.2.2.trans hv.symm⟩
    · have C := p.equal_one sval (betaval.trans hv) (gammaval.trans hv)
      exact ⟨C.2.2.1,C.2.2.2.trans hv.symm⟩
  have bval : b.val=(inlet i).val := by
    have link := old.cut56_link
    rw [sval,betaval] at link
    have bound := (inlet i).isLt
    omega
  have kval : k.val=Terminal55SevenSeventh.sixth57 (sourceU i) 9 (inlet i).val := by
    rw [old.k_eq,uval,sval,betaval]
  have source : (rows.getD (base+57) []).take 7=seed i := by
    rw [source_formula]
    simpa only [vval,uval,bval,kval,corner.1] using p.q57
  have port : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 7=(inlet i).val :=
    p.zeta_cut.symm.trans corner.2
  exact caps_phase57_nine_equal_future width rows hc base hb i source port

#print axioms caps_phase57_five_incoming_nine_equal_future_case
theorem caps_phase57_five_incoming_nine_equal_future_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (rows.getD (base+57) []).getD 2 0=5)
    (hhigh : (rows.getD (base+57) []).getD 3 0=13 ∨
      (rows.getD (base+57) []).getD 3 0=17)
    (hs : (rows.getD (base+56) []).getD 6 0=9)
    (heq : highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=
      highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6) :
    ∃ i : Fin 5,
      (rows.getD (base+56) []).getD 4 0=sourceV i ∧
      (rows.getD (base+56) []).getD 5 0=sourceU i ∧
      highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7=(inlet i).val ∧
      Allowed i (rows.getD (base+65) [])
        (highCarryAt (rows.getD (base+65) []) (scalarCarry (base+65)) 4) := by
  have selected := Terminal55SevenNineEqualFive.caps_phase57_five_incoming_nine_equal_five
    width rows hc base hb hfive hhigh hs heq
  obtain ⟨i,hv,hu,hbeta⟩ := index_of_selected _ _ _ selected
  refine ⟨i,hv,hu,hbeta,?_⟩
  exact caps_phase57_five_incoming_nine_equal_future_case
    width rows hc base hb i hfive hhigh hv hu hs hbeta (heq.symm.trans hbeta)

#print axioms caps_phase57_five_incoming_nine_equal_future_profile
end W20ScalarT240.Terminal57NineEqualFuture
