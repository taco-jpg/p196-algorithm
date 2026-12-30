import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTailAlgebra
import P196.W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenForwardActual
import P196.W20ScalarT240.Terminal73ThirdLowerActual
import P196.W20ScalarT240.MovingColumnTrap

namespace W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTail
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196LateLowerEdge
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_cut := p196LateLowerCut
private abbrev take_value := p196FiveSeventeenIncomingValue

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

private theorem append_six (q p : List Nat) (hl : 6≤q.length)
    (hp : q.take 5=p) : q.take 6=p++[q.getD 5 0] := by
  calc
    _ = q.take 5++[q.getD 5 0] := take_succ_getD q 5 (by omega)
    _ = p++[q.getD 5 0] := by rw [hp]

/-- The literal moving60 obstruction uses its own cut6 and the actual61
cut5. No bit from another row or another depth is identified with them. -/
theorem caps_phase60_five_fifteen_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hw6 : 6≤width)
    (entry60 : (Q rows base 60).take 5=[11,14,3,18,5])
    (fifteen61 : (Q rows base 61).getD 4 0=15)
    (high61 : H rows base 61 5=1) : False := by
  have ports60 := edge_ports width (base+60) _ _
    (actual_edge width rows hc (base+60) (by omega))
  have len60 : (Q rows base 60).length=width := ports60.1
  let w := (Q rows base 60).getD 5 0
  have raw60 : (Q rows base 60).take 6=[11,14,3,18,5,w] := by
    simpa only [List.cons_append,List.nil_append] using
      (append_six (Q rows base 60) [11,14,3,18,5] (by rw [len60]; omega) entry60)
  have wb : w≤18 := ports60.2.2.1 w
    (List.mem_of_mem_take (by rw [raw60]; simp))
  obtain ⟨d,dcut,out60⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 60 (by decide) (by decide)
      6 (by decide) hw6 5 (by decide)
  have image : (Q rows base 61).take 5=
      (step 60 [11,14,3,18,5,w] d.val).take 5 := by
    simpa only [raw60] using out60
  have value : (Q rows base 61).getD 4 0=X w d.val :=
    (take_value _ _ 5 4 (by decide) image).trans (image60 w d.val)
  obtain ⟨w9,d1⟩ := incoming_fifteen w d.val wb
    (Nat.le_of_lt_succ d.isLt) (value.symm.trans fifteen61)
  have literal60 : (Q rows base 60).take 6=[11,14,3,18,5,9] := by
    simpa only [w9] using raw60
  have value60 : (Q rows base 60).getD 5 0=9 := w9
  have high60 : H rows base 60 6=1 := dcut.symm.trans d1
  have low60 : lowCarryAt (Q rows base 60)
      (leftLow (base+60) (cut (base+60))) 6=0 := by
    unfold lowCarryAt
    rw [literal60]
    rcases hb with rfl | rfl | rfl <;> decide
  have previous : highDigitAt (Q rows base 60)
      (scalarCarry (base+60)) (6-1)=0 := by
    change highDigitAt (Q rows base 60) (scalarCarry (base+60)) 5=0
    rw [highDigitAt_eq _ _ 5 (by rw [len60]; omega)]
    change ((Q rows base 60).getD 5 0+H rows base 60 6)%10=0
    rw [value60,high60]
  have edge59 := actual_edge width rows hc (base+59) (by omega)
  have edge60 := actual_edge width rows hc (base+60) (by omega)
  have next59 : (base+59+1)%240=base+60 := by omega
  have next60 : (base+60+1)%240=base+61 := by omega
  have before : base+60-1=base+59 := by omega
  rw [next59] at edge59
  rw [next60] at edge60
  have edgeA : edgeB width (base+60-1) (Q rows base 59) (Q rows base 60)=true := by
    simpa only [before] using edge59
  have clockA : clock (base+60-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+60-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+60)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+60)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have target : highCarryAt (Q rows base 61)
      (scalarCarry ((base+60+1)%240)) (6-1)=1 := by
    simpa only [next60] using high61
  exact MovingColumnTrap.moving_no_trap width (base+60)
    (Q rows base 59) (Q rows base 60) (Q rows base 61)
    edgeA edge60 clockA advanceA clockB advanceB 6 (by decide) hw6
    low60 high60 target previous

/-- The complete original caller and every earlier/future profile remain
available. The only fresh bits are actual58/59/60 cut6. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal57FiveSeventeenFifthSeventeenForward.ActualProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma
  fcut : f.val=H rows base 58 6
  gcut : g.val=H rows base 59 6
  hcut : h.val=H rows base 60 6
  q57 : (Q rows base 57).take 6=[8,9,5,17,17,k.val]
  q58 : (Q rows base 58).take 6=[16,18,11,15,15,R k.val gamma.val]
  q59 : (Q rows base 59).take 6=
    [15,16,11,8,12,V (R k.val gamma.val) f.val]
  q60 : (Q rows base 60).take 6=
    [11,14,3,18,5,W (V (R k.val gamma.val) f.val) g.val]
  q61 : (Q rows base 61).take 5=
    [7,8,12,14,X (W (V (R k.val gamma.val) f.val) g.val) h.val]
  fifth61_eq : (Q rows base 61).getD 4 0=
    X (W (V (R k.val gamma.val) f.val) g.val) h.val
  fifth61_values : (Q rows base 61).getD 4 0=11 ∨ (Q rows base 61).getD 4 0=13
  ports : Ports k.val gamma.val g.val ((Q rows base 61).getD 4 0)
  sixth57_values : k.val=2 ∨ k.val=3 ∨ k.val=7
  cut59six_one : H rows base 59 6=1
  cut60five_zero : H rows base 60 5=0
  sixth55_nine : z.val=9
  cut55six_zero : a.val=0
  earlier_seventh :
    (r.val=5 ∧ alpha.val=1 ∧ s.val=12 ∧ k.val=2) ∨
    (r.val=6 ∧ alpha.val=0 ∧ s.val=13 ∧ k.val=3) ∨
    (r.val=8 ∧ alpha.val=0 ∧ s.val=17 ∧ k.val=7)

theorem caps_phase57_five_seventeen_fifth_seventeen_tail_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      ActualProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,p⟩ :=
    Terminal57FiveSeventeenFifthSeventeenForward.caps_phase57_five_seventeen_fifth_seventeen_forward_profile
      width rows hc base hb hfive hseventeen hfifth
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  have hw6 : 6≤width :=
    Nat.le_trans (by decide : 6≤8) incoming.prior.width_eight
  obtain ⟨w,x,t,f0,g0,h0,middle⟩ := p.prior.middle
  have w17 : w.val=17 := middle.wval.trans hseventeen
  have x17 : x.val=17 := middle.xval.trans hfifth
  have q57Five : (Q rows base 57).take 5=[8,9,5,17,17] := by
    simpa only [w17,x17] using middle.q57
  have q58Five : (Q rows base 58).take 5=[16,18,11,15,15] :=
    middle.q58.trans (by
      simpa only [w17] using row58_seventeen_zero x e x17 p.prior.e_zero)
  have len57 : (Q rows base 57).length=width :=
    (edge_ports width (base+57) _ _
      (actual_edge width rows hc (base+57) (by omega))).1
  have len58 : (Q rows base 58).length=width :=
    (edge_ports width (base+58) _ _
      (actual_edge width rows hc (base+58) (by omega))).1
  have len59 : (Q rows base 59).length=width :=
    (edge_ports width (base+59) _ _
      (actual_edge width rows hc (base+59) (by omega))).1
  have len60 : (Q rows base 60).length=width :=
    (edge_ports width (base+60) _ _
      (actual_edge width rows hc (base+60) (by omega))).1
  have q57Six : (Q rows base 57).take 6=[8,9,5,17,17,k.val] := by
    simpa only [←seven.kval,List.cons_append,List.nil_append] using
      (append_six (Q rows base 57) [8,9,5,17,17] (by rw [len57]; omega) q57Five)
  obtain ⟨a57,a57cut,out57⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 57 (by decide) (by decide)
      6 (by decide) hw6 6 (by decide)
  have same57 : a57=gamma := Fin.ext (a57cut.trans seven.gamma_cut.symm)
  have forward57 : (Q rows base 58).take 6=
      (step 57 [8,9,5,17,17,k.val] gamma.val).take 6 := by
    simpa only [q57Six,same57] using out57
  have sixth58 : (Q rows base 58).getD 5 0=R k.val gamma.val :=
    (image_value _ _ 6 5 (by decide) forward57).trans (image57 k.val gamma.val)
  have q58Six : (Q rows base 58).take 6=[16,18,11,15,15,R k.val gamma.val] := by
    simpa only [sixth58,List.cons_append,List.nil_append] using
      (append_six (Q rows base 58) [16,18,11,15,15] (by rw [len58]; omega) q58Five)
  obtain ⟨f,fcut,out58⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 58 (by decide) (by decide)
      6 (by decide) hw6 6 (by decide)
  have forward58 : (Q rows base 59).take 6=
      (step 58 [16,18,11,15,15,R k.val gamma.val] f.val).take 6 := by
    simpa only [q58Six] using out58
  have sixth59 : (Q rows base 59).getD 5 0=V (R k.val gamma.val) f.val :=
    (image_value _ _ 6 5 (by decide) forward58).trans
      (image58 (R k.val gamma.val) f.val)
  have q59Six : (Q rows base 59).take 6=
      [15,16,11,8,12,V (R k.val gamma.val) f.val] := by
    simpa only [sixth59,List.cons_append,List.nil_append] using
      (append_six (Q rows base 59) [15,16,11,8,12] (by rw [len59]; omega) p.prior.q59)
  obtain ⟨g,gcut,out59⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 59 (by decide) (by decide)
      6 (by decide) hw6 6 (by decide)
  have forward59 : (Q rows base 60).take 6=
      (step 59 [15,16,11,8,12,V (R k.val gamma.val) f.val] g.val).take 6 := by
    simpa only [q59Six] using out59
  have sixth60 : (Q rows base 60).getD 5 0=W (V (R k.val gamma.val) f.val) g.val :=
    (image_value _ _ 6 5 (by decide) forward59).trans
      (image59 (V (R k.val gamma.val) f.val) g.val)
  have q60Six : (Q rows base 60).take 6=
      [11,14,3,18,5,W (V (R k.val gamma.val) f.val) g.val] := by
    simpa only [sixth60,List.cons_append,List.nil_append] using
      (append_six (Q rows base 60) [11,14,3,18,5] (by rw [len60]; omega) p.q60)
  obtain ⟨h,hcut,out60⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 60 (by decide) (by decide)
      6 (by decide) hw6 5 (by decide)
  have forward60 : (Q rows base 61).take 5=
      (step 60 [11,14,3,18,5,W (V (R k.val gamma.val) f.val) g.val] h.val).take 5 := by
    simpa only [q60Six] using out60
  have fifth61 : (Q rows base 61).getD 4 0=
      X (W (V (R k.val gamma.val) f.val) g.val) h.val :=
    (take_value _ _ 5 4 (by decide) forward60).trans
      (image60 (W (V (R k.val gamma.val) f.val) g.val) h.val)
  obtain ⟨x61,a61,b62,c63,d64,later⟩ := p.forward
  have notFifteen : x61.val≠15 := by
    intro fifteen
    have a1 := selected_fifteen_inlet x61.val a61.val c63.val
      ((Q rows base 65).getD 3 0) later.selected fifteen
    exact caps_phase60_five_fifteen_high_excluded width rows hc base hb hw6 p.q60
      (later.xval.symm.trans fifteen) (later.acut.symm.trans a1)
  have fifthValues : (Q rows base 61).getD 4 0=11 ∨
      (Q rows base 61).getD 4 0=13 := by
    simpa only [later.xval] using
      (selected_remaining x61.val a61.val c63.val
        ((Q rows base 65).getD 3 0) later.selected notFifteen)
  have q61Five : (Q rows base 61).take 5=
      [7,8,12,14,X (W (V (R k.val gamma.val) f.val) g.val) h.val] := by
    simpa only [later.xval,fifth61] using later.q61
  have sourceZero : (k.val+gamma.val)/10=0 :=
    seven.cut57_link.trans p.prior.e_zero
  have link59 := actual_cut width rows hc (base+59) (by omega)
    5 hw6 _ q59Six g gcut
  change H rows base 59 5=(V (R k.val gamma.val) f.val+g.val)/10 at link59
  have middleOne : (V (R k.val gamma.val) f.val+g.val)/10=1 :=
    link59.symm.trans p.prior.cut59_one
  have targetValues :
      X (W (V (R k.val gamma.val) f.val) g.val) h.val=11 ∨
      X (W (V (R k.val gamma.val) f.val) g.val) h.val=13 := by
    simpa only [fifth61] using fifthValues
  have portsFormula := tail_ports k.val gamma.val f.val g.val h.val
    (Nat.le_of_lt_succ gamma.isLt) (Nat.le_of_lt_succ f.isLt)
    (Nat.le_of_lt_succ g.isLt) (Nat.le_of_lt_succ h.isLt)
    sourceZero middleOne targetValues
  have portsActual : Ports k.val gamma.val g.val ((Q rows base 61).getD 4 0) := by
    simpa only [fifth61] using portsFormula
  have kValues : k.val=2 ∨ k.val=3 ∨ k.val=7 := by
    rcases portsFormula.2 with port | port | port | port
    · exact Or.inl port.1
    · exact Or.inr (Or.inl port.1)
    · exact Or.inr (Or.inr port.1)
    · exact Or.inr (Or.inr port.1)
  have gOne : g.val=1 := portsFormula.1
  have middleCases := middle_inverse (V (R k.val gamma.val) f.val) g.val h.val
    (v_bound (R k.val gamma.val) f.val (r_bound k.val gamma.val)
      (Nat.le_of_lt_succ f.isLt))
    (Nat.le_of_lt_succ g.isLt) (Nat.le_of_lt_succ h.isLt)
    middleOne targetValues
  have cut60Zero :
      (W (V (R k.val gamma.val) f.val) g.val+h.val)/10=0 := by
    rcases middleCases with twelve | thirteen
    · rw [twelve.2.2.1]
      exact Nat.div_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ h.isLt) 6)
          (by decide : 6+1<10))
    · rw [thirteen.2.2.1]
      exact Nat.div_eq_of_lt
        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_of_lt_succ h.isLt) 8)
          (by decide : 8+1<10))
  have link60 := actual_cut width rows hc (base+60) (by omega)
    5 hw6 _ q60Six h hcut
  change H rows base 60 5=
    (W (V (R k.val gamma.val) f.val) g.val+h.val)/10 at link60
  have high60Zero : H rows base 60 5=0 := link60.trans cut60Zero
  have lower55 : 5≤z.val := by simpa only [six.zval] using incoming.sixth55.1
  have upper55 : z.val≤9 := by simpa only [six.zval] using incoming.sixth55.2
  have old55 : (z.val+a.val)/10=0 := six.cut55_link.trans incoming.A_zero
  obtain ⟨zNine,aZero⟩ := Terminal57FiveSeventeenSixthNine.nine_source
    z.val a.val lower55 upper55 (Nat.le_of_lt_succ a.isLt)
    old55 (six.u_eq.symm.trans p.prior.u_nine)
  have source55 : (r.val+alpha.val)/10=0 := seven.cut55_link.trans aZero
  have image56 : s.val=Terminal55SevenSeventh.seventh56 9 r.val alpha.val := by
    simpa only [zNine] using seven.s_eq
  have reflected57 : k.val=s.val%10 := by
    simpa only [p.prior.u_nine,p.prior.b_one] using seven.k_same_cut
  have earlier := earlier_seventh r.val alpha.val s.val beta.val k.val
    (Nat.le_of_lt_succ alpha.isLt) (Nat.le_of_lt_succ s.isLt)
    (Nat.le_of_lt_succ beta.isLt) source55 image56
    (seven.cut56_link.trans p.prior.b_one) reflected57 kValues
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,{
    prior := p
    fcut := fcut
    gcut := gcut
    hcut := hcut
    q57 := q57Six
    q58 := q58Six
    q59 := q59Six
    q60 := q60Six
    q61 := q61Five
    fifth61_eq := fifth61
    fifth61_values := fifthValues
    ports := portsActual
    sixth57_values := kValues
    cut59six_one := gcut.symm.trans gOne
    cut60five_zero := high60Zero
    sixth55_nine := zNine
    cut55six_zero := aZero
    earlier_seventh := earlier }⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_tail_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17) :
    Ports ((Q rows base 57).getD 5 0) (H rows base 57 6) (H rows base 59 6)
      ((Q rows base 61).getD 4 0) ∧
    H rows base 60 5=0 ∧
    (Q rows base 55).getD 5 0=9 ∧ H rows base 55 6=0 ∧
    (((Q rows base 55).getD 6 0=5 ∧ H rows base 55 7=1 ∧
       (Q rows base 56).getD 6 0=12 ∧ (Q rows base 57).getD 5 0=2) ∨
     ((Q rows base 55).getD 6 0=6 ∧ H rows base 55 7=0 ∧
       (Q rows base 56).getD 6 0=13 ∧ (Q rows base 57).getD 5 0=3) ∨
     ((Q rows base 55).getD 6 0=8 ∧ H rows base 55 7=0 ∧
       (Q rows base 56).getD 6 0=17 ∧ (Q rows base 57).getD 5 0=7)) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_tail_profile
      width rows hc base hb hfive hseventeen hfifth
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    p.prior.prior.prior.prior.prior
  have seven : Terminal55SevenSeventh.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    incoming.prior.prior.prior
  have six : Terminal55SevenSixth.ActualProfile rows base m y v z u A B a b e :=
    seven.prior.prior
  refine ⟨?_,p.cut60five_zero,six.zval.symm.trans p.sixth55_nine,
    six.acut.symm.trans p.cut55six_zero,?_⟩
  · simpa only [seven.kval,seven.gamma_cut,p.gcut] using p.ports
  · simpa only [seven.rval,seven.alpha_cut,seven.sval,seven.kval] using p.earlier_seventh

#print axioms caps_phase60_five_fifteen_high_excluded
#print axioms caps_phase57_five_seventeen_fifth_seventeen_tail_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_tail_ports
end W20ScalarT240.Terminal57FiveSeventeenFifthSeventeenTail
