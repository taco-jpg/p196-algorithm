import Lean
import P196.W20ScalarT240.Terminal73TwelvePredecessorAlgebra
import P196.W20ScalarT240.Terminal73TwelveIncomingActual

namespace W20ScalarT240.Terminal73TwelvePredecessor
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196TwelveIncomingTakeValue
private abbrev take_succ_getD := p196LateLowerTakeSucc
private abbrev actual_edge := p196LateLowerEdge
private abbrev actual_cut := p196LateLowerCut

private theorem same_take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (h : q.take n=p.take n) : q.getD i 0=p.getD i 0 :=
  (take_value q (p.take n) n i hi h).trans
    (take_value p (p.take n) n i hi rfl).symm

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (u : Fin 2) (z : Fin 19) (a b c d : Fin 2)
    (w x : Fin 19) (a4 a5 : Fin 2) (v y : Fin 19) (b4 b5 : Fin 2) : Prop where
  prior : Terminal73TwelveIncoming.IncomingProfile width rows base u z a b c d w x a4 a5
  vval : v.val=(Q rows base 71).getD 3 0
  yval : y.val=(Q rows base 71).getD 4 0
  b4cut : b4.val=H rows base 71 4
  b5cut : b5.val=H rows base 71 5
  q71four : (Q rows base 71).take 4=[13,6,4+4*c.val,v.val]
  q71five : (Q rows base 71).take 5=[13,6,4+4*c.val,v.val,y.val]
  image4 : (Q rows base 72).take 4=
    (step 71 [13,6,4+4*c.val,v.val] b4.val).take 4
  image5 : (Q rows base 72).take 5=
    (step 71 [13,6,4+4*c.val,v.val,y.val] b5.val).take 5
  link71three : c.val=(v.val+b4.val)/10
  link71four : b4.val=(y.val+b5.val)/10
  fourth71 : (w.val=4 ∧ v.val=2+10*c.val ∧ b4.val=0) ∨
    (w.val=13 ∧ v.val=6+10*c.val ∧ b4.val=1)
  fifth72 : x.val=(y.val+c.val)%10+(y.val+b5.val)%10

theorem caps_phase73_twelve_predecessor_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 73).take 3=[11,12,12]) :
    ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
      ∃ w x : Fin 19, ∃ a4 a5 : Fin 2, ∃ v y : Fin 19, ∃ b4 b5 : Fin 2,
        IncomingProfile width rows base u z a b c d w x a4 a5 v y b4 b5 := by
  obtain ⟨u,z,a,b,c,d,w,x,a4,a5,prior⟩ :=
    Terminal73TwelveIncoming.caps_phase73_twelve_incoming_profile width rows hc base hb entry
  have hw5 : 5≤width := prior.width5
  have hw4 : 4≤width := by omega
  have ports71 := edge_ports width (base+71) _ _
    (actual_edge width rows hc (base+71) (by omega))
  let v0 := (Q rows base 71).getD 3 0
  have raw71four : (Q rows base 71).take 4=[13,6,4+4*c.val,v0] := by
    calc
      _ = (Q rows base 71).take 3 ++ [v0] :=
        take_succ_getD _ 3 (by rw [ports71.1]; omega)
      _ = [13,6,4+4*c.val,v0] := by rw [prior.prior.literal71]; rfl
  have vb : v0≤18 := ports71.2.2.1 v0
    (List.mem_of_mem_take (by rw [raw71four]; simp))
  let v : Fin 19 := ⟨v0,Nat.lt_succ_of_le vb⟩
  have q71four : (Q rows base 71).take 4=[13,6,4+4*c.val,v.val] := raw71four
  let y0 := (Q rows base 71).getD 4 0
  have raw71five : (Q rows base 71).take 5=[13,6,4+4*c.val,v.val,y0] := by
    calc
      _ = (Q rows base 71).take 4 ++ [y0] :=
        take_succ_getD _ 4 (by rw [ports71.1]; omega)
      _ = [13,6,4+4*c.val,v.val,y0] := by rw [q71four]; rfl
  have yb : y0≤18 := ports71.2.2.1 y0
    (List.mem_of_mem_take (by rw [raw71five]; simp))
  let y : Fin 19 := ⟨y0,Nat.lt_succ_of_le yb⟩
  have q71five : (Q rows base 71).take 5=[13,6,4+4*c.val,v.val,y.val] := raw71five
  obtain ⟨b4,b4cut,out4⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 4 (by decide) hw4 4 (by decide)
  obtain ⟨b5,b5cut,out5⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 5 (by decide) hw5 5 (by decide)
  have image4 : (Q rows base 72).take 4=
      (step 71 [13,6,4+4*c.val,v.val] b4.val).take 4 := by
    simpa only [q71four] using out4
  have image5 : (Q rows base 72).take 5=
      (step 71 [13,6,4+4*c.val,v.val,y.val] b5.val).take 5 := by
    simpa only [q71five] using out5
  have cut3 := actual_cut width rows hc (base+71) (by omega) 3 hw4 _ q71four b4 b4cut
  change H rows base 71 3=(v.val+b4.val)/10 at cut3
  rw [←prior.prior.ccut] at cut3
  have cut4 := actual_cut width rows hc (base+71) (by omega) 4 hw5 _ q71five b5 b5cut
  change H rows base 71 4=(y.val+b5.val)/10 at cut4
  rw [←b4cut] at cut4
  have value4 : w.val=(step 71 [13,6,4+4*c.val,v.val] b4.val).getD 3 0 :=
    prior.wval.trans (same_take_value _ _ 4 3 (by decide) image4)
  have fourth := fourth_inverse c v b4 w.val cut3.symm value4 prior.fourth72
  have selectedV : v.val=2+10*c.val ∨ v.val=6+10*c.val := by
    rcases fourth with low | high
    · exact Or.inl low.2.1
    · exact Or.inr high.2.1
  have value5 : x.val=(step 71 [13,6,4+4*c.val,v.val,y.val] b5.val).getD 4 0 :=
    prior.xval.trans (same_take_value _ _ 5 4 (by decide) image5)
  rw [fifth_formula c v.val y.val b5.val selectedV] at value5
  exact ⟨u,z,a,b,c,d,w,x,a4,a5,v,y,b4,b5,{
    prior := prior
    vval := rfl
    yval := rfl
    b4cut := b4cut
    b5cut := b5cut
    q71four := q71four
    q71five := q71five
    image4 := image4
    image5 := image5
    link71three := cut3
    link71four := cut4
    fourth71 := fourth
    fifth72 := value5 }⟩

structure HighProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : ∃ u : Fin 2, ∃ z : Fin 19, ∃ a b c d : Fin 2,
    ∃ w x : Fin 19, ∃ a4 a5 : Fin 2, ∃ v y : Fin 19, ∃ b4 b5 : Fin 2,
      IncomingProfile width rows base u z a b c d w x a4 a5 v y b4 b5
  fourth72 : (Q rows base 72).getD 3 0=13
  cut71four : H rows base 71 4=1
  fifth73 : (Q rows base 73).getD 4 0=0
  branches :
    ((Q rows base 71).take 5=[13,6,8,16,9] ∧ H rows base 71 5=1 ∧
      (Q rows base 72).getD 4 0=0) ∨
    ((Q rows base 71).take 5=[13,6,8,16,14] ∧ H rows base 71 5=0 ∧
      (Q rows base 72).getD 4 0=9 ∧ H rows base 72 5=1)

theorem caps_phase73_twelve_four_high_predecessor
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry69 : (Q rows base 69).take 3=[12,14,13])
    (entry73 : (Q rows base 73).take 4=[11,12,12,4]) :
    HighProfile width rows base := by
  have triple : (Q rows base 73).take 3=[11,12,12] := by
    simpa only [List.take_take] using congrArg (List.take 3) entry73
  obtain ⟨u,z,a,b,c,d,w,x,a4,a5,v,y,b4,b5,p⟩ :=
    caps_phase73_twelve_predecessor_profile width rows hc base hb triple
  have old := p.prior.prior
  have second := congrArg (fun q : List Nat => q.getD 1 0)
    (old.q69.symm.trans entry69)
  change 10+4*u.val=14 at second
  have third : z.val=13 := old.zval.trans (take_value _ _ 3 2 (by decide) entry69)
  have formula : z.val=1+10*u.val+4*a.val+2*c.val := old.selected.1
  have cOne : c.val=1 := by
    have ab := a.isLt
    have cb := c.isLt
    omega
  have fourthHigh : (w.val=4 ∧ v.val=12 ∧ b4.val=0) ∨
      (w.val=13 ∧ v.val=16 ∧ b4.val=1) := by
    simpa only [cOne] using p.fourth71
  have imageHigh : x.val=(y.val+1)%10+(y.val+b5.val)%10 := by
    simpa only [cOne] using p.fifth72
  have four : (Q rows base 73).getD 3 0=4 :=
    take_value _ _ 4 3 (by decide) entry73
  have incoming := p.prior.four_inverse four
  have target : x.val=0 ∨ (w.val=13 ∧ x.val=9) := by
    rcases incoming with zero | high
    · exact Or.inl zero
    · exact Or.inr ⟨high.1,high.2.1⟩
  have reduced := high_fifth_inverse v.val w.val x.val y b4 b5
    fourthHigh p.link71four imageHigh target
  rcases reduced with ⟨w13,v16,b4one,branches⟩
  have actualBranches :
      ((Q rows base 71).take 5=[13,6,8,16,9] ∧ H rows base 71 5=1 ∧
        (Q rows base 72).getD 4 0=0) ∨
      ((Q rows base 71).take 5=[13,6,8,16,14] ∧ H rows base 71 5=0 ∧
        (Q rows base 72).getD 4 0=9 ∧ H rows base 72 5=1) := by
    rcases branches with low | high
    · left
      refine ⟨?_,p.b5cut.symm.trans low.2.2,p.prior.xval.symm.trans low.1⟩
      simpa only [cOne,v16,low.2.1] using p.q71five
    · have a5one : a5.val=1 := by
        rcases incoming with zero | branch
        · omega
        · exact branch.2.2
      right
      refine ⟨?_,p.b5cut.symm.trans high.2.2,p.prior.xval.symm.trans high.1,
        p.prior.a5cut.symm.trans a5one⟩
      simpa only [cOne,v16,high.2.1] using p.q71five
  exact ⟨⟨u,z,a,b,c,d,w,x,a4,a5,v,y,b4,b5,p⟩,
    p.prior.wval.symm.trans w13,p.b4cut.symm.trans b4one,
    p.prior.outgoing.four_fifth four,actualBranches⟩

#print axioms caps_phase73_twelve_predecessor_profile
#print axioms caps_phase73_twelve_four_high_predecessor
end W20ScalarT240.Terminal73TwelvePredecessor
