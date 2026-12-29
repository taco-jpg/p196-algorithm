import P196.W20ScalarT240.Terminal56SixFifteenEightHighClosedAlgebra
import P196.W20ScalarT240.Terminal56SixFifteenEightHighFutureActual
import P196.W20ScalarT240.Terminal65ThirteenFourFourthActual

namespace W20ScalarT240.Terminal56SixFifteenEightHighClosed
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

private theorem bit_zero (n : Nat) (hn : n≤1) (h : n≠1) : n=0 := by omega
private theorem other_one (B C : Nat) (opposite : B+C=1) (zero : B=0) : C=1 := by omega

private theorem actual_tail
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (x : Fin 19) (a b c : Fin 2)
    (p : Terminal61SixFourSevenFifth.ActualProfile rows base x a b c) :
    ∃ d : Fin 2,
      d.val=highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 5 ∧
      (rows.getD (base+64) []).take 5=row64 x a b c ∧
      (rows.getD (base+65) []).take 4=row65 x a b c d := by
  have hw5 := caps_width_five width rows hc
  obtain ⟨c0,ccut,out63⟩ := actual_forward width rows hc base hb
    63 (by decide) 5 (by decide) hw5 5 (by decide)
  have hc0 : c0=c := Fin.ext (ccut.trans p.ccut.symm)
  have q64 : (rows.getD (base+64) []).take 5=row64 x a b c := by
    change (rows.getD (base+64) []).take 5=
      (step 63 ((rows.getD (base+63) []).take 5) c0.val).take 5 at out63
    simpa only [p.q63,hc0,row64] using out63
  obtain ⟨d,dcut,out64⟩ := actual_forward width rows hc base hb
    64 (by decide) 5 (by decide) hw5 4 (by decide)
  have q65 : (rows.getD (base+65) []).take 4=row65 x a b c d := by
    change (rows.getD (base+65) []).take 4=
      (step 64 ((rows.getD (base+64) []).take 5) d.val).take 4 at out64
    simpa only [q64,row65] using out64
  exact ⟨d,dcut,q64,q65⟩

/-- The actual61 small-fifth return contradicts the independent actual65
fourth-zero supplier after two SAME-row edges with distinct suffixes. -/
theorem caps_phase61_six_four_seven_small_fifth_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h61 : (rows.getD (base+61) []).take 4=[7,6,4,7])
    (hsmall : (rows.getD (base+61) []).getD 4 0=11 ∨
      (rows.getD (base+61) []).getD 4 0=12) : False := by
  obtain ⟨x,a,b,c,p⟩ := Terminal61SixFourSevenFifth.caps_phase61_six_four_seven_fifth_profile
    width rows hc base hb h61
  have small : x.val=11 ∨ x.val=12 := by rw [p.xval]; exact hsmall
  obtain ⟨d,dcut,q64,q65⟩ := actual_tail width rows hc base hb x a b c p
  have scalar := certificate x a b c d small p.link61 p.link63
  have entry65 : (rows.getD (base+65) []).take 3=[5,13,4] := by
    calc
      _ = ((rows.getD (base+65) []).take 4).take 3 := by
        simp only [List.take_take,Nat.min_eq_left (by decide : 3≤4)]
      _ = (row65 x a b c d).take 3 := congrArg (List.take 3) q65
      _ = [5,13,4] := scalar.1
  have value65 : (rows.getD (base+65) []).getD 3 0=(row65 x a b c d).getD 3 0 :=
    take_value _ (row65 x a b c d) 4 3 (by decide) q65
  have lower : 1≤(rows.getD (base+65) []).getD 3 0 := by
    rw [value65]
    exact scalar.2
  have zero := Terminal65ThirteenFourFourth.caps_phase65_thirteen_four_fourth_zero
    width rows hc base hb entry65
  have impossible : 1≤0 := by simpa only [zero] using lower
  exact (by decide : ¬ ((1 : Nat)≤0)) impossible

theorem caps_phase56_six_fifteen_eight_high_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8)
    (hhigh : highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=1) : False := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,d,p⟩ :=
    Terminal56SixFifteenEightHighFuture.caps_phase56_six_fifteen_eight_high_profile
      width rows hc base hb h56 h15 h8 hhigh
  have h61 : (rows.getD (base+61) []).take 4=[7,6,4,7] := by
    simpa only [p.high] using p.prior.q61
  have value61 : (rows.getD (base+61) []).getD 4 0=
      (Terminal56SixFifteenEightHighFuture.row61 t a b c d).getD 4 0 :=
    take_value _ (Terminal56SixFifteenEightHighFuture.row61 t a b c d) 5 4 (by decide) p.q61
  have small := selected_small _ _ _ _ _ p.selected
  have actual_small : (rows.getD (base+61) []).getD 4 0=11 ∨
      (rows.getD (base+61) []).getD 4 0=12 := by
    rw [value61]
    exact small
  exact caps_phase61_six_four_seven_small_fifth_excluded width rows hc base hb h61 actual_small

structure LowProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2)
    (r s t u w : Fin 19) (alpha beta a b c : Fin 2) : Prop where
  prior : Terminal56SixFifteenEightSeventh.ActualProfile
    width rows base i y z g A B C D v f r s t u w alpha beta a b c
  zero58 : B.val=0
  one59 : C.val=1
  q61 : (rows.getD (base+61) []).take 4=[7,6,4,6]
  cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=0
  values : t.val∈[9,10,11,12,13,14]
  fourteen : t.val=14 → a.val=0 ∧ b.val=0 ∧ c.val=1

/-- No extra width or carry premise is added. The complete corrected
original profile remains in LowProfile.prior. -/
theorem caps_phase56_six_fifteen_eight_low_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
    ∃ r s t u w : Fin 19, ∃ alpha beta a b c : Fin 2,
      LowProfile width rows base i y z g A B C D v f r s t u w alpha beta a b c := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩ :=
    Terminal56SixFifteenEightSeventh.caps_phase56_six_fifteen_eight_seventh_profile
      width rows hc base hb h56 h15 h8
  have zero : B.val=0 := bit_zero B.val (Nat.le_of_lt_succ B.isLt) (by
    intro one
    exact caps_phase56_six_fifteen_eight_high_excluded width rows hc base hb h56 h15 h8
      (p.prior.prior.prior.later.bcut.symm.trans one))
  have one : C.val=1 := other_one B.val C.val p.opposite zero
  have values := low_values _ _ _ _ _ _ p.late zero
  exact ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,{
    prior := p
    zero58 := zero
    one59 := one
    q61 := by simpa only [zero,Nat.add_zero] using p.q61
    cut64 := p.cut64.trans zero
    values := values.1
    fourteen := values.2 }⟩

theorem caps_phase56_six_fifteen_eight_low_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5=0 ∧
    highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 ∧
    (rows.getD (base+61) []).take 4=[7,6,4,6] ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=0 ∧
    (rows.getD (base+57) []).getD 5 0∈[9,10,11,12,13,14] := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩ :=
    caps_phase56_six_fifteen_eight_low_profile width rows hc base hb h56 h15 h8
  exact ⟨p.prior.prior.prior.prior.later.bcut.symm.trans p.zero58,
    p.prior.prior.prior.prior.later.ccut.symm.trans p.one59,p.q61,p.cut64,
    by simpa only [p.prior.tval] using p.values⟩

#print axioms caps_phase61_six_four_seven_small_fifth_excluded
#print axioms caps_phase56_six_fifteen_eight_high_excluded
#print axioms caps_phase56_six_fifteen_eight_low_profile
#print axioms caps_phase56_six_fifteen_eight_low_return
end W20ScalarT240.Terminal56SixFifteenEightHighClosed
