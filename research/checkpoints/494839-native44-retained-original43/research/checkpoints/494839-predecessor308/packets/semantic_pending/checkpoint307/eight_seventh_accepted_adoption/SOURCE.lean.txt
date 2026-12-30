import P196.W20ScalarT240.Terminal56SixFifteenEightSeventhAlgebra
import P196.W20ScalarT240.Terminal56SixFifteenWidthEightActual
import P196.W20ScalarT240.Terminal57SevenFourthRefined
import P196.W20ScalarT240.Terminal57SevenFourteenHighCutsActual

namespace W20ScalarT240.Terminal56SixFifteenEightSeventh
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

private theorem actual_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (t : Nat) (ht : t<240) (n : Nat) (hw : n+1≤width)
    (p : List Nat) (hp : (rows.getD t []).take (n+1)=p)
    (a : Fin 2) (ha : a.val=highCarryAt (rows.getD t []) (scalarCarry t) (n+1)) :
    highCarryAt (rows.getD t []) (scalarCarry t) n=(p.getD n 0+a.val)/10 := by
  have ports := edge_ports width t _ _ (actual_edge width rows hc t ht)
  have hi : n<(rows.getD t []).length := by
    rw [ports.1]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hw
  calc
    highCarryAt (rows.getD t []) (scalarCarry t) n =
        ((rows.getD t []).getD n 0+
          highCarryAt (rows.getD t []) (scalarCarry t) (n+1))/10 :=
      highCarryAt_eq _ _ n hi
    _ = (p.getD n 0+a.val)/10 := by
      rw [take_value _ _ (n+1) n (Nat.lt_succ_self n) hp,←ha]


private theorem mod_sum_bound (x y : Nat) : x%10+y%10≤18 := by omega

private theorem opposite_bits (b c : Nat) (hb : b≤1) (hc : c≤1)
    (nozero : ¬(b=0 ∧ c=0)) (noone : ¬(b=1 ∧ c=1)) : b+c=1 := by
  omega

private theorem combined_values (b c : Nat) (h : b+c=1) :
    11+2*b+c=12+b ∧ 5+2*b+c=6+b := by omega

private theorem late_cut (b h : Nat) (hb : b≤1)
    (p : (6+b,h)∈[(6,0),(7,1),(8,1)]) : h=b := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at p
  omega

/-- All new suffixes belong to the retained actual rows. The complete old
incoming, width8, fifth57 and fourth61 profiles remain in prior. -/
structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2)
    (r s t u w : Fin 19) (alpha beta a b c : Fin 2) : Prop where
  prior : Terminal56SixFifteenWidthEight.ActualProfile
    width rows base i y z g A B C D v f
  seed : v.val=14 ∧ f.val=0
  source_eight : y.val=8
  fifth57_fourteen : z.val=14
  rval : r.val=(rows.getD (base+55) []).getD 6 0
  sval : s.val=(rows.getD (base+56) []).getD 6 0
  tval : t.val=(rows.getD (base+57) []).getD 5 0
  uval : u.val=(rows.getD (base+58) []).getD 5 0
  wval : w.val=(rows.getD (base+59) []).getD 5 0
  alpha_cut : alpha.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7
  beta_cut : beta.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7
  a_cut : a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6
  b_cut : b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6
  c_cut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6
  q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,7,14,r.val]
  q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,15,8,s.val]
  q57 : (rows.getD (base+57) []).take 6=[8,9,7,7,14,t.val]
  q58 : (rows.getD (base+58) []).take 6=[16,18,14,15,9,u.val]
  q59 : (rows.getD (base+59) []).take 6=[15,16,14,11,5+B.val,w.val]
  q60 : (rows.getD (base+60) []).take 5=[11,14,10,3,12+B.val]
  q61 : (rows.getD (base+61) []).take 4=[7,6,4,6+B.val]
  s_eq : s.val=seventh56 r.val alpha.val
  t_eq : t.val=sixth57 s.val beta.val
  u_eq : u.val=sixth58 t.val a.val
  w_eq : w.val=sixth59 u.val b.val
  cut55 : (r.val+alpha.val)/10=0
  cut56 : (s.val+beta.val)/10=g.val
  cut57 : (t.val+a.val)/10=1
  cut58 : (u.val+b.val)/10=B.val
  cut59 : (w.val+c.val)/10=C.val
  opposite : B.val+C.val=1
  source : SourcePairs r.val alpha.val g.val t.val
  late : LateProfile t.val a.val b.val c.val B.val C.val
  cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=B.val

private structure EarlyProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (i : Fin 2) (y z : Fin 19) (g A B C D : Fin 2) (v : Fin 19) (f : Fin 2) : Prop where
  prior : Terminal56SixFifteenWidthEight.ActualProfile
    width rows base i y z g A B C D v f
  seed : v.val=14 ∧ f.val=0
  source_eight : y.val=8
  fifth57_fourteen : z.val=14
  q55six : (rows.getD (base+55) []).take 6=[7,6,3,5,7,14]
  cut55zero : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0
  cut57one : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1
  opposite : B.val+C.val=1
  q60 : (rows.getD (base+60) []).take 5=[11,14,10,3,12+B.val]
  q61 : (rows.getD (base+61) []).take 4=[7,6,4,6+B.val]
  cut64 : highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=B.val

private theorem caps_early_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
      EarlyProfile width rows base i y z g A B C D v f := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,widthp⟩ :=
    Terminal56SixFifteenWidthEight.caps_phase56_six_fifteen_width_profile
      width rows hc base hb h56 h15
  let p := widthp.prior
  have image : ((step 55 [7,6,3,5,7,v.val] f.val).take 6).getD 5 0=8 :=
    (take_value (rows.getD (base+56) [])
      ((step 55 [7,6,3,5,7,v.val] f.val).take 6) 6 5 (by decide) p.q56).symm.trans h8
  have seed := eight_inverse v f p.link55 image
  have y8 : y.val=8 := p.prior.yval.trans h8
  have early := Terminal56SixSixth.profile_eight _ _ _ _ p.prior.scalar y8
  have five57 : (rows.getD (base+57) []).take 5=[8,9,7,7,14] :=
    p.prior.q57.trans early.2
  have cut57one : highCarryAt (rows.getD (base+57) [])
      (scalarCarry (base+57)) 5=1 := p.prior.later.acut.symm.trans early.1
  have z14 : z.val=14 := p.prior.later.zval.trans
    (take_value _ [8,9,7,7,14] 5 4 (by decide) five57)
  have oldrows := fourteen_rows _ _ _ _ _ _ _ _ p.prior.later.scalar z14
  have old58 : (rows.getD (base+58) []).take 5=[16,18,14,15,9] :=
    p.prior.later.q58.trans oldrows.2.1
  have nozero : ¬(B.val=0 ∧ C.val=0) := by
    intro both
    exact Terminal57SevenFourthFifth.caps_phase58_fifteen_nine_zero_excluded
      width rows hc base hb old58
      (p.prior.later.bcut.symm.trans both.1) (p.prior.later.ccut.symm.trans both.2)
  have noone : ¬(B.val=1 ∧ C.val=1) := by
    intro both
    exact Terminal57SevenFourteenHighCuts.caps_phase57_seven_fourteen_high_cuts_excluded
      width rows hc base hb five57
      (p.prior.later.bcut.symm.trans both.1) (p.prior.later.ccut.symm.trans both.2)
  have opposite : B.val+C.val=1 := opposite_bits _ _
    (Nat.le_of_lt_succ B.isLt) (Nat.le_of_lt_succ C.isLt) nozero noone
  have six55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,14] := by
    simpa only [seed.1] using p.q55
  have arithmetic := combined_values B.val C.val opposite
  have q60 : (rows.getD (base+60) []).take 5=[11,14,10,3,12+B.val] := by
    have old := p.prior.later.q60.trans oldrows.2.2.2.1
    simpa only [arithmetic.1] using old
  have q61 : (rows.getD (base+61) []).take 4=[7,6,4,6+B.val] := by
    have old := p.prior.later.q61.trans oldrows.2.2.2.2
    simpa only [arithmetic.2] using old
  have entry57 : (rows.getD (base+57) []).take 4=[8,9,7,7] := by
    have cropped := congrArg (List.take 4) five57
    simpa only [List.take_take] using cropped
  have pairs := Terminal57SevenFourthFifth.caps_phase57_seven_fourth_late_pairs
    width rows hc base hb entry57
  have value61 := take_value _ [7,6,4,6+B.val] 4 3 (by decide) q61
  rw [value61] at pairs
  have cut64 := late_cut B.val _ (Nat.le_of_lt_succ B.isLt) pairs
  exact ⟨i,y,z,g,A,B,C,D,v,f,{
    prior := widthp
    seed := seed
    source_eight := y8
    fifth57_fourteen := z14
    q55six := six55
    cut55zero := p.fcut.symm.trans seed.2
    cut57one := cut57one
    opposite := opposite
    q60 := q60
    q61 := q61
    cut64 := cut64 }⟩

private theorem caps_transport55
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (six55 : (rows.getD (base+55) []).take 6=[7,6,3,5,7,14])
    (zero55 : highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 6=0) :
    ∃ r s : Fin 19, ∃ alpha : Fin 2,
      r.val=(rows.getD (base+55) []).getD 6 0 ∧
      s.val=(rows.getD (base+56) []).getD 6 0 ∧
      alpha.val=highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7 ∧
      (rows.getD (base+55) []).take 7=[7,6,3,5,7,14,r.val] ∧
      (rows.getD (base+56) []).take 7=[14,12,6,10,15,8,s.val] ∧
      s.val=seventh56 r.val alpha.val ∧ (r.val+alpha.val)/10=0 := by
  have ports55 := edge_ports width (base+55) _ _
    (actual_edge width rows hc _ (phase_lt base 55 hb (by decide)))
  let rv := (rows.getD (base+55) []).getD 6 0
  have q55raw : (rows.getD (base+55) []).take 7=[7,6,3,5,7,14,rv] := by
    calc
      _ = (rows.getD (base+55) []).take 6 ++ [rv] :=
        take_succ_getD _ 6 (by rw [ports55.1]; exact Nat.lt_of_lt_of_le (by decide) hw7)
      _ = [7,6,3,5,7,14,rv] := congrArg (fun q : List Nat => q ++ [rv]) six55
  have rb : rv≤18 := ports55.2.2.1 rv
    (List.mem_of_mem_take (by rw [q55raw]; simp))
  let r : Fin 19 := ⟨rv,Nat.lt_succ_of_le rb⟩
  have q55 : (rows.getD (base+55) []).take 7=[7,6,3,5,7,14,r.val] := q55raw
  obtain ⟨alpha,alpha_cut,out55⟩ := actual_forward width rows hc base hb
    55 (by decide) 7 (by decide) hw7 7 (by decide)
  have cut55 : (r.val+alpha.val)/10=0 :=
    (actual_cut width rows hc (base+55) (phase_lt base 55 hb (by decide))
      6 hw7 _ q55 alpha alpha_cut).symm.trans zero55
  change (rows.getD (base+56) []).take 7=
    (step 55 ((rows.getD (base+55) []).take 7) alpha.val).take 7 at out55
  rw [q55] at out55
  let s : Fin 19 := ⟨seventh56 r.val alpha.val,
    Nat.lt_succ_of_le (mod_sum_bound (r.val+1) (r.val+alpha.val))⟩
  have q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,15,8,s.val] :=
    out55.trans (row56_literal r alpha cut55)
  have sval : s.val=(rows.getD (base+56) []).getD 6 0 :=
    (take_value _ [14,12,6,10,15,8,s.val] 7 6 (by decide) q56).symm
  exact ⟨r,s,alpha,rfl,sval,alpha_cut,q55,q56,rfl,cut55⟩

private theorem caps_transport56
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (s : Fin 19) (g : Fin 2)
    (q56 : (rows.getD (base+56) []).take 7=[14,12,6,10,15,8,s.val])
    (gcut : g.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 6) :
    ∃ t : Fin 19, ∃ beta : Fin 2,
      t.val=(rows.getD (base+57) []).getD 5 0 ∧
      beta.val=highCarryAt (rows.getD (base+56) []) (scalarCarry (base+56)) 7 ∧
      (rows.getD (base+57) []).take 6=[8,9,7,7,14,t.val] ∧
      t.val=sixth57 s.val beta.val ∧ (s.val+beta.val)/10=g.val := by
  obtain ⟨beta,beta_cut,out56⟩ := actual_forward width rows hc base hb
    56 (by decide) 7 (by decide) hw7 6 (by decide)
  have cut56 : (s.val+beta.val)/10=g.val :=
    (actual_cut width rows hc (base+56) (phase_lt base 56 hb (by decide))
      6 hw7 _ q56 beta beta_cut).symm.trans gcut.symm
  change (rows.getD (base+57) []).take 6=
    (step 56 ((rows.getD (base+56) []).take 7) beta.val).take 6 at out56
  rw [q56] at out56
  let t : Fin 19 := ⟨sixth57 s.val beta.val,
    Nat.lt_succ_of_le (mod_sum_bound s.val (8+(s.val+beta.val)/10))⟩
  have q57 : (rows.getD (base+57) []).take 6=[8,9,7,7,14,t.val] :=
    out56.trans (row57_literal s beta)
  have tval : t.val=(rows.getD (base+57) []).getD 5 0 :=
    (take_value _ [8,9,7,7,14,t.val] 6 5 (by decide) q57).symm
  exact ⟨t,beta,tval,beta_cut,q57,rfl,cut56⟩

private theorem caps_transport57
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (t : Fin 19)
    (q57 : (rows.getD (base+57) []).take 6=[8,9,7,7,14,t.val])
    (one57 : highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 5=1) :
    ∃ u : Fin 19, ∃ a : Fin 2,
      u.val=(rows.getD (base+58) []).getD 5 0 ∧
      a.val=highCarryAt (rows.getD (base+57) []) (scalarCarry (base+57)) 6 ∧
      (rows.getD (base+58) []).take 6=[16,18,14,15,9,u.val] ∧
      u.val=sixth58 t.val a.val ∧ (t.val+a.val)/10=1 := by
  obtain ⟨a,a_cut,out57⟩ := actual_forward width rows hc base hb
    57 (by decide) 6 (by decide) hw6 6 (by decide)
  have cut57 : (t.val+a.val)/10=1 :=
    (actual_cut width rows hc (base+57) (phase_lt base 57 hb (by decide))
      5 hw6 _ q57 a a_cut).symm.trans one57
  change (rows.getD (base+58) []).take 6=
    (step 57 ((rows.getD (base+57) []).take 6) a.val).take 6 at out57
  rw [q57] at out57
  let u : Fin 19 := ⟨sixth58 t.val a.val,
    Nat.lt_succ_of_le (mod_sum_bound (t.val+1) (t.val+a.val))⟩
  have q58 : (rows.getD (base+58) []).take 6=[16,18,14,15,9,u.val] :=
    out57.trans (row58_literal t a cut57)
  have uval : u.val=(rows.getD (base+58) []).getD 5 0 :=
    (take_value _ [16,18,14,15,9,u.val] 6 5 (by decide) q58).symm
  exact ⟨u,a,uval,a_cut,q58,rfl,cut57⟩

private theorem caps_transport58
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (u : Fin 19) (B : Fin 2)
    (q58 : (rows.getD (base+58) []).take 6=[16,18,14,15,9,u.val])
    (Bcut : B.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5) :
    ∃ w : Fin 19, ∃ b : Fin 2,
      w.val=(rows.getD (base+59) []).getD 5 0 ∧
      b.val=highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 6 ∧
      (rows.getD (base+59) []).take 6=[15,16,14,11,5+B.val,w.val] ∧
      w.val=sixth59 u.val b.val ∧ (u.val+b.val)/10=B.val := by
  obtain ⟨b,b_cut,out58⟩ := actual_forward width rows hc base hb
    58 (by decide) 6 (by decide) hw6 6 (by decide)
  have cut58 : (u.val+b.val)/10=B.val :=
    (actual_cut width rows hc (base+58) (phase_lt base 58 hb (by decide))
      5 hw6 _ q58 b b_cut).symm.trans Bcut.symm
  change (rows.getD (base+59) []).take 6=
    (step 58 ((rows.getD (base+58) []).take 6) b.val).take 6 at out58
  rw [q58] at out58
  let w : Fin 19 := ⟨sixth59 u.val b.val,
    Nat.lt_succ_of_le (mod_sum_bound (u.val+1) (9+(u.val+b.val)/10))⟩
  have q59raw : (rows.getD (base+59) []).take 6=
      [15,16,14,11,5+(u.val+b.val)/10,w.val] := out58.trans (row59_literal u b)
  have q59 : (rows.getD (base+59) []).take 6=[15,16,14,11,5+B.val,w.val] := by
    simpa only [cut58] using q59raw
  have wval : w.val=(rows.getD (base+59) []).getD 5 0 :=
    (take_value _ [15,16,14,11,5+B.val,w.val] 6 5 (by decide) q59).symm
  exact ⟨w,b,wval,b_cut,q59,rfl,cut58⟩

private theorem caps_transport59_cut
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (w : Fin 19) (B C : Fin 2)
    (q59 : (rows.getD (base+59) []).take 6=[15,16,14,11,5+B.val,w.val])
    (Ccut : C.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5) :
    ∃ c : Fin 2,
      c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6 ∧
      (w.val+c.val)/10=C.val := by
  have ports59 := edge_ports width (base+59) _ _
    (actual_edge width rows hc (base+59) (phase_lt base 59 hb (by decide)))
  let c : Fin 2 :=
    ⟨highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6,
      Nat.lt_succ_of_le (ports59.2.2.2.2.1 6)⟩
  have c_cut : c.val=highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 6 := rfl
  have cut59 : (w.val+c.val)/10=C.val :=
    (actual_cut width rows hc (base+59) (phase_lt base 59 hb (by decide))
      5 hw6 _ q59 c c_cut).symm.trans Ccut.symm
  exact ⟨c,c_cut,cut59⟩


theorem caps_phase56_six_fifteen_eight_seventh_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    ∃ i : Fin 2, ∃ y z : Fin 19, ∃ g A B C D : Fin 2, ∃ v : Fin 19, ∃ f : Fin 2,
      ∃ r s t u w : Fin 19, ∃ alpha beta a b c : Fin 2,
      ActualProfile width rows base i y z g A B C D v f r s t u w alpha beta a b c := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,early⟩ :=
    caps_early_profile width rows hc base hb h56 h15 h8
  have hw7 : 7≤width := Nat.le_trans (by decide : 7≤8) early.prior.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw7
  obtain ⟨r,s,alpha,rval,sval,alpha_cut,q55,q56,s_eq,cut55⟩ :=
    caps_transport55 width rows hc base hb hw7 early.q55six early.cut55zero
  obtain ⟨t,beta,tval,beta_cut,q57,t_eq,cut56⟩ :=
    caps_transport56 width rows hc base hb hw7 s g q56 early.prior.prior.prior.gcut
  obtain ⟨u,a,uval,a_cut,q58,u_eq,cut57⟩ :=
    caps_transport57 width rows hc base hb hw6 t q57 early.cut57one
  obtain ⟨w,b,wval,b_cut,q59,w_eq,cut58⟩ :=
    caps_transport58 width rows hc base hb hw6 u B q58 early.prior.prior.prior.later.bcut
  obtain ⟨c,c_cut,cut59⟩ :=
    caps_transport59_cut width rows hc base hb hw6 w B C q59 early.prior.prior.prior.later.ccut
  have scalarOpposite : (sixth58 t.val a.val+b.val)/10+
      (sixth59 (sixth58 t.val a.val) b.val+c.val)/10=1 := by
    simpa only [←u_eq,←w_eq,cut58,cut59] using early.opposite
  have lateRaw := late_certificate t a b c cut57 scalarOpposite
  have late : LateProfile t.val a.val b.val c.val B.val C.val := by
    simpa only [←u_eq,←w_eq,cut58,cut59] using lateRaw
  have values := late_values _ _ _ _ _ _ late
  have scalarValues : sixth57 (seventh56 r.val alpha.val) beta.val∈
      [9,10,11,12,13,14,15,16,17,18] := by
    simpa only [←s_eq,←t_eq] using values
  have sourceRaw := source_certificate r alpha beta cut55 scalarValues
  have source : SourcePairs r.val alpha.val g.val t.val := by
    simpa only [←s_eq,←t_eq,cut56] using sourceRaw
  exact ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,{
    prior := early.prior
    seed := early.seed
    source_eight := early.source_eight
    fifth57_fourteen := early.fifth57_fourteen
    rval := rval
    sval := sval
    tval := tval
    uval := uval
    wval := wval
    alpha_cut := alpha_cut
    beta_cut := beta_cut
    a_cut := a_cut
    b_cut := b_cut
    c_cut := c_cut
    q55 := q55
    q56 := q56
    q57 := q57
    q58 := q58
    q59 := q59
    q60 := early.q60
    q61 := early.q61
    s_eq := s_eq
    t_eq := t_eq
    u_eq := u_eq
    w_eq := w_eq
    cut55 := cut55
    cut56 := cut56
    cut57 := cut57
    cut58 := cut58
    cut59 := cut59
    opposite := early.opposite
    source := source
    late := late
    cut64 := early.cut64 }⟩

theorem caps_phase56_six_fifteen_eight_seventh_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    ((rows.getD (base+55) []).getD 6 0∈[0,1,2,3,4,5,6,7,8,9] ∧
      ((rows.getD (base+55) []).getD 6 0=9 →
        highCarryAt (rows.getD (base+55) []) (scalarCarry (base+55)) 7=0)) ∧
    (rows.getD (base+57) []).getD 5 0∈[9,10,11,12,13,14,15,16,17,18] := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩ :=
    caps_phase56_six_fifteen_eight_seventh_profile width rows hc base hb h56 h15 h8
  have source := source_cover _ _ _ _ p.source
  have late := late_values _ _ _ _ _ _ p.late
  rw [p.rval,p.alpha_cut] at source
  rw [p.tval] at late
  exact ⟨source,late⟩

theorem caps_phase56_six_fifteen_eight_late_return
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (h56 : (rows.getD (base+56) []).take 3=[14,12,6])
    (h15 : (rows.getD (base+56) []).getD 4 0=15)
    (h8 : (rows.getD (base+56) []).getD 5 0=8) :
    (rows.getD (base+61) []).take 4=[7,6,4,
      6+highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5] ∧
    highCarryAt (rows.getD (base+64) []) (scalarCarry (base+64)) 3=
      highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5 ∧
    highCarryAt (rows.getD (base+58) []) (scalarCarry (base+58)) 5+
      highCarryAt (rows.getD (base+59) []) (scalarCarry (base+59)) 5=1 := by
  obtain ⟨i,y,z,g,A,B,C,D,v,f,r,s,t,u,w,alpha,beta,a,b,c,p⟩ :=
    caps_phase56_six_fifteen_eight_seventh_profile width rows hc base hb h56 h15 h8
  have q61 := p.q61
  have cut64 := p.cut64
  have opposite := p.opposite
  rw [p.prior.prior.prior.later.bcut] at q61 cut64 opposite
  rw [p.prior.prior.prior.later.ccut] at opposite
  exact ⟨q61,cut64,opposite⟩

#print axioms caps_phase56_six_fifteen_eight_seventh_profile
#print axioms caps_phase56_six_fifteen_eight_seventh_values
#print axioms caps_phase56_six_fifteen_eight_late_return
end W20ScalarT240.Terminal56SixFifteenEightSeventh
