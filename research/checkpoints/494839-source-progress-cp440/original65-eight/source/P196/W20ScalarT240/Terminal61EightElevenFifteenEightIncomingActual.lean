import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal61EightElevenFifteenEightIncomingAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenSevenRefinedActual
import P196.W20ScalarT240.Terminal69FourteenThirteenNineNextActual
import P196.W20ScalarT240.ShiftedColumnDualTrap

namespace W20ScalarT240.Terminal61EightElevenFifteenEightIncoming
open ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev actual_edge := p196ThirteenSevenLateEdge
private abbrev take_value := p196ThirteenSevenLateValue
private abbrev take_succ_getD := p196ThirteenSevenLateTakeSucc
private abbrev actual_cut := p196ThirteenSevenLateCut

theorem caps_phase62_nine_zero_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry62 : (Q rows base 62).take 5=[15,17,3,12,9])
    (cut62 : H rows base 62 5=0) (cut63 : H rows base 63 5=0) : False := by
  have hw5 := caps_width_five width rows hc
  have before : base+62-1=base+61 := by omega
  have next61 : (base+61+1)%240=base+62 := by omega
  have next62 : (base+62+1)%240=base+63 := by omega
  have edge61 := actual_edge width rows hc (base+61) (by omega)
  have edge62 := actual_edge width rows hc (base+62) (by omega)
  rw [next61] at edge61
  rw [next62] at edge62
  have ports62 := edge_ports width (base+62) _ _ edge62
  have lowBound : leftLow (base+62) (cut (base+62))≤1 := by
    simpa only [lowCarryAt_zero] using ports62.2.2.2.1 0
  have low62 : lowCarryAt (Q rows base 62)
      (leftLow (base+62) (cut (base+62))) 5=1 := by
    change (norm ((Q rows base 62).take 5)
      (leftLow (base+62) (cut (base+62)))).2=1
    rw [entry62]
    exact low62_five _ lowBound
  have index4 : 4<(Q rows base 62).length := by rw [ports62.1]; omega
  have value4 : (Q rows base 62).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) entry62
  have previous : highDigitAt (Q rows base 62) (scalarCarry (base+62)) (5-1)=9 := by
    change highDigitAt (Q rows base 62) (scalarCarry (base+62)) 4=9
    rw [highDigitAt_eq _ _ 4 index4,value4]
    change (9+H rows base 62 5)%10=9
    rw [cut62]
  have edgeA : edgeB width (base+62-1) (Q rows base 61) (Q rows base 62)=true := by
    simpa only [before] using edge61
  have clockA : clock (base+62-1)=0 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceA : advance (base+62-1)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have clockB : clock (base+62)=1 := by
    rcases hb with rfl | rfl | rfl <;> rfl
  have advanceB : advance (base+62)≠1 := by
    rcases hb with rfl | rfl | rfl <;> decide
  have target : highCarryAt (Q rows base 63)
      (scalarCarry ((base+62+1)%240)) 5=0 := by
    simpa only [next62] using cut63
  exact ShiftedColumnDualTrap.shifted_no_dual_trap width (base+62)
    (Q rows base 61) (Q rows base 62) (Q rows base 63)
    edgeA edge62 clockA advanceA clockB advanceB 5 (by decide)
    hw5 low62 cut62 target previous

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z r t u : Nat) (k62 k63 k64 : Fin 2) : Prop where
  prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base
  root61 : ∃ x : Fin 19, ∃ a b c d e : Fin 2,
    Terminal61EightElevenFifteenRefined.ActualProfile width rows base x a b c d e
  width_six : 6≤width
  source61 : ((Q rows base 61).getD 4 0=11 ∧ H rows base 61 5=0) ∨
    ((Q rows base 61).getD 4 0=15 ∧ H rows base 61 5=1)
  source62 : z=3 ∨ z=12
  rval : r=(Q rows base 62).getD 5 0
  tval : t=(Q rows base 63).getD 5 0
  uval : u=(Q rows base 64).getD 5 0
  k62cut : k62.val=H rows base 62 6
  k63cut : k63.val=H rows base 63 6
  k64cut : k64.val=H rows base 64 6
  q62 : (Q rows base 62).take 6=[15,17,3,12,z,r]
  q63 : (Q rows base 63).take 6=[7,14,11,6,6,t]
  q64 : (Q rows base 64).take 6=[15,9,3,13,13,u]
  image63 : (Q rows base 63).take 6=(step 62 [15,17,3,12,z,r] k62.val).take 6
  image64 : (Q rows base 64).take 6=(step 63 [7,14,11,6,6,t] k63.val).take 6
  image65 : (Q rows base 65).take 5=(step 64 [15,9,3,13,13,u] k64.val).take 5
  cut63_five : H rows base 63 5=1
  cut65_four : H rows base 65 4=0
  cut63_link : (t+k63.val)/10=1
  cut64_link : H rows base 64 5=(u+k64.val)/10
  source63_upper : t≤13
  source64_upper : u≤9
  fifth65_lower : 3≤(Q rows base 65).getD 4 0
  fifth65_upper : (Q rows base 65).getD 4 0≤9

theorem profile_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base)
    (entry : (Q rows base 65).take 4=[5,13,7,8]) :
    ∃ z r t u : Nat, ∃ k62 k63 k64 : Fin 2,
      IncomingProfile width rows base z r t u k62 k63 k64 := by
  obtain ⟨x61,A61,B62,C63,D64,E65,original⟩ := prior.prior.prior
  have hw6 := original.prior.width_six
  have model65 : Terminal61EightElevenFifteen.row65 x61.val A61 B62 C63 D64=
      [5,13,7,8] := original.prior.q65.symm.trans entry
  have good : GoodSource x61.val A61 B62 C63 := by
    rcases source_ports x61.val A61 B62 C63 D64 E65 original.prior.selected model65
      with good | bad
    · exact good
    · rcases bad with ⟨bzero,czero,q62bad⟩
      exact False.elim (caps_phase62_nine_zero_excluded width rows hc base hb
        (original.prior.q62.trans q62bad)
        (original.prior.bcut.symm.trans bzero)
        (original.prior.ccut.symm.trans czero))
  rcases good with ⟨which,cOne,q62case,q63fixed,q64fixed⟩
  have source61 : ((Q rows base 61).getD 4 0=11 ∧ H rows base 61 5=0) ∨
      ((Q rows base 61).getD 4 0=15 ∧ H rows base 61 5=1) := by
    rcases which with ⟨xEleven,aZero⟩ | ⟨xFifteen,aOne⟩
    · exact Or.inl ⟨original.prior.xval.symm.trans xEleven,
        original.prior.acut.symm.trans aZero⟩
    · exact Or.inr ⟨original.prior.xval.symm.trans xFifteen,
        original.prior.acut.symm.trans aOne⟩
  have source62 : ∃ z : Nat, (z=3 ∨ z=12) ∧
      (Q rows base 62).take 5=[15,17,3,12,z] := by
    rcases q62case with three | twelve
    · exact ⟨3,Or.inl rfl,original.prior.q62.trans three⟩
    · exact ⟨12,Or.inr rfl,original.prior.q62.trans twelve⟩
  obtain ⟨z,zcase,q62five⟩ := source62
  have q63five : (Q rows base 63).take 5=[7,14,11,6,6] :=
    original.prior.q63.trans q63fixed
  have q64five : (Q rows base 64).take 5=[15,9,3,13,13] :=
    original.prior.q64.trans q64fixed
  have cut63five : H rows base 63 5=1 := original.prior.ccut.symm.trans cOne
  have cut65four : H rows base 65 4=0 := by
    rcases prior.selected.1 with three | eight
    · have impossible := entry.symm.trans three.1
      simp at impossible
    · exact eight.2
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc (base+62) (by omega))
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc (base+63) (by omega))
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc (base+64) (by omega))
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  let r := (Q rows base 62).getD 5 0
  let t := (Q rows base 63).getD 5 0
  let u := (Q rows base 64).getD 5 0
  have q62six : (Q rows base 62).take 6=[15,17,3,12,z,r] := by
    have extension := take_succ_getD (Q rows base 62) 5 (by rw [ports62.1]; omega)
    rw [q62five] at extension
    exact extension
  have q63six : (Q rows base 63).take 6=[7,14,11,6,6,t] := by
    have extension := take_succ_getD (Q rows base 63) 5 (by rw [ports63.1]; omega)
    rw [q63five] at extension
    exact extension
  have q64six : (Q rows base 64).take 6=[15,9,3,13,13,u] := by
    have extension := take_succ_getD (Q rows base 64) 5 (by rw [ports64.1]; omega)
    rw [q64five] at extension
    exact extension
  have rb : r≤18 := ports62.2.2.1 r
    (List.mem_of_mem_take (by rw [q62six]; simp))
  have ub : u≤18 := ports64.2.2.1 u
    (List.mem_of_mem_take (by rw [q64six]; simp))
  obtain ⟨k62,k62Cut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image63 : (Q rows base 63).take 6=
      (step 62 [15,17,3,12,z,r] k62.val).take 6 := by
    simpa only [q62six] using out62
  have value63 : t=((step 62 [15,17,3,12,z,r] k62.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image63
  have upper63 : t≤13 := by
    rcases zcase with rfl | rfl
    · rw [value63]
      exact shifted62_three_upper r k62.val rb (Nat.le_of_lt_succ k62.isLt)
    · have bound := shifted62_twelve_upper r k62.val rb (Nat.le_of_lt_succ k62.isLt)
      rw [←value63] at bound
      omega
  obtain ⟨k63,k63Cut,out63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image64 : (Q rows base 64).take 6=
      (step 63 [7,14,11,6,6,t] k63.val).take 6 := by
    simpa only [q63six] using out63
  have cut63 := actual_cut width rows hc (base+63) (by omega) 5 hw6
    _ q63six k63 k63Cut
  change H rows base 63 5=(t+k63.val)/10 at cut63
  have link63 : (t+k63.val)/10=1 := cut63.symm.trans cut63five
  have value64 : u=((step 63 [7,14,11,6,6,t] k63.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image64
  have upper64 : u≤9 := by
    rw [value64]
    exact source64_upper t k63.val upper63 (Nat.le_of_lt_succ k63.isLt) link63
  obtain ⟨k64,k64Cut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have image65 : (Q rows base 65).take 5=
      (step 64 [15,9,3,13,13,u] k64.val).take 5 := by
    simpa only [q64six] using out64
  have cut64 := actual_cut width rows hc (base+64) (by omega) 5 hw6
    _ q64six k64 k64Cut
  change H rows base 64 5=(u+k64.val)/10 at cut64
  have value65 : (Q rows base 65).getD 4 0=
      ((step 64 [15,9,3,13,13,u] k64.val).take 5).getD 4 0 :=
    take_value _ _ 5 4 (by decide) image65
  have lower65 : 3≤(Q rows base 65).getD 4 0 := by
    rw [value65]
    exact moving64_thirteen_lower u k64.val ub (Nat.le_of_lt_succ k64.isLt)
  have source65 := highCarryAt_eq (Q rows base 65) (scalarCarry (base+65)) 4
    (by rw [ports65.1]; omega)
  change H rows base 65 4=((Q rows base 65).getD 4 0+H rows base 65 5)/10 at source65
  rw [cut65four] at source65
  have upper65 : (Q rows base 65).getD 4 0≤9 := by omega
  exact ⟨z,r,t,u,k62,k63,k64,{
    prior := prior
    root61 := ⟨x61,A61,B62,C63,D64,E65,original⟩
    width_six := hw6
    source61 := source61
    source62 := zcase
    rval := rfl
    tval := rfl
    uval := rfl
    k62cut := k62Cut
    k63cut := k63Cut
    k64cut := k64Cut
    q62 := q62six
    q63 := q63six
    q64 := q64six
    image63 := image63
    image64 := image64
    image65 := image65
    cut63_five := cut63five
    cut65_four := cut65four
    cut63_link := link63
    cut64_link := cut64
    source63_upper := upper63
    source64_upper := upper64
    fifth65_lower := lower65
    fifth65_upper := upper65 }⟩

theorem profile_fifth_five_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (z r t u : Nat) (k62 k63 k64 : Fin 2)
    (incoming : IncomingProfile width rows base z r t u k62 k63 k64)
    (entry65 : (Q rows base 65).take 5=[5,13,7,8,5])
    (entry66 : (Q rows base 66).take 5=[11,6,15,16,11])
    (cut65 : H rows base 65 5=1) (cut67 : H rows base 67 5=1) : False := by
  have fifth65 : (Q rows base 65).getD 4 0=5 :=
    take_value _ _ 5 4 (by decide) entry65
  have imageFive : ((step 64 [15,9,3,13,13,u] k64.val).take 5).getD 4 0=5 := by
    have value : (Q rows base 65).getD 4 0=
        ((step 64 [15,9,3,13,13,u] k64.val).take 5).getD 4 0 :=
      take_value _ _ 5 4 (by decide) incoming.image65
    exact value.symm.trans fifth65
  have uOne : u=1 := moving64_five_preimage u k64.val incoming.source64_upper
    (Nat.le_of_lt_succ k64.isLt) imageFive
  have q64six : (Q rows base 64).take 6=[15,9,3,13,13,1] := by
    simpa only [uOne] using incoming.q64
  have hw6 := incoming.width_six
  have hw7 : 7≤width := by
    by_cases enough : 7≤width
    · exact enough
    · have fixed : width=6 := by omega
      have tail := caps_scalar_tail width rows hc (base+64) (by omega)
      rw [fixed] at tail
      change (Q rows base 64).getD 5 0=scalar (base+64) at tail
      have value : (Q rows base 64).getD 5 0=1 :=
        take_value _ _ 6 5 (by decide) q64six
      have impossible := tail.symm.trans value
      rcases hb with rfl | rfl | rfl
      · change (2 : Nat)=1 at impossible
        omega
      · change (8 : Nat)=1 at impossible
        omega
      · change (14 : Nat)=1 at impossible
        omega
  have ports64 := edge_ports width (base+64) _ _
    (actual_edge width rows hc (base+64) (by omega))
  have ports65 := edge_ports width (base+65) _ _
    (actual_edge width rows hc (base+65) (by omega))
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  have ports67 := edge_ports width (base+67) _ _
    (actual_edge width rows hc (base+67) (by omega))
  let s := (Q rows base 64).getD 6 0
  have q64seven : (Q rows base 64).take 7=[15,9,3,13,13,1,s] := by
    have extension := take_succ_getD (Q rows base 64) 6 (by rw [ports64.1]; omega)
    rw [q64six] at extension
    exact extension
  have sb : s≤18 := ports64.2.2.1 s
    (List.mem_of_mem_take (by rw [q64seven]; simp))
  obtain ⟨eta,etaCut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have image65 : (Q rows base 65).take 6=
      (step 64 [15,9,3,13,13,1,s] eta.val).take 6 := by
    simpa only [q64seven] using out64
  let y := (Q rows base 65).getD 5 0
  have value65 : y=((step 64 [15,9,3,13,13,1,s] eta.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image65
  have upper65 : y≤11 := by
    rw [value65]
    exact moving64_one_upper s eta.val sb (Nat.le_of_lt_succ eta.isLt)
  have q65six : (Q rows base 65).take 6=[5,13,7,8,5,y] := by
    have extension := take_succ_getD (Q rows base 65) 5 (by rw [ports65.1]; omega)
    rw [entry65] at extension
    exact extension
  obtain ⟨e,ecut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have source := actual_cut width rows hc (base+65) (by omega) 5 hw6 _ q65six e ecut
  change H rows base 65 5=(y+e.val)/10 at source
  have sourceOne : (y+e.val)/10=1 := source.symm.trans cut65
  have image66 : (Q rows base 66).take 6=
      (step 65 [5,13,7,8,5,y] e.val).take 6 := by
    simpa only [q65six] using out65
  let v := (Q rows base 66).getD 5 0
  have value66 : v=((step 65 [5,13,7,8,5,y] e.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image66
  have port66 : v≤3 ∨ v=9 := by
    rw [value66]
    exact five66_port y e.val upper65 (Nat.le_of_lt_succ e.isLt) sourceOne
  have q66six : (Q rows base 66).take 6=[11,6,15,16,11,v] := by
    have extension := take_succ_getD (Q rows base 66) 5 (by rw [ports66.1]; omega)
    rw [entry66] at extension
    exact extension
  obtain ⟨f,fcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image67 : (Q rows base 67).take 6=
      (step 66 [11,6,15,16,11,v] f.val).take 6 := by
    simpa only [q66six] using out66
  have value67 : (Q rows base 67).getD 5 0=
      ((step 66 [11,6,15,16,11,v] f.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image67
  have upper67 : (Q rows base 67).getD 5 0≤5 := by
    rw [value67]
    exact five67_upper v f.val port66 (Nat.le_of_lt_succ f.isLt)
  have target := highCarryAt_eq (Q rows base 67) (scalarCarry (base+67)) 5
    (by rw [ports67.1]; omega)
  change H rows base 67 5=((Q rows base 67).getD 5 0+H rows base 67 6)/10 at target
  have fresh := ports67.2.2.2.2.1 6
  change H rows base 67 6≤1 at fresh
  rw [cut67] at target
  omega

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (p : Fin 7) (a b c d : Fin 2) : Prop where
  prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base
  incoming : ∃ z r t u : Nat, ∃ k62 k63 k64 : Fin 2,
    IncomingProfile width rows base z r t u k62 k63 k64
  old_column : ∃ m : Fin 2, ∃ p0 : Fin 19, ∃ A B C D : Fin 2, ∃ x : Fin 19,
    Terminal65ThirteenSevenLate.LateProfile width rows base m p0 A B C D x
  late69 : ∃ v : Fin 10, ∃ A B C D : Fin 2,
    Terminal69FourteenThirteenNineNext.ActualProfile width rows base v A B C D
  width_six : 6≤width
  pval : 3+p.val=(Q rows base 65).getD 4 0
  acut : a.val=H rows base 65 5
  bcut : b.val=H rows base 66 5
  ccut : c.val=H rows base 67 5
  dcut : d.val=H rows base 68 5
  q65 : (Q rows base 65).take 5=[5,13,7,8,3+p.val]
  q66 : (Q rows base 66).take 5=row66five p a
  q67 : (Q rows base 67).take 5=row67five p a b
  q68 : (Q rows base 68).take 5=row68five p a b c
  q69 : (Q rows base 69).take 4=[12,14,13,9]
  source_gate : (3+p.val+a.val)/10=0
  middle_gate : ((row67five p a b).getD 4 0+c.val)/10=1
  selected : ThreePort p a b c d ∨ SixPort p a b c d ∨ EightPort p a b c d

theorem profile_fifths
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base)
    (entry : (Q rows base 65).take 4=[5,13,7,8]) :
    ∃ p : Fin 7, ∃ a b c d : Fin 2, ActualProfile width rows base p a b c d := by
  obtain ⟨z,r,t,u,k62,k63,k64,incoming⟩ := profile_incoming width rows hc base hb prior entry
  obtain ⟨m,p0,A,B,C,D,x,old⟩ := prior.prior.future65
  have lower : 3≤p0.val := by
    rw [old.prior.pval]
    exact incoming.fifth65_lower
  have upper : p0.val≤9 := by
    rw [old.prior.pval]
    exact incoming.fifth65_upper
  let p : Fin 7 := ⟨p0.val-3,by omega⟩
  have pfix : p0.val=3+p.val := by dsimp [p]; omega
  have q65 : (Q rows base 65).take 5=[5,13,7,8,3+p.val] := by
    have original := old.prior.q65
    rw [entry,pfix] at original
    exact original
  have image66 : (Q rows base 66).take 5=row66five p A := by
    simpa only [q65,row66five] using old.prior.image66
  have image67 : (Q rows base 67).take 5=row67five p A B := by
    simpa only [image66,row67five] using old.prior.image67
  have image68 : (Q rows base 68).take 5=row68five p A B C := by
    simpa only [image67,row68five] using old.prior.image68
  have image69 : (Q rows base 69).take 4=row69four p A B C D := by
    simpa only [image68,row69four] using old.prior.image69
  have source : (3+p.val+A.val)/10=0 := by
    have original := old.prior.source65_link.symm.trans incoming.cut65_four
    simpa only [pfix] using original
  have middle : ((row67five p A B).getD 4 0+C.val)/10=1 := by
    have original := old.prior.middle67_link.symm.trans old.prior.cut67_four
    simpa only [image67] using original
  have future : row69four p A B C D=[12,14,13,8] ∨
      row69four p A B C D=[12,14,13,9] := by
    rcases prior.selected.2.1 with eight | nine
    · exact Or.inl (image69.symm.trans eight.1)
    · exact Or.inr (image69.symm.trans nine.1)
  have ports := fifth_certificate p A B C D ⟨source,middle,future⟩
  have selected : ThreePort p A B C D ∨ SixPort p A B C D ∨ EightPort p A B C D := by
    rcases ports with three | five | six | eight
    · exact Or.inl three
    · rcases five with ⟨value,aOne,cOne,q66fixed,q67fixed,q68fixed,q69fixed⟩
      have entryFive : (Q rows base 65).take 5=[5,13,7,8,5] := by
        simpa only [value] using q65
      exact False.elim (profile_fifth_five_excluded width rows hc base hb
        z r t u k62 k63 k64 incoming entryFive (image66.trans q66fixed)
        (old.prior.acut.symm.trans aOne) (old.prior.ccut.symm.trans cOne))
    · exact Or.inr (Or.inl six)
    · exact Or.inr (Or.inr eight)
  have q69 : (Q rows base 69).take 4=[12,14,13,9] := by
    rcases selected with three | six | eight
    · exact image69.trans three.2.2.2.2.2.2
    · exact image69.trans six.2.2.2.2.2.2
    · exact image69.trans eight.2.2.2.2.2.2
  have late69 := Terminal69FourteenThirteenNineNext.caps_phase69_fourteen_thirteen_nine_next_profile
    width rows hc base hb q69
  exact ⟨p,A,B,C,D,{
    prior := prior
    incoming := ⟨z,r,t,u,k62,k63,k64,incoming⟩
    old_column := ⟨m,p0,A,B,C,D,x,old⟩
    late69 := late69
    width_six := incoming.width_six
    pval := pfix.symm.trans old.prior.pval
    acut := old.prior.acut
    bcut := old.prior.bcut
    ccut := old.prior.ccut
    dcut := old.prior.dcut
    q65 := q65
    q66 := image66
    q67 := image67
    q68 := image68
    q69 := q69
    source_gate := source
    middle_gate := middle
    selected := selected }⟩

theorem caps_phase57_thirteen_eleven_eight_incoming_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 4=[5,13,7,8]) :
    ∃ p : Fin 7, ∃ a b c d : Fin 2, ActualProfile width rows base p a b c d := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 4 2 (by decide) entry65
  have prior :=
    Terminal61EightElevenFifteenSevenRefined.caps_phase57_thirteen_eleven_seven_refined_profile
      width rows hc base hb hfive hthirteen heleven hseven
  exact profile_fifths width rows hc base hb prior entry65

theorem caps_phase57_thirteen_eleven_eight_future
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 4=[5,13,7,8]) :
    (Q rows base 65).getD 4 0∈[3,6,8] ∧
    (Q rows base 69).take 4=[12,14,13,9] := by
  obtain ⟨p,a,b,c,d,profile⟩ := caps_phase57_thirteen_eleven_eight_incoming_profile
    width rows hc base hb hfive hthirteen heleven entry65
  refine ⟨?_,profile.q69⟩
  rw [←profile.pval]
  rcases profile.selected with three | six | eight
  · simp [three.1]
  · simp [six.1]
  · simp [eight.1]

#print axioms caps_phase62_nine_zero_excluded
#print axioms profile_incoming
#print axioms profile_fifth_five_excluded
#print axioms profile_fifths
#print axioms caps_phase57_thirteen_eleven_eight_incoming_profile
#print axioms caps_phase57_thirteen_eleven_eight_future
end W20ScalarT240.Terminal61EightElevenFifteenEightIncoming
