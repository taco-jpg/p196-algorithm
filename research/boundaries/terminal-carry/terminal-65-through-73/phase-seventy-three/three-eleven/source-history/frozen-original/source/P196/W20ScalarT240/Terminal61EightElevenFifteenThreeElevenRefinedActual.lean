import Lean
import P196.W20ScalarT240.Tail
import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeElevenRefinedAlgebra
import P196.W20ScalarT240.Terminal61EightElevenFifteenThreeThirteenClosedActual
import P196.W20ScalarT240.Terminal69FourteenThirteenNineNextActual

namespace W20ScalarT240.Terminal61EightElevenFifteenThreeElevenRefined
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

structure IncomingProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (z r t : Nat) (k62 k63 : Fin 2) : Prop where
  prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base
  incoming64 : ∃ u : Fin 19, ∃ k : Fin 2,
    Terminal61EightElevenFifteenSevenLate.ThreeIncomingProfile width rows base u k
  width_six : 6≤width
  source62 : z=1 ∨ z=10
  rval : r=(Q rows base 62).getD 5 0
  tval : t=(Q rows base 63).getD 5 0
  k62cut : k62.val=H rows base 62 6
  k63cut : k63.val=H rows base 63 6
  q62 : (Q rows base 62).take 6=[15,17,3,12,z,r]
  q63 : (Q rows base 63).take 6=[7,14,11,6,4,t]
  image63 : (Q rows base 63).take 6=
    (step 62 [15,17,3,12,z,r] k62.val).take 6
  image64 : (Q rows base 64).take 6=
    (step 63 [7,14,11,6,4,t] k63.val).take 6
  cut63_five : H rows base 63 5=1
  cut63_link : (t+k63.val)/10=1
  source63_upper : t≤11
  fifth65_lower : 9≤(Q rows base 65).getD 4 0
  fifth65_upper : (Q rows base 65).getD 4 0≤13

theorem profile_incoming
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base)
    (entry : (Q rows base 65).take 4=[5,13,7,3]) :
    ∃ z r t : Nat, ∃ k62 k63 : Fin 2, IncomingProfile width rows base z r t k62 k63 := by
  obtain ⟨u64,k64,incoming⟩ := prior.prior.three_incoming entry
  have hw6 := incoming.width_six
  obtain ⟨x61,A61,B62,C63,D64,E65,original⟩ := prior.prior.prior
  have model65 : Terminal61EightElevenFifteen.row65 x61.val A61 B62 C63 D64=
      [5,13,7,3] := original.prior.q65.symm.trans entry
  have selected63 := Terminal61EightElevenFifteenThreeEighteenClosed.source63_port
    x61.val A61 B62 C63 D64 E65 original.prior.selected model65
  have selected62 := Terminal61EightElevenFifteenThreeThirteenClosed.source62_port
    x61.val A61 B62 C63 D64 E65 original.prior.selected model65
  have q63five : (Q rows base 63).take 5=[7,14,11,6,4] :=
    original.prior.q63.trans selected63.2
  have cut63five : H rows base 63 5=1 :=
    original.prior.ccut.symm.trans selected63.1
  have source62 : ∃ z : Nat, (z=1 ∨ z=10) ∧
      (Q rows base 62).take 5=[15,17,3,12,z] := by
    rcases selected62 with one | ten
    · exact ⟨1,Or.inl rfl,original.prior.q62.trans one⟩
    · exact ⟨10,Or.inr rfl,original.prior.q62.trans ten⟩
  obtain ⟨z,zcase,q62five⟩ := source62
  have ports62 := edge_ports width (base+62) _ _
    (actual_edge width rows hc (base+62) (by omega))
  have ports63 := edge_ports width (base+63) _ _
    (actual_edge width rows hc (base+63) (by omega))
  let r := (Q rows base 62).getD 5 0
  let t := (Q rows base 63).getD 5 0
  have q62six : (Q rows base 62).take 6=[15,17,3,12,z,r] := by
    have extension := take_succ_getD (Q rows base 62) 5 (by rw [ports62.1]; omega)
    rw [q62five] at extension
    exact extension
  have q63six : (Q rows base 63).take 6=[7,14,11,6,4,t] := by
    have extension := take_succ_getD (Q rows base 63) 5 (by rw [ports63.1]; omega)
    rw [q63five] at extension
    exact extension
  have rb : r≤18 := ports62.2.2.1 r
    (List.mem_of_mem_take (by rw [q62six]; simp))
  obtain ⟨k62,k62Cut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image63 : (Q rows base 63).take 6=
      (step 62 [15,17,3,12,z,r] k62.val).take 6 := by
    simpa only [q62six] using out62
  have value63 : t=((step 62 [15,17,3,12,z,r] k62.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image63
  have upper63 : t≤11 := by
    rcases zcase with rfl | rfl
    · rw [value63]
      exact shifted62_one_upper r k62.val rb (Nat.le_of_lt_succ k62.isLt)
    · have bound := Terminal61EightElevenFifteenThreeThirteenClosed.shifted62_ten_upper
        r k62.val rb (Nat.le_of_lt_succ k62.isLt)
      rw [←value63] at bound
      omega
  obtain ⟨k63,k63Cut,out63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image64 : (Q rows base 64).take 6=
      (step 63 [7,14,11,6,4,t] k63.val).take 6 := by
    simpa only [q63six] using out63
  have cut63 := actual_cut width rows hc (base+63) (by omega) 5 hw6
    _ q63six k63 k63Cut
  change H rows base 63 5=(t+k63.val)/10 at cut63
  have sourceLink : (t+k63.val)/10=1 := cut63.symm.trans cut63five
  have value64 : (Q rows base 64).getD 5 0=
      ((step 63 [7,14,11,6,4,t] k63.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image64
  have uImage : u64.val=t%10+(t+k63.val)%10 := by
    have joined := incoming.uval.trans value64
    exact joined
  have upper65 := incoming_fifth_upper t k63.val u64.val
    ((Q rows base 65).getD 4 0) upper63 (Nat.le_of_lt_succ k63.isLt)
    sourceLink uImage incoming.fifth65_image
  exact ⟨z,r,t,k62,k63,{
    prior := prior
    incoming64 := ⟨u64,k64,incoming⟩
    width_six := hw6
    source62 := zcase
    rval := rfl
    tval := rfl
    k62cut := k62Cut
    k63cut := k63Cut
    q62 := q62six
    q63 := q63six
    image63 := image63
    image64 := image64
    cut63_five := cut63five
    cut63_link := sourceLink
    source63_upper := upper63
    fifth65_lower := incoming.fifth65_lower
    fifth65_upper := upper65 }⟩

private theorem low_eleven_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw6 : 6≤width)
    (entry66 : (Q rows base 66).take 5=[11,6,15,7,2])
    (entry67 : (Q rows base 67).take 5=[11,8,12,13,9])
    (entry68 : (Q rows base 68).take 5=[3,18,5,8,0])
    (cut67 : H rows base 67 5=1) (cut69 : H rows base 69 4=1) : False := by
  have ports66 := edge_ports width (base+66) _ _
    (actual_edge width rows hc (base+66) (by omega))
  have ports69 := edge_ports width (base+69) _ _
    (actual_edge width rows hc (base+69) (by omega))
  let r := (Q rows base 66).getD 5 0
  have q66 : (Q rows base 66).take 6=[11,6,15,7,2,r] := by
    have extension := take_succ_getD (Q rows base 66) 5 (by rw [ports66.1]; omega)
    rw [entry66] at extension
    exact extension
  have rb : r≤18 := ports66.2.2.1 r (List.mem_of_mem_take (by rw [q66]; simp))
  obtain ⟨f,fcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have image67 : (Q rows base 67).take 6=
      (step 66 [11,6,15,7,2,r] f.val).take 6 := by
    simpa only [q66] using out66
  let s := (Q rows base 67).getD 5 0
  have value67 : s=((step 66 [11,6,15,7,2,r] f.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image67
  have sb : s≤12 := by
    rw [value67]
    exact low67_upper r f.val rb (Nat.le_of_lt_succ f.isLt)
  have ports67 := edge_ports width (base+67) _ _
    (actual_edge width rows hc (base+67) (by omega))
  have q67 : (Q rows base 67).take 6=[11,8,12,13,9,s] := by
    have extension := take_succ_getD (Q rows base 67) 5 (by rw [ports67.1]; omega)
    rw [entry67] at extension
    exact extension
  obtain ⟨g,gcut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have cut := actual_cut width rows hc (base+67) (by omega) 5 hw6 _ q67 g gcut
  change H rows base 67 5=(s+g.val)/10 at cut
  have middle : (s+g.val)/10=1 := cut.symm.trans cut67
  have image68 : (Q rows base 68).take 6=
      (step 67 [11,8,12,13,9,s] g.val).take 6 := by
    simpa only [q67] using out67
  let w := (Q rows base 68).getD 5 0
  have value68 : w=((step 67 [11,8,12,13,9,s] g.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image68
  have wb : w≤6 := by
    rw [value68]
    exact low68_upper s g.val sb (Nat.le_of_lt_succ g.isLt) middle
  have ports68 := edge_ports width (base+68) _ _
    (actual_edge width rows hc (base+68) (by omega))
  have q68 : (Q rows base 68).take 6=[3,18,5,8,0,w] := by
    have extension := take_succ_getD (Q rows base 68) 5 (by rw [ports68.1]; omega)
    rw [entry68] at extension
    exact extension
  obtain ⟨h,hcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have image69 : (Q rows base 69).take 5=
      (step 68 [3,18,5,8,0,w] h.val).take 5 := by
    simpa only [q68] using out68
  have value69 : (Q rows base 69).getD 4 0=
      ((step 68 [3,18,5,8,0,w] h.val).take 5).getD 4 0 :=
    take_value _ _ 5 4 (by decide) image69
  have upper69 : (Q rows base 69).getD 4 0≤6 := by
    rw [value69]
    exact low69_upper w h.val wb (Nat.le_of_lt_succ h.isLt)
  have target := highCarryAt_eq (Q rows base 69) (scalarCarry (base+69)) 4
    (by rw [ports69.1]; omega)
  change H rows base 69 4=((Q rows base 69).getD 4 0+H rows base 69 5)/10 at target
  have fresh := ports69.2.2.2.2.1 5
  change H rows base 69 5≤1 at fresh
  rw [cut69] at target
  omega

structure FifthProfile (width : Nat) (rows : List (List Nat)) (base : Nat) : Prop where
  prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base
  incoming : ∃ z r t : Nat, ∃ k62 k63 : Fin 2,
    IncomingProfile width rows base z r t k62 k63
  old_column : ∃ m : Fin 2, ∃ p : Fin 19, ∃ A B C D : Fin 2, ∃ x : Fin 19,
    Terminal65ThirteenSevenLate.LateProfile width rows base m p A B C D x
  width_six : 6≤width
  q65 : (Q rows base 65).take 5=[5,13,7,3,11]
  q66 : (Q rows base 66).take 5=[11,6,15,7,3]
  q67 : (Q rows base 67).take 5=[11,8,12,13,10]
  q68 : (Q rows base 68).take 5=[3,18,5,8,1]
  q69 : (Q rows base 69).take 4=[12,14,13,9]
  cut65_five : H rows base 65 5=1
  cut67_five : H rows base 67 5=0

theorem profile_fifth_eleven
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : Terminal61EightElevenFifteenSevenRefined.ActualProfile width rows base)
    (entry : (Q rows base 65).take 4=[5,13,7,3]) :
    FifthProfile width rows base := by
  have allIncoming := profile_incoming width rows hc base hb prior entry
  obtain ⟨z,r,t,k62,k63,incoming⟩ := allIncoming
  obtain ⟨m,p0,A,B,C,D,x,old⟩ := prior.prior.future65
  have lower : 9≤p0.val := by
    rw [old.prior.pval]
    exact incoming.fifth65_lower
  have upper : p0.val≤13 := by
    rw [old.prior.pval]
    exact incoming.fifth65_upper
  let p : Fin 5 := ⟨p0.val-9,by omega⟩
  have pfix : p0.val=9+p.val := by dsimp [p]; omega
  have q65 : (Q rows base 65).take 5=[5,13,7,3,9+p.val] := by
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
  have cut65four : H rows base 65 4=1 := by
    rcases prior.selected.1 with three | eight
    · exact three.2
    · have impossible := entry.symm.trans eight.1
      simp at impossible
  have source : (9+p.val+A.val)/10=1 := by
    have original := old.prior.source65_link.symm.trans cut65four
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
  have selected : 9+p.val=11 ∧ HighPort p A B C D := by
    rcases ports with ⟨eleven,low | high⟩ | thirteen
    · rcases low with ⟨azero,cone,q66low,q67low,q68low,q69low⟩
      have entry69 : (Q rows base 69).take 4=[12,14,13,8] := image69.trans q69low
      have cut69four : H rows base 69 4=1 := by
        rcases prior.selected.2.1 with eight | nine
        · exact eight.2
        · have impossible := entry69.symm.trans nine.1
          simp at impossible
      exact False.elim (low_eleven_excluded width rows hc base hb incoming.width_six
        (image66.trans q66low) (image67.trans q67low) (image68.trans q68low)
        (old.prior.ccut.symm.trans cone) cut69four)
    · exact ⟨eleven,high⟩
    · have entryThirteen : (Q rows base 65).take 5=[5,13,7,3,13] := by
        simpa only [thirteen] using q65
      exact False.elim
        (Terminal61EightElevenFifteenThreeThirteenClosed.profile_three_thirteen_excluded
          width rows hc base hb prior entryThirteen)
  rcases selected with ⟨eleven,aone,czero,q66high,q67high,q68high,q69high⟩
  have q65eleven : (Q rows base 65).take 5=[5,13,7,3,11] := by
    simpa only [eleven] using q65
  exact {
    prior := prior
    incoming := ⟨z,r,t,k62,k63,incoming⟩
    old_column := ⟨m,p0,A,B,C,D,x,old⟩
    width_six := incoming.width_six
    q65 := q65eleven
    q66 := image66.trans q66high
    q67 := image67.trans q67high
    q68 := image68.trans q68high
    q69 := image69.trans q69high
    cut65_five := old.prior.acut.symm.trans aone
    cut67_five := old.prior.ccut.symm.trans czero }

structure ActualProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (e f g h : Fin 2) : Prop where
  prior : FifthProfile width rows base
  width_seven : 7≤width
  q64six : (Q rows base 64).take 6=[15,9,3,13,9,1]
  moving64 : ∃ s : Nat, ∃ eta : Fin 2,
    s=(Q rows base 64).getD 6 0 ∧ eta.val=H rows base 64 7 ∧ s≤18 ∧
    (Q rows base 64).take 7=[15,9,3,13,9,1,s] ∧
    (Q rows base 65).take 6=(step 64 [15,9,3,13,9,1,s] eta.val).take 6
  late69 : ∃ v : Fin 10, ∃ a b c d : Fin 2,
    Terminal69FourteenThirteenNineNext.ActualProfile width rows base v a b c d
  ecut : e.val=H rows base 65 6
  fcut : f.val=H rows base 66 6
  gcut : g.val=H rows base 67 6
  hcut : h.val=H rows base 68 6
  source65_link : (10+e.val)/10=1
  middle67_link : (4+e.val+g.val)/10=0
  cut_relation : e.val+g.val=1
  q65 : (Q rows base 65).take 6=[5,13,7,3,11,10]
  q66 : (Q rows base 66).take 6=[11,6,15,7,3,1+e.val]
  q67 : (Q rows base 67).take 6=[11,8,12,13,10,4+e.val]
  q68 : (Q rows base 68).take 6=[3,18,5,8,1,10+e.val]
  q69 : (Q rows base 69).take 5=[12,14,13,9,2+e.val]
  cut69_five : H rows base 69 5=0

theorem profile_next_column
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (prior : FifthProfile width rows base) :
    ∃ e f g h : Fin 2, ActualProfile width rows base e f g h := by
  obtain ⟨z,r,t,k62,k63,early⟩ := prior.incoming
  obtain ⟨u64,k64,incoming⟩ := early.incoming64
  have fifth65 : (Q rows base 65).getD 4 0=11 :=
    take_value _ _ 5 4 (by decide) prior.q65
  have uOne : u64.val=1 := by
    have image := incoming.fifth65_image
    have upper := incoming.upper64
    rw [fifth65] at image
    omega
  have q64six : (Q rows base 64).take 6=[15,9,3,13,9,1] := by
    simpa only [uOne] using incoming.q64six
  have hw6 := prior.width_six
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
  let s := (Q rows base 64).getD 6 0
  have q64seven : (Q rows base 64).take 7=[15,9,3,13,9,1,s] := by
    have extension := take_succ_getD (Q rows base 64) 6 (by rw [ports64.1]; omega)
    rw [q64six] at extension
    exact extension
  have sb : s≤18 := ports64.2.2.1 s
    (List.mem_of_mem_take (by rw [q64seven]; simp))
  obtain ⟨eta,etaCut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)
  have image65 : (Q rows base 65).take 6=
      (step 64 [15,9,3,13,9,1,s] eta.val).take 6 := by
    simpa only [q64seven] using out64
  let Y := (Q rows base 65).getD 5 0
  have value65 : Y=((step 64 [15,9,3,13,9,1,s] eta.val).take 6).getD 5 0 :=
    take_value _ _ 6 5 (by decide) image65
  have upper65 : Y≤11 := by
    rw [value65]
    exact moving64_one_upper s eta.val sb (Nat.le_of_lt_succ eta.isLt)
  have q65six : (Q rows base 65).take 6=[5,13,7,3,11,Y] := by
    have extension := take_succ_getD (Q rows base 65) 5 (by rw [ports65.1]; omega)
    rw [prior.q65] at extension
    exact extension
  obtain ⟨e,ecut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have source := actual_cut width rows hc (base+65) (by omega) 5 hw6 _ q65six e ecut
  change H rows base 65 5=(Y+e.val)/10 at source
  have sourceOne : (Y+e.val)/10=1 := source.symm.trans prior.cut65_five
  have lower65 : 9≤Y := by have eb := e.isLt; omega
  let y : Fin 3 := ⟨Y-9,by omega⟩
  have yfix : Y=9+y.val := by dsimp [y]; omega
  have q65model : (Q rows base 65).take 6=[5,13,7,3,11,9+y.val] := by
    simpa only [yfix] using q65six
  have q66 : (Q rows base 66).take 6=row66six y e := by
    simpa only [q65model,row66six] using out65
  obtain ⟨f,fcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q67 : (Q rows base 67).take 6=row67six y e f := by
    simpa only [q66,row67six] using out66
  obtain ⟨g,gcut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 6 (by decide) hw6 6 (by decide)
  have q68 : (Q rows base 68).take 6=row68six y e f g := by
    simpa only [q67,row68six] using out67
  obtain ⟨h,hcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 6 (by decide) hw6 5 (by decide)
  have q69 : (Q rows base 69).take 5=row69five y e f g h := by
    simpa only [q68,row69five] using out68
  have middle := actual_cut width rows hc (base+67) (by omega) 5 hw6
    (row67six y e f) q67 g gcut
  have middleZero : ((row67six y e f).getD 5 0+g.val)/10=0 :=
    middle.symm.trans prior.cut67_five
  have later := Terminal69FourteenThirteenNineNext.caps_phase69_fourteen_thirteen_nine_next_profile
    width rows hc base hb prior.q69
  obtain ⟨v69,a69,b70,c71,d72,late69⟩ := later
  have upper69 : (Q rows base 69).getD 4 0≤3 := by
    have selected := late69.selected
    have value := late69.prior.prior.vval
    simp only [Terminal69FourteenThirteenNineNext.Selected] at selected
    omega
  have value69 : (Q rows base 69).getD 4 0=(row69five y e f g h).getD 4 0 :=
    take_value _ _ 5 4 (by decide) q69
  have target : (row69five y e f g h).getD 4 0≤3 := by
    rw [←value69]
    exact upper69
  have sourceModel : (9+y.val+e.val)/10=1 := by
    simpa only [yfix] using sourceOne
  have nextPort := next_certificate y e f g h ⟨sourceModel,middleZero,target⟩
  rcases nextPort with ⟨yOne,relation,q66fixed,q67fixed,q68fixed,q69fixed⟩
  have Yten : Y=10 := calc
    Y=9+y.val := yfix
    _=10 := by rw [yOne]
  have q65fixed : (Q rows base 65).take 6=[5,13,7,3,11,10] := by
    simpa only [Yten] using q65six
  have q69literal : (Q rows base 69).take 5=[12,14,13,9,2+e.val] := q69.trans q69fixed
  have fifth69 : (Q rows base 69).getD 4 0=2+e.val :=
    take_value _ _ 5 4 (by decide) q69literal
  have cut69zero : H rows base 69 5=0 := by
    have selected := late69.selected
    have value := late69.prior.prior.vval
    have carry := late69.prior.prior.acut
    have eb := e.isLt
    simp only [Terminal69FourteenThirteenNineNext.Selected] at selected
    omega
  have sourceFixed : (10+e.val)/10=1 := by
    simpa only [Yten] using sourceOne
  have middleFixed : (4+e.val+g.val)/10=0 := by
    simpa only [q67fixed] using middleZero
  exact ⟨e,f,g,h,{
    prior := prior
    width_seven := hw7
    q64six := q64six
    moving64 := ⟨s,eta,rfl,etaCut,sb,q64seven,image65⟩
    late69 := ⟨v69,a69,b70,c71,d72,late69⟩
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    source65_link := sourceFixed
    middle67_link := middleFixed
    cut_relation := relation
    q65 := q65fixed
    q66 := q66.trans q66fixed
    q67 := q67.trans q67fixed
    q68 := q68.trans q68fixed
    q69 := q69literal
    cut69_five := cut69zero }⟩

theorem caps_phase57_thirteen_eleven_three_eleven_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hthirteen : (Q rows base 57).getD 3 0=13)
    (heleven : (Q rows base 61).getD 2 0=11)
    (entry65 : (Q rows base 65).take 4=[5,13,7,3]) :
    ∃ e f g h : Fin 2, ActualProfile width rows base e f g h := by
  have hseven : (Q rows base 65).getD 2 0=7 :=
    take_value _ _ 4 2 (by decide) entry65
  have prior :=
    Terminal61EightElevenFifteenSevenRefined.caps_phase57_thirteen_eleven_seven_refined_profile
      width rows hc base hb hfive hthirteen heleven hseven
  have fifth := profile_fifth_eleven width rows hc base hb prior entry65
  exact profile_next_column width rows hc base hb fifth

#print axioms profile_incoming
#print axioms profile_fifth_eleven
#print axioms profile_next_column
#print axioms caps_phase57_thirteen_eleven_three_eleven_profile
end W20ScalarT240.Terminal61EightElevenFifteenThreeElevenRefined
