import P196.W20ScalarT240.Terminal0SixOneFifthAlgebra
import P196.W20ScalarT240.Terminal0SixEarlyActual
import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineNextOneActual

namespace W20ScalarT240.Terminal0SixOneFifth
open ExceptionalPrefix ActualPrefixForward ColumnNormalization Terminal76Boundary
open PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_succ_getD := p196LateLowerTakeSucc

private theorem actual_edge (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact List.all_eq_true.mp hc.2 t (List.mem_range.mpr ht)

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤78) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

private theorem take_value (q p : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=p) : q.getD i 0=p.getD i 0 := by
  have value : (q.take n).getD i 0=p.getD i 0 :=
    congrArg (fun s : List Nat => s.getD i 0) hp
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_take,hi,↓reduceIte] using value

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

private theorem actual_extend
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤78) (hw : n+1≤width)
    (model : List Nat) (entry : (Q rows base s).take n=model) :
    (Q rows base s).take (n+1)=model++[(Q rows base s).getD n 0] ∧
      (Q rows base s).getD n 0≤18 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have length : (Q rows base s).length=width := ports.1
  have raw : (Q rows base s).take (n+1)=model++[(Q rows base s).getD n 0] :=
    (take_succ_getD (Q rows base s) n (by rw [length]; omega)).trans
      (congrArg (fun xs : List Nat => xs++[(Q rows base s).getD n 0]) entry)
  have bound := ports.2.2.1 ((Q rows base s).getD n 0)
    (List.mem_of_mem_take (by rw [raw]; simp))
  exact ⟨raw,bound⟩

private theorem actual_link
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s n : Nat) (hs : s≤78) (hw : n+1≤width) :
    H rows base s n=((Q rows base s).getD n 0+H rows base s (n+1))/10 := by
  have ports := edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))
  have length : (Q rows base s).length=width := ports.1
  exact highCarryAt_eq (Q rows base s) (scalarCarry (base+s)) n
    (by rw [length]; omega)


/-- The accepted five-cut early profile remains intact. A0 is the actual
phase0 cut5, while A1 is the distinct phase1 cut4. -/
structure ActualProfile (width : Nat) (rows : List (List Nat))
    (base p z y : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2) : Prop where
  prior : Terminal0SixEarly.ActualProfile width rows base 1 J0 J1 J2 J3 J4
  width_five : 5≤width
  phase2_choice : p∈[4,5,6,13,14,15]
  phase2 : (Q rows base 2).take 4=[3,9,15,p]
  pvalue : p=(Q rows base 2).getD 3 0
  zvalue : z=(Q rows base 0).getD 4 0
  yvalue : y=(Q rows base 1).getD 3 0
  z_bound : z≤18
  y_bound : y≤18
  source5 : (Q rows base 0).take 5=[17,3,6,1,z]
  q1 : (Q rows base 1).take 4=[11,9,7,y]
  A0cut : A0.val=H rows base 0 5
  A1cut : A1.val=H rows base 1 4
  link0 : J0.val=(z+A0.val)/10
  link1 : J1.val=(y+A1.val)/10
  J1zero : J1.val=0
  gate1 : (y+A1.val)/10=0
  image0 : (Q rows base 1).take 4=
    (step 0 ((Q rows base 0).take 5) A0.val).take 4
  image1 : (Q rows base 2).take 4=
    (step 1 ((Q rows base 1).take 4) A1.val).take 4
  yimage : y=fourth1 z A0.val
  pimage : p=fourth2 y A1.val
  selected : SourcePort z y p A1.val
  source_values : z∈[1,2,5,6,10,11,14,15]
  phase1_values : y∈[2,3,6,7]

theorem profile_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (p : Nat) (J0 J1 J2 J3 J4 : Fin 2)
    (old : Terminal0SixEarly.ActualProfile width rows base 1 J0 J1 J2 J3 J4)
    (phase2 : (Q rows base 2).take 4=[3,9,15,p])
    (choice : p∈[4,5,6,13,14,15]) :
    ∃ z y : Nat, ∃ A0 A1 : Fin 2,
      ActualProfile width rows base p z y J0 J1 J2 J3 J4 A0 A1 := by
  have hw4 : 4≤width := Nat.le_trans (by decide : 4≤5) hw
  let z := (Q rows base 0).getD 4 0
  let y := (Q rows base 1).getD 3 0
  have ext0 := actual_extend width rows hc base hb 0 4 (by decide) hw
    [17,3,6,1] old.entry
  have source5 : (Q rows base 0).take 5=[17,3,6,1,z] := ext0.1
  have zb : z≤18 := ext0.2
  have q1three : (Q rows base 1).take 3=[11,9,7] := by
    simpa only [Terminal0SixEarly.third1] using old.q1
  have ext1 := actual_extend width rows hc base hb 1 3 (by decide) hw4
    [11,9,7] q1three
  have q1four : (Q rows base 1).take 4=[11,9,7,y] := ext1.1
  have yb : y≤18 := ext1.2
  obtain ⟨A0,A0cut,out0⟩ := caps_forward_prefix width rows hc base hb
    0 (by decide) 5 (by decide) hw 4 (by decide)
  change A0.val=H rows base 0 5 at A0cut
  change (Q rows base 1).take 4=
    (step 0 ((Q rows base 0).take 5) A0.val).take 4 at out0
  have model1 : (Q rows base 1).take 4=[11,9,7,fourth1 z A0.val] := by
    have model := out0
    rw [source5] at model
    exact model.trans (image0 ⟨z,by omega⟩ A0)
  have yimage : y=fourth1 z A0.val :=
    take_value _ _ 4 3 (by decide) model1
  obtain ⟨A1,A1cut,out1⟩ := caps_forward_prefix width rows hc base hb
    1 (by decide) 4 (by decide) hw4 4 (by decide)
  change A1.val=H rows base 1 4 at A1cut
  change (Q rows base 2).take 4=
    (step 1 ((Q rows base 1).take 4) A1.val).take 4 at out1
  have zero1 : H rows base 1 3=0 := old.phase1_cut3_zero
  have old0 : J0.val=H rows base 0 4 := old.ecut
  have old1 : J1.val=H rows base 1 3 := old.acut
  have rec0 := actual_link width rows hc base hb 0 4 (by decide) hw
  rw [←old0,←A0cut] at rec0
  have link0 : J0.val=(z+A0.val)/10 := rec0
  have rec1 := actual_link width rows hc base hb 1 3 (by decide) hw4
  rw [←old1,←A1cut] at rec1
  have link1 : J1.val=(y+A1.val)/10 := rec1
  have j1zero : J1.val=0 := old1.trans zero1
  have gate1 : (y+A1.val)/10=0 := link1.symm.trans j1zero
  have model2 : (Q rows base 2).take 4=[3,9,15,fourth2 y A1.val] := by
    have model := out1
    rw [q1four] at model
    exact model.trans (image1 ⟨y,by omega⟩ A1 gate1)
  have pimage : p=fourth2 y A1.val :=
    (take_value _ _ 4 3 (by decide) phase2).symm.trans
      (take_value _ _ 4 3 (by decide) model2)
  have gate' : (fourth1 z A0.val+A1.val)/10=0 := by
    rw [←yimage]
    exact gate1
  have choice' : fourth2 (fourth1 z A0.val) A1.val∈[4,5,6,13,14,15] := by
    rw [←yimage,←pimage]
    exact choice
  have port : SourcePort z y p A1.val := by
    have chosen := selected z A0.val A1.val zb
      (Nat.le_of_lt_succ A0.isLt) (Nat.le_of_lt_succ A1.isLt) gate' choice'
    simpa only [←yimage,←pimage] using chosen
  exact ⟨z,y,A0,A1,{
    prior:=old,width_five:=hw,phase2_choice:=choice,phase2:=phase2,
    pvalue:=(take_value _ _ 4 3 (by decide) phase2).symm,
    zvalue:=rfl,yvalue:=rfl,z_bound:=zb,y_bound:=yb,
    source5:=source5,q1:=q1four,A0cut:=A0cut,A1cut:=A1cut,
    link0:=link0,link1:=link1,J1zero:=j1zero,gate1:=gate1,
    image0:=out0,image1:=out1,yimage:=yimage,pimage:=pimage,selected:=port,
    source_values:=source_values z y p A1.val port,
    phase1_values:=phase1_values z y p A1.val port }⟩

theorem caps_base_six_one_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (entry : (rows.getD base []).take 4=[17,3,6,1]) (p : Nat)
    (phase2 : (Q rows base 2).take 4=[3,9,15,p])
    (choice : p∈[4,5,6,13,14,15]) :
    ∃ z y : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
      ActualProfile width rows base p z y J0 J1 J2 J3 J4 A0 A1 := by
  obtain ⟨J0,J1,J2,J3,J4,old⟩ :=
    Terminal0SixEarly.caps_base_six_early_profile width rows hc base hb 1 entry
  obtain ⟨z,y,A0,A1,profile⟩ :=
    profile_fifth width rows hc base hb hw p J0 J1 J2 J3 J4 old phase2 choice
  exact ⟨z,y,J0,J1,J2,J3,J4,A0,A1,profile⟩

theorem caps_base_six_one_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 5≤width)
    (entry : (rows.getD base []).take 4=[17,3,6,1]) (p : Nat)
    (phase2 : (Q rows base 2).take 4=[3,9,15,p])
    (choice : p∈[4,5,6,13,14,15]) :
    (Q rows base 0).getD 4 0∈[1,2,5,6,10,11,14,15] ∧
    (Q rows base 1).getD 3 0∈[2,3,6,7] ∧
    SourcePort ((Q rows base 0).getD 4 0) ((Q rows base 1).getD 3 0)
      p (H rows base 1 4) := by
  obtain ⟨z,y,J0,J1,J2,J3,J4,A0,A1,full⟩ :=
    caps_base_six_one_fifth_profile width rows hc base hb hw entry p phase2 choice
  refine ⟨?_,?_,?_⟩
  · simpa only [full.zvalue] using full.source_values
  · simpa only [full.yvalue] using full.phase1_values
  · simpa only [full.zvalue,full.yvalue,full.A1cut] using full.selected

/-- The complete72-witness NextOne profile remains. The nine new witnesses
are two actual coefficients, five accepted early cuts, 和 the two fresh inlets. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat)
    (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNineNextOne.OriginalProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72
  fifth : ActualProfile width rows (nextBase base) p2 z0 y1 J0 J1 J2 J3 J4 A0 A1
  width_eight : 8≤width
  early0_join : J0=j0
  early1_join : J1=j1
  early2_join : J2=j2
  early3_join : J3=j3
  early4_join : J4=j4
  phase2_join : J2=b2
  phase3_join : J3=c3
  phase4_join : J4=d4

theorem profile_next_one_fifth
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19)
    (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat)
    (A69 B70 C71 D72 : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineNextOne.OriginalProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72) :
    ∃ z0 y1 : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 := by
  have hw8 : 8≤width := old.prior.prior.prior.width_eight
  have hw5 : 5≤width := Nat.le_trans (by decide : 5≤8) hw8
  have phase2 : (Q rows (nextBase base) 2).take 4=[3,9,15,p2] :=
    old.prior.incoming.incoming.source_four
  obtain ⟨z0,y1,J0,J1,J2,J3,J4,A0,A1,full⟩ :=
    caps_base_six_one_fifth_profile width rows hc (nextBase base)
      (nextBase_allowed base hb) hw5 old.next_row p2 phase2 old.prior.phase2_fourth
  have join0 : J0=j0 :=
    Fin.ext (full.prior.ecut.trans old.prior.early.prior.prior.ecut.symm)
  have join1 : J1=j1 :=
    Fin.ext (full.prior.acut.trans old.prior.early.prior.prior.acut.symm)
  have join2 : J2=j2 :=
    Fin.ext (full.prior.bcut.trans old.prior.early.prior.prior.bcut.symm)
  have join3 : J3=j3 :=
    Fin.ext (full.prior.ccut.trans old.prior.early.prior.prior.ccut.symm)
  have join4 : J4=j4 :=
    Fin.ext (full.prior.dcut.trans old.prior.early.prior.prior.dcut.symm)
  exact ⟨z0,y1,J0,J1,J2,J3,J4,A0,A1,{
    prior:=old,fifth:=full,width_eight:=hw8,
    early0_join:=join0,early1_join:=join1,early2_join:=join2,
    early3_join:=join3,early4_join:=join4,
    phase2_join:=join2.trans old.prior.cut2_join.symm,
    phase3_join:=join3.trans old.prior.cut3_join.symm,
    phase4_join:=join4.trans old.prior.cut4_join.symm }⟩

theorem caps_phase57_five_seventeen_four69two_next_one_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    ∃ m y v z u r s k : Fin 19,
    ∃ A B a b e alpha beta gamma f g h : Fin 2,
    ∃ x73 u72 : Fin 19,
    ∃ B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u74 v75 w76 r77 y78 z79 t0 p2 : Nat,
    ∃ j0 j1 j2 j3 j4 : Fin 2,
    ∃ b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
    ∃ s69 u70 v71 w72 : Nat,
    ∃ A69 B70 C71 D72 : Fin 2,
    ∃ z0 y1 : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,old⟩ :=
    Terminal65SeventeenElevenTwelveNineNextOne.caps_phase57_five_seventeen_four69two_next_one_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  obtain ⟨z0,y1,J0,J1,J2,J3,J4,A0,A1,full⟩ :=
    profile_next_one_fifth width rows hc base hb
        m y v z u r s k
        A B a b e alpha beta gamma f g h
        x73 u72
        B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79
        u74 v75 w76 r77 y78 z79 t0 p2
        j0 j1 j2 j3 j4
        b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10
        s69 u70 v71 w72
        A69 B70 C71 D72 old
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,full⟩

theorem caps_phase57_five_seventeen_four69two_next_one_fifth_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (rows.getD (nextBase base) []).getD 4 0∈[1,2,5,6,10,11,14,15] ∧
    (Q rows (nextBase base) 1).getD 3 0∈[2,3,6,7] ∧
    SourcePort ((rows.getD (nextBase base) []).getD 4 0)
      ((Q rows (nextBase base) 1).getD 3 0)
      ((Q rows (nextBase base) 2).getD 3 0)
      (H rows (nextBase base) 1 4) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,full⟩ :=
    caps_phase57_five_seventeen_four69two_next_one_fifth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  refine ⟨?_,?_,?_⟩
  · simpa only [full.fifth.zvalue] using full.fifth.source_values
  · simpa only [full.fifth.yvalue] using full.fifth.phase1_values
  · simpa only [full.fifth.zvalue,full.fifth.yvalue,full.fifth.pvalue,full.fifth.A1cut]
      using full.fifth.selected

#print axioms profile_fifth
#print axioms caps_base_six_one_fifth_profile
#print axioms caps_base_six_one_fifth_values
#print axioms profile_next_one_fifth
#print axioms caps_phase57_five_seventeen_four69two_next_one_fifth_profile
#print axioms caps_phase57_five_seventeen_four69two_next_one_fifth_values
end W20ScalarT240.Terminal0SixOneFifth
