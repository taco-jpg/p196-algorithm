import P196.W20ScalarT240.Terminal69FiveSixSeventhRemainingAlgebra
import P196.W20ScalarT240.Terminal69SixSeventhNinthAncestryActual
import P196.W20ScalarT240.Terminal69EightSeventhEleventhClosedActual

namespace W20ScalarT240.Terminal69FiveSixSeventhRemaining
open ExceptionalPrefix ColumnNormalization Terminal76Boundary PrefixNextBaseTransport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i
private abbrev take_value := p196SeventySixOneNextTakeValue
private abbrev actual_extend := p196SeventySixOneNextExtend

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

structure ColumnProfile (width : Nat) (rows : List (List Nat)) (base p72 : Nat)
    (p69 p70 p71 : Nat) (K69 K70 K71 : Fin 2) : Prop where
  width_seven : 7≤width
  pvalue : p69=(Q rows base 69).getD 6 0
  uvalue : p70=(Q rows base 70).getD 6 0
  vvalue : p71=(Q rows base 71).getD 6 0
  wvalue : p72=(Q rows base 72).getD 6 0
  bounds : p69≤18 ∧ p70≤18 ∧ p71≤18
  K69cut : K69.val=H rows base 69 7
  K70cut : K70.val=H rows base 70 7
  K71cut : K71.val=H rows base 71 7
  q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,p69]
  q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,p70]
  q71 : (Q rows base 71).take 7=[13,6,4,8,7,12,p71]
  forward69 : (Q rows base 70).take 7=
    (step 69 ((Q rows base 69).take 7) K69.val).take 7
  forward70 : (Q rows base 71).take 7=
    (step 70 ((Q rows base 70).take 7) K70.val).take 7
  forward71 : (Q rows base 72).take 7=
    (step 71 ((Q rows base 71).take 7) K71.val).take 7
  image69 : p70=seventh70 p69 K69.val
  image70 : p71=seventh71 p70 K70.val
  image71 : p72=seventh72 p71 K71.val
  low69 : sixth70 p69 K69.val=9
  low70 : sixth71 p70 K70.val=12
  low71 : sixth72 p71 K71.val=4
  selected : RemainingPort p69 K69.val p70 p71 K71.val p72

theorem profile_columns
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw7 : 7≤width)
    (entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9])
    (entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9])
    (entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12])
    (entry72 : (Q rows base 72).take 6=[7,13,8,16,15,4])
    (p72 : Nat) (p72value : p72=(Q rows base 72).getD 6 0)
    (cover : p72∈[6,8,15,17,18])
    (not_eight : (Q rows base 69).getD 6 0≠8) :
    ∃ p69 p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
      ColumnProfile width rows base p72 p69 p70 p71 K69 K70 K71 := by
  let p69 := (Q rows base 69).getD 6 0
  let p70 := (Q rows base 70).getD 6 0
  let p71 := (Q rows base 71).getD 6 0
  have ext69 := actual_extend width rows hc base hb 69 6 (by decide) hw7
    [12,10,1,2,11,9] entry69
  have ext70 := actual_extend width rows hc base hb 70 6 (by decide) hw7
    [5,1,3,5,2,9] entry70
  have ext71 := actual_extend width rows hc base hb 71 6 (by decide) hw7
    [13,6,4,8,7,12] entry71
  have q69 : (Q rows base 69).take 7=[12,10,1,2,11,9,p69] := ext69.1
  have q70 : (Q rows base 70).take 7=[5,1,3,5,2,9,p70] := ext70.1
  have q71 : (Q rows base 71).take 7=[13,6,4,8,7,12,p71] := ext71.1
  obtain ⟨K69,K69cut,out69⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 69 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨K70,K70cut,out70⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 70 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  obtain ⟨K71,K71cut,out71⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 71 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)
  change K69.val=H rows base 69 7 at K69cut
  change K70.val=H rows base 70 7 at K70cut
  change K71.val=H rows base 71 7 at K71cut
  change (Q rows base 70).take 7=
    (step 69 ((Q rows base 69).take 7) K69.val).take 7 at out69
  change (Q rows base 71).take 7=
    (step 70 ((Q rows base 70).take 7) K70.val).take 7 at out70
  change (Q rows base 72).take 7=
    (step 71 ((Q rows base 71).take 7) K71.val).take 7 at out71
  have image69next : p70=seventh70 p69 K69.val := by
    have out := out69
    rw [q69] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image69_seventh p69 K69.val)
  have image70next : p71=seventh71 p70 K70.val := by
    have out := out70
    rw [q70] at out
    exact (image_value _ _ 7 6 (by decide) out).trans (image70_seventh p70 K70.val)
  have image71next : p72=seventh72 p71 K71.val := by
    have out := out71
    rw [q71] at out
    exact p72value.trans ((image_value _ _ 7 6 (by decide) out).trans
      (image71_seventh p71 K71.val))
  have low69 : sixth70 p69 K69.val=9 := by
    have out := out69
    rw [q69] at out
    have image := (image_value _ _ 7 5 (by decide) out).trans
      (image69_sixth p69 K69.val)
    have value := take_value (Q rows base 70) [5,1,3,5,2,9] 6 5 (by decide) entry70
    exact image.symm.trans value
  have low70 : sixth71 p70 K70.val=12 := by
    have out := out70
    rw [q70] at out
    have image := (image_value _ _ 7 5 (by decide) out).trans
      (image70_sixth p70 K70.val)
    have value := take_value (Q rows base 71) [13,6,4,8,7,12] 6 5 (by decide) entry71
    exact image.symm.trans value
  have low71 : sixth72 p71 K71.val=4 := by
    have out := out71
    rw [q71] at out
    have image := (image_value _ _ 7 5 (by decide) out).trans
      (image71_sixth p71 K71.val)
    have value := take_value (Q rows base 72) [7,13,8,16,15,4] 6 5 (by decide) entry72
    exact image.symm.trans value
  have selected := three_columns p69 K69.val p70 K70.val p71 K71.val p72
    ext69.2 (Nat.le_of_lt_succ K69.isLt) (Nat.le_of_lt_succ K70.isLt)
    (Nat.le_of_lt_succ K71.isLt) low69 low70 low71
    image69next image70next image71next cover not_eight
  exact ⟨p69,p70,p71,K69,K70,K71,{
    width_seven := hw7
    pvalue := rfl
    uvalue := rfl
    vvalue := rfl
    wvalue := p72value
    bounds := ⟨ext69.2,ext70.2,ext71.2⟩
    K69cut := K69cut
    K70cut := K70cut
    K71cut := K71cut
    q69 := q69
    q70 := q70
    q71 := q71
    forward69 := out69
    forward70 := out70
    forward71 := out71
    image69 := image69next
    image70 := image70next
    image71 := image71next
    low69 := low69
    low70 := low70
    low71 := low71
    selected := selected }⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2)
    (n73 u74s v75s : Nat) (A73 U74 V75 : Fin 2)
    (p72 : Nat) (C72 : Fin 2)
    (p67 p68 : Nat) (K67 K68 : Fin 2)
    (p65 p66 : Nat) (K65 K66 : Fin 2) : Prop where
  prior : Terminal69SixSeventhNinthAncestry.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66
  columns : ∃ p69 p70 p71 : Nat, ∃ K69 K70 K71 : Fin 2,
    ColumnProfile width rows base p72 p69 p70 p71 K69 K70 K71
  selected : RemainingPort ((Q rows base 69).getD 6 0) (H rows base 69 7)
    ((Q rows base 70).getD 6 0) ((Q rows base 71).getD 6 0)
    (H rows base 71 7) ((Q rows base 72).getD 6 0)
  seventh69_values : (Q rows base 69).getD 6 0=5 ∨ (Q rows base 69).getD 6 0=6
  seventh72_values : (Q rows base 72).getD 6 0=6 ∨ (Q rows base 72).getD 6 0=8

theorem profile_original (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (x73 u72 : Fin 19)
    (B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2)
    (u74 v75 w76 r77 y78 z79 t0 p2 : Nat)
    (j0 j1 j2 j3 j4 : Fin 2)
    (b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2)
    (s69 u70 v71 w72 : Nat) (A69 B70 C71 D72 : Fin 2)
    (z0 y1 : Nat) (J0 J1 J2 J3 J4 A0 A1 : Fin 2)
    (n76 v77 v78 v79 : Nat) (A76 B77 C78 D79 : Fin 2)
    (n73 u74s v75s : Nat) (A73 U74 V75 : Fin 2)
    (p72 : Nat) (C72 : Fin 2)
    (p67 p68 : Nat) (K67 K68 : Fin 2)
    (p65 p66 : Nat) (K65 K66 : Fin 2) 
    (old : Terminal69SixSeventhNinthAncestry.OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66)
    (not_eight : (Q rows base 69).getD 6 0≠8) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  have no9 := old.prior.prior
  have root := no9.prior.prior.prior
  have incoming := root.prior.prior.columns
  have col := root.prior.columns.prior
  have hw7 : 7≤width := incoming.width_seven
  have s9 : s69=9 := root.prior.columns.s69_nine
  have u9 : u70=9 := col.selected.2.2.1
  have v12 : v71=12 := col.selected.2.2.2.2.1
  have entry69 : (Q rows base 69).take 6=[12,10,1,2,11,9] := by
    simpa only [s9] using col.q69
  have entry70 : (Q rows base 70).take 6=[5,1,3,5,2,9] := by
    simpa only [u9] using col.q70
  have entry71 : (Q rows base 71).take 6=[13,6,4,8,7,12] := by
    simpa only [v12] using col.q71
  have entry72 : (Q rows base 72).take 6=[7,13,8,16,15,4] := by
    have cropped := congrArg (List.take 6) incoming.q72
    simpa only [List.take_take] using cropped
  obtain ⟨p69,p70,p71,K69,K70,K71,newcol⟩ := profile_columns
    width rows hc base hb hw7 entry69 entry70 entry71 entry72
    p72 no9.p72value no9.predecessor_values not_eight
  have selected : RemainingPort ((Q rows base 69).getD 6 0) (H rows base 69 7)
      ((Q rows base 70).getD 6 0) ((Q rows base 71).getD 6 0)
      (H rows base 71 7) ((Q rows base 72).getD 6 0) := by
    simpa only [newcol.pvalue,newcol.uvalue,newcol.vvalue,newcol.wvalue,
      newcol.K69cut,newcol.K71cut] using newcol.selected
  have five_six := five_or_six _ _ _ _ _ _ selected
  have six_eight : (Q rows base 72).getD 6 0=6 ∨ (Q rows base 72).getD 6 0=8 := by
    rcases selected with five | six
    · exact Or.inl five.2.2.2.2.2
    · exact Or.inr six.2.2.2.2.2
  exact {
    prior := old
    columns := ⟨p69,p70,p71,K69,K70,K71,newcol⟩
    selected := selected
    seventh69_values := five_six
    seventh72_values := six_eight }

theorem caps_phase57_five_seventeen_four69two_seventh69_five_six_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
    ∃ x73 u72 : Fin 19,
    ∃ B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 : Fin 2,
    ∃ u74 v75 w76 r77 y78 z79 t0 p2 : Nat,
    ∃ j0 j1 j2 j3 j4 : Fin 2,
    ∃ b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 : Fin 2,
    ∃ s69 u70 v71 w72 : Nat, ∃ A69 B70 C71 D72 : Fin 2,
    ∃ z0 y1 : Nat, ∃ J0 J1 J2 J3 J4 A0 A1 : Fin 2,
    ∃ n76 v77 v78 v79 : Nat, ∃ A76 B77 C78 D79 : Fin 2,
    ∃ n73 u74s v75s : Nat, ∃ A73 U74 V75 : Fin 2,
    ∃ p72 : Nat, ∃ C72 : Fin 2,
    ∃ p67 p68 : Nat, ∃ K67 K68 : Fin 2,
    ∃ p65 p66 : Nat, ∃ K65 K66 : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,old⟩ :=
    Terminal69SixSeventhNinthAncestry.caps_phase57_five_seventeen_four69two_seventh69_six_ninth_profile
      width rows hc base hb hfive hseventeen hfifth hone htwo
  have not_eight := Terminal69EightSeventhEleventhClosed.caps_phase57_five_seventeen_four69two_seventh69_not_eight
    width rows hc base hb hfive hseventeen hfifth hone htwo
  have profile := profile_original width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h x73 u72 B74 C75 D76 E77 F78 G79 a72 a73 b74 c75 d76 e77 f78 g79 u74 v75 w76 r77 y78 z79 t0 p2 j0 j1 j2 j3 j4 b2 c3 d4 B2 C3 D4 p5 p6 p7 p8 a5 b6 c7 d8 e9 f10 s69 u70 v71 w72 A69 B70 C71 D72 z0 y1 J0 J1 J2 J3 J4 A0 A1 n76 v77 v78 v79 A76 B77 C78 D79 n73 u74s v75s A73 U74 V75 p72 C72 p67 p68 K67 K68 p65 p66 K65 K66 old not_eight
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩

theorem caps_phase57_five_seventeen_four69two_seventh69_five_six_port
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    RemainingPort ((Q rows base 69).getD 6 0) (H rows base 69 7)
      ((Q rows base 70).getD 6 0) ((Q rows base 71).getD 6 0)
      (H rows base 71 7) ((Q rows base 72).getD 6 0) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,x73,u72,B74,C75,D76,E77,F78,G79,a72,a73,b74,c75,d76,e77,f78,g79,u74,v75,w76,r77,y78,z79,t0,p2,j0,j1,j2,j3,j4,b2,c3,d4,B2,C3,D4,p5,p6,p7,p8,a5,b6,c7,d8,e9,f10,s69,u70,v71,w72,A69,B70,C71,D72,z0,y1,J0,J1,J2,J3,J4,A0,A1,n76,v77,v78,v79,A76,B77,C78,D79,n73,u74s,v75s,A73,U74,V75,p72,C72,p67,p68,K67,K68,p65,p66,K65,K66,profile⟩ :=
    caps_phase57_five_seventeen_four69two_seventh69_five_six_profile width rows hc base hb hfive hseventeen hfifth hone htwo
  exact profile.selected

theorem caps_phase57_five_seventeen_four69two_seventh69_five_or_six
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 6 0=5 ∨ (Q rows base 69).getD 6 0=6 := by
  exact five_or_six _ _ _ _ _ _
    (caps_phase57_five_seventeen_four69two_seventh69_five_six_port
      width rows hc base hb hfive hseventeen hfifth hone htwo)

#print axioms profile_columns
#print axioms profile_original
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_six_profile
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_six_port
#print axioms caps_phase57_five_seventeen_four69two_seventh69_five_or_six
end W20ScalarT240.Terminal69FiveSixSeventhRemaining
