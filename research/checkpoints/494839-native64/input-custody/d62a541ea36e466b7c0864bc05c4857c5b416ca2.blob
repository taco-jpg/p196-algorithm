import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineSixthAlgebra
import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineRefinedActual

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNineSixth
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
private abbrev take_value := p196FiveSeventeenIncomingValue

private theorem phase_lt (base s : Nat)
    (hb : base=0 ∨ base=80 ∨ base=160) (hs : s≤78) : base+s<240 := by
  rcases hb with rfl | rfl | rfl <;> omega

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

private theorem actual_hbound
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (s i : Nat) (hs : s≤78) : H rows base s i≤1 := by
  exact (edge_ports width (base+s) _ _
    (actual_edge width rows hc _ (phase_lt base s hb hs))).2.2.2.2.1 i

private theorem image_value (q model : List Nat) (n i : Nat) (hi : i<n)
    (hp : q.take n=model.take n) : q.getD i 0=model.getD i 0 := by
  have left := take_value q (model.take n) n i hi hp
  have right := take_value model (model.take n) n i hi rfl
  exact left.trans right.symm

structure Incoming65Profile (rows : List (List Nat)) (base : Nat)
    (p u v w y : Nat) (a b c d : Fin 2) : Prop where
  pval : p=(Q rows base 61).getD 6 0
  uval : u=(Q rows base 62).getD 6 0
  vval : v=(Q rows base 63).getD 6 0
  wval : w=(Q rows base 64).getD 6 0
  yval : y=(Q rows base 65).getD 5 0
  bounds : p≤18 ∧ u≤18 ∧ v≤18 ∧ w≤18 ∧ y≤18
  acut : a.val=H rows base 61 7
  bcut : b.val=H rows base 62 7
  ccut : c.val=H rows base 63 7
  dcut : d.val=H rows base 64 7
  q61 : (Q rows base 61).take 7=[7,8,12,14,13,8,p]
  q62 : (Q rows base 62).take 7=[15,17,5,10,7,17,u]
  q63 : (Q rows base 63).take 7=[7,14,13,6,8,15,v]
  q64 : (Q rows base 64).take 7=[15,9,7,13,17,10,w]
  q65 : (Q rows base 65).take 6=[5,17,11,12,9,y]
  forward61 : (Q rows base 62).take 7=(step 61 ((Q rows base 61).take 7) a.val).take 7
  forward62 : (Q rows base 63).take 7=(step 62 ((Q rows base 62).take 7) b.val).take 7
  forward63 : (Q rows base 64).take 7=(step 63 ((Q rows base 63).take 7) c.val).take 7
  forward64 : (Q rows base 65).take 6=(step 64 ((Q rows base 64).take 7) d.val).take 6
  images : u=seven62 p a.val ∧ v=seven63 u b.val ∧
    w=seven64 v c.val ∧ y=six65 w d.val
  source_link : (p+a.val)/10=0
  middle_link : (v+c.val)/10=0
  target_link : (y+H rows base 65 6)/10=0
  values : y∈[0,1,7,8,9]

theorem profile_incoming65
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 7≤width)
    (entry61 : (Q rows base 61).take 6=[7,8,12,14,13,8])
    (entry62 : (Q rows base 62).take 6=[15,17,5,10,7,17])
    (entry63 : (Q rows base 63).take 6=[7,14,13,6,8,15])
    (entry64 : (Q rows base 64).take 6=[15,9,7,13,17,10])
    (entry65 : (Q rows base 65).take 5=[5,17,11,12,9])
    (zero61 : H rows base 61 6=0) (zero63 : H rows base 63 6=0)
    (zero65 : H rows base 65 5=0) :
    ∃ p u v w y : Nat, ∃ a b c d : Fin 2,
      Incoming65Profile rows base p u v w y a b c d := by
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤7) hw
  let p := (Q rows base 61).getD 6 0
  let u := (Q rows base 62).getD 6 0
  let v := (Q rows base 63).getD 6 0
  let w := (Q rows base 64).getD 6 0
  let y := (Q rows base 65).getD 5 0
  have ext61 := actual_extend width rows hc base hb 61 6 (by decide) hw _ entry61
  have ext62 := actual_extend width rows hc base hb 62 6 (by decide) hw _ entry62
  have ext63 := actual_extend width rows hc base hb 63 6 (by decide) hw _ entry63
  have ext64 := actual_extend width rows hc base hb 64 6 (by decide) hw _ entry64
  have ext65 := actual_extend width rows hc base hb 65 5 (by decide) hw6 _ entry65
  have raw61 : (Q rows base 61).take 7=[7,8,12,14,13,8,p] := ext61.1
  have raw62 : (Q rows base 62).take 7=[15,17,5,10,7,17,u] := ext62.1
  have raw63 : (Q rows base 63).take 7=[7,14,13,6,8,15,v] := ext63.1
  have raw64 : (Q rows base 64).take 7=[15,9,7,13,17,10,w] := ext64.1
  have raw65 : (Q rows base 65).take 6=[5,17,11,12,9,y] := ext65.1
  obtain ⟨a,acut,out61⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 61 (by decide) (by decide) 7 (by decide) hw 7 (by decide)
  obtain ⟨b,bcut,out62⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 62 (by decide) (by decide) 7 (by decide) hw 7 (by decide)
  obtain ⟨c,ccut,out63⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 63 (by decide) (by decide) 7 (by decide) hw 7 (by decide)
  obtain ⟨d,dcut,out64⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 64 (by decide) (by decide) 7 (by decide) hw 6 (by decide)
  have ue : u=seven62 p a.val :=
    (image_value _ _ 7 6 (by decide) (by simpa only [raw61] using out61)).trans (image61 p a.val)
  have ve : v=seven63 u b.val :=
    (image_value _ _ 7 6 (by decide) (by simpa only [raw62] using out62)).trans (image62 u b.val)
  have we : w=seven64 v c.val :=
    (image_value _ _ 7 6 (by decide) (by simpa only [raw63] using out63)).trans (image63 v c.val)
  have ye : y=six65 w d.val :=
    (image_value _ _ 6 5 (by decide) (by simpa only [raw64] using out64)).trans (image64 w d.val)
  have rec61 := actual_link width rows hc base hb 61 6 (by decide) hw
  change H rows base 61 6=(p+H rows base 61 7)/10 at rec61
  change a.val=H rows base 61 7 at acut
  rw [←acut] at rec61
  have rec63 := actual_link width rows hc base hb 63 6 (by decide) hw
  change H rows base 63 6=(v+H rows base 63 7)/10 at rec63
  change c.val=H rows base 63 7 at ccut
  rw [←ccut] at rec63
  have rec65 := actual_link width rows hc base hb 65 5 (by decide) hw6
  change H rows base 65 5=(y+H rows base 65 6)/10 at rec65
  have chosen := incoming65_values u v w y b.val c.val d.val (H rows base 65 6)
    ext62.2 (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) (actual_hbound width rows hc base hb 65 6 (by decide))
    ve we ye (rec63.symm.trans zero63) (rec65.symm.trans zero65)
  exact ⟨p,u,v,w,y,a,b,c,d,{
    pval := rfl
    uval := rfl
    vval := rfl
    wval := rfl
    yval := rfl
    bounds := ⟨ext61.2,ext62.2,ext63.2,ext64.2,ext65.2⟩
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    q61 := raw61
    q62 := raw62
    q63 := raw63
    q64 := raw64
    q65 := raw65
    forward61 := out61
    forward62 := out62
    forward63 := out63
    forward64 := out64
    images := ⟨ue,ve,we,ye⟩
    source_link := rec61.symm.trans zero61
    middle_link := rec63.symm.trans zero63
    target_link := rec65.symm.trans zero65
    values := chosen }⟩

structure TwoColumnProfile (rows : List (List Nat)) (base : Nat)
    (y n l z q : Nat) (e f g h : Fin 2) : Prop where
  yval : y=(Q rows base 65).getD 5 0
  nval : n=(Q rows base 66).getD 5 0
  lval : l=(Q rows base 67).getD 5 0
  zval : z=(Q rows base 68).getD 5 0
  qval : q=(Q rows base 69).getD 4 0
  bounds : y≤18 ∧ n≤18 ∧ l≤18 ∧ z≤18 ∧ q≤18
  ecut : e.val=H rows base 65 6
  fcut : f.val=H rows base 66 6
  gcut : g.val=H rows base 67 6
  hcut : h.val=H rows base 68 6
  q65 : (Q rows base 65).take 6=[5,17,11,12,9,y]
  q66 : (Q rows base 66).take 6=[11,15,4,5,9,n]
  q67 : (Q rows base 67).take 6=[11,8,10,9,15,l]
  q68 : (Q rows base 68).take 6=[3,18,1,0,11,z]
  q69 : (Q rows base 69).take 5=[12,10,1,2,q]
  forward65 : (Q rows base 66).take 6=(step 65 ((Q rows base 65).take 6) e.val).take 6
  forward66 : (Q rows base 67).take 6=(step 66 ((Q rows base 66).take 6) f.val).take 6
  forward67 : (Q rows base 68).take 6=(step 67 ((Q rows base 67).take 6) g.val).take 6
  forward68 : (Q rows base 69).take 5=(step 68 ((Q rows base 68).take 6) h.val).take 5
  images : n=six66 y e.val ∧ l=six67 n f.val ∧
    z=six68 l g.val ∧ q=five69 z h.val
  source_link : (y+e.val)/10=0
  first_link : (n+f.val)/10=1
  middle_link : (l+g.val)/10=0
  not_three : q≠3
  eight : q=8 → y=8 ∧ e.val=0 ∧ n=17 ∧ l=7 ∧ g.val=0 ∧ z=15 ∧ H rows base 68 5=1

theorem profile_two_column
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160) (hw : 6≤width)
    (a0 b0 c0 d0 : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNine.ActualProfile rows base a0 b0 c0 d0)
    (two : (Q rows base 69).getD 3 0=2)
    (small : (Q rows base 65).getD 5 0∈[0,1,7,8,9]) :
    ∃ y n l z q : Nat, ∃ e f g h : Fin 2,
      TwoColumnProfile rows base y n l z q e f g h := by
  have bc : b0.val=1 ∧ c0.val=0 := by
    rcases old.ports with one | twoPort
    · have bad : (1 : Nat)=2 := one.2.2.symm.trans two
      cases bad
    · exact ⟨twoPort.1,twoPort.2.1⟩
  have zero65 : H rows base 65 5=0 := old.acut.symm.trans old.source_zero
  have one66 : H rows base 66 5=1 := old.bcut.symm.trans bc.1
  have zero67 : H rows base 67 5=0 := old.ccut.symm.trans bc.2
  have entry67 : (Q rows base 67).take 5=[11,8,10,9,15] := by
    simpa only [bc.1] using old.q67
  have entry68 : (Q rows base 68).take 5=[3,18,1,0,11] := by
    simpa only [bc.1,bc.2,Terminal65SeventeenElevenTwelveNine.fifth68] using old.q68
  have model69 : Terminal65SeventeenElevenTwelveNine.fourth69 b0.val c0.val d0.val=2 :=
    (take_value _ _ 4 3 (by decide) old.q69).symm.trans two
  have entry69 : (Q rows base 69).take 4=[12,10,1,2] := by
    simpa only [model69] using old.q69
  let y := (Q rows base 65).getD 5 0
  let n := (Q rows base 66).getD 5 0
  let l := (Q rows base 67).getD 5 0
  let z := (Q rows base 68).getD 5 0
  let q := (Q rows base 69).getD 4 0
  have ext65 := actual_extend width rows hc base hb 65 5 (by decide) hw _ old.q65
  have ext66 := actual_extend width rows hc base hb 66 5 (by decide) hw _ old.q66
  have ext67 := actual_extend width rows hc base hb 67 5 (by decide) hw _ entry67
  have ext68 := actual_extend width rows hc base hb 68 5 (by decide) hw _ entry68
  have ext69 := actual_extend width rows hc base hb 69 4 (by decide)
    (Nat.le_trans (by decide : 5≤6) hw) _ entry69
  have raw65 : (Q rows base 65).take 6=[5,17,11,12,9,y] := ext65.1
  have raw66 : (Q rows base 66).take 6=[11,15,4,5,9,n] := ext66.1
  have raw67 : (Q rows base 67).take 6=[11,8,10,9,15,l] := ext67.1
  have raw68 : (Q rows base 68).take 6=[3,18,1,0,11,z] := ext68.1
  have raw69 : (Q rows base 69).take 5=[12,10,1,2,q] := ext69.1
  obtain ⟨e,ecut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨f,fcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨g,gcut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide) 6 (by decide) hw 6 (by decide)
  obtain ⟨h,hcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide) 6 (by decide) hw 5 (by decide)
  have ne : n=six66 y e.val :=
    (image_value _ _ 6 5 (by decide) (by simpa only [raw65] using out65)).trans (image65 y e.val)
  have le : l=six67 n f.val :=
    (image_value _ _ 6 5 (by decide) (by simpa only [raw66] using out66)).trans (image66 n f.val)
  have ze : z=six68 l g.val :=
    (image_value _ _ 6 5 (by decide) (by simpa only [raw67] using out67)).trans (image67 l g.val)
  have qe : q=five69 z h.val :=
    (image_value _ _ 5 4 (by decide) (by simpa only [raw68] using out68)).trans (image68 z h.val)
  have rec65 := actual_link width rows hc base hb 65 5 (by decide) hw
  change H rows base 65 5=(y+H rows base 65 6)/10 at rec65
  change e.val=H rows base 65 6 at ecut
  rw [←ecut] at rec65
  have rec66 := actual_link width rows hc base hb 66 5 (by decide) hw
  change H rows base 66 5=(n+H rows base 66 6)/10 at rec66
  change f.val=H rows base 66 6 at fcut
  rw [←fcut] at rec66
  have rec67 := actual_link width rows hc base hb 67 5 (by decide) hw
  change H rows base 67 5=(l+H rows base 67 6)/10 at rec67
  change g.val=H rows base 67 6 at gcut
  rw [←gcut] at rec67
  have source := rec65.symm.trans zero65
  have first := rec66.symm.trans one66
  have middle := rec67.symm.trans zero67
  have chosen := incoming69_ports y e.val n f.val l g.val z h.val q small
    (Nat.le_of_lt_succ e.isLt) (Nat.le_of_lt_succ f.isLt)
    (Nat.le_of_lt_succ g.isLt) (Nat.le_of_lt_succ h.isLt)
    ne le ze qe source first middle
  have rec68 := actual_link width rows hc base hb 68 5 (by decide) hw
  change H rows base 68 5=(z+H rows base 68 6)/10 at rec68
  change h.val=H rows base 68 6 at hcut
  rw [←hcut] at rec68
  have eight : q=8 → y=8 ∧ e.val=0 ∧ n=17 ∧ l=7 ∧ g.val=0 ∧ z=15 ∧ H rows base 68 5=1 := by
    intro q8
    have data := chosen.2 q8
    exact ⟨data.1,data.2.1,data.2.2.1,data.2.2.2.1,data.2.2.2.2.1,
      data.2.2.2.2.2.1,rec68.trans data.2.2.2.2.2.2⟩
  exact ⟨y,n,l,z,q,e,f,g,h,{
    yval := rfl
    nval := rfl
    lval := rfl
    zval := rfl
    qval := rfl
    bounds := ⟨ext65.2,ext66.2,ext67.2,ext68.2,ext69.2⟩
    ecut := ecut
    fcut := fcut
    gcut := gcut
    hcut := hcut
    q65 := raw65
    q66 := raw66
    q67 := raw67
    q68 := raw68
    q69 := raw69
    forward65 := out65
    forward66 := out66
    forward67 := out67
    forward68 := out68
    images := ⟨ne,le,ze,qe⟩
    source_link := source
    first_link := first
    middle_link := middle
    not_three := chosen.1
    eight := eight }⟩

theorem profile_sources
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineRefined.OriginalProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h) :
    8≤width ∧
    (Q rows base 61).take 6=[7,8,12,14,13,8] ∧
    (Q rows base 62).take 6=[15,17,5,10,7,17] ∧
    (Q rows base 63).take 6=[7,14,13,6,8,15] ∧
    (Q rows base 64).take 6=[15,9,7,13,17,10] ∧
    H rows base 61 6=0 ∧ H rows base 63 6=0 := by
  have closed : Terminal57FiveSeventeenFifthSeventeenElevenClosed.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h :=
    old.prior.prior.prior
  have incoming : Terminal57FiveSeventeenIncoming.ActualProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma :=
    closed.prior.prior.prior.prior.prior.prior.prior
  have hw8 : 8≤width := incoming.prior.width_eight
  have hw6 : 6≤width := Nat.le_trans (by decide : 6≤8) hw8
  have rec65 := actual_link width rows hc base hb 65 4 (by decide)
    (Nat.le_trans (by decide : 5≤8) hw8)
  have value65 : (Q rows base 65).getD 4 0=9 :=
    take_value _ _ 5 4 (by decide) old.prior.source65
  have source65zero : H rows base 65 5=0 := old.prior.source65cut5
  rw [value65,source65zero] at rec65
  have zero65 : H rows base 65 4=0 := rec65
  obtain ⟨x,a61,b62,c63,d64,y61,u62,v63,w64,q65,E,F,G,J,column⟩ := old.prior.prior.column
  have forced := Terminal61EightTwelveFourteenThirteenSixth.profile_low65_zero
    width rows hc base hb hw6 x a61 b62 c63 d64 y61 u62 v63 w64 q65 E F G J column zero65
  have az : a61.val=0 := by
    rcases column.fifth65 with low | high
    · exact low.1
    · have bad : (0 : Nat)=1 := zero65.symm.trans high.2.2.2
      cases bad
  have co : c63.val=1 := by
    rcases column.ports with low | high
    · exact low.2.1
    · have bad : (0 : Nat)=1 := az.symm.trans high.1
      cases bad
  have xx : x=(13 : Fin 16) := Fin.ext column.x_thirteen
  have aa : a61=(0 : Fin 2) := Fin.ext az
  have cc : c63=(1 : Fin 2) := Fin.ext co
  have models := Terminal61EightTwelveFourteenThirteenSixth.rows_low b62 d64
  have q61 : (Q rows base 61).take 6=[7,8,12,14,13,8] := by
    simpa only [forced.1] using column.q61
  have q62 : (Q rows base 62).take 6=[15,17,5,10,7,17] := by
    simpa only [xx,aa,models.1,forced.2.2.2.1,List.cons_append,List.nil_append] using column.q62
  have q63 : (Q rows base 63).take 6=[7,14,13,6,8,15] := by
    simpa only [xx,aa,models.2.1,forced.2.2.2.2.1,List.cons_append,List.nil_append] using column.q63
  have q64 : (Q rows base 64).take 6=[15,9,7,13,17,10] := by
    simpa only [xx,aa,cc,models.2.2.1,forced.2.2.2.2.2.1,List.cons_append,List.nil_append] using column.q64
  exact ⟨hw8,q61,q62,q63,q64,column.Ecut.symm.trans forced.2.1,
    column.Gcut.symm.trans forced.2.2.1⟩

structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal65SeventeenElevenTwelveNineRefined.OriginalProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  width_eight : 8≤width
  incoming65 : ∃ p61 u62 v63 w64 y65 : Nat, ∃ a61 b62 c63 d64 : Fin 2,
    Incoming65Profile rows base p61 u62 v63 w64 y65 a61 b62 c63 d64
  sixth65_values : (Q rows base 65).getD 5 0∈[0,1,7,8,9]
  two_column : (Q rows base 69).getD 3 0=2 →
    ∃ y65 n66 l67 z68 q69 : Nat, ∃ e65 f66 g67 h68 : Fin 2,
      TwoColumnProfile rows base y65 n66 l67 z68 q69 e65 f66 g67 h68

theorem profile_next
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2)
    (old : Terminal65SeventeenElevenTwelveNineRefined.OriginalProfile
      width rows base m y v z u r s k A B a b e alpha beta gamma f g h) :
    OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  have source := profile_sources width rows hc base hb m y v z u r s k
    A B a b e alpha beta gamma f g h old
  have hw8 := source.1
  obtain ⟨p61,u62,v63,w64,y65,a61,b62,c63,d64,incoming⟩ :=
    profile_incoming65 width rows hc base hb (Nat.le_trans (by decide : 7≤8) hw8)
      source.2.1 source.2.2.1 source.2.2.2.1 source.2.2.2.2.1 old.prior.source65
      source.2.2.2.2.2.1 source.2.2.2.2.2.2 old.prior.source65cut5
  have small : (Q rows base 65).getD 5 0∈[0,1,7,8,9] := by
    simpa only [incoming.yval] using incoming.values
  have two : (Q rows base 69).getD 3 0=2 →
      ∃ y65 n66 l67 z68 q69 : Nat, ∃ e65 f66 g67 h68 : Fin 2,
        TwoColumnProfile rows base y65 n66 l67 z68 q69 e65 f66 g67 h68 := by
    intro fourTwo
    obtain ⟨a0,b0,c0,d0,future⟩ := old.future
    exact profile_two_column width rows hc base hb (Nat.le_trans (by decide : 6≤8) hw8)
      a0 b0 c0 d0 future.prior fourTwo small
  exact {
    prior := old
    width_eight := hw8
    incoming65 := ⟨p61,u62,v63,w64,y65,a61,b62,c63,d64,incoming⟩
    sixth65_values := small
    two_column := two }

theorem caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,old⟩ :=
    Terminal65SeventeenElevenTwelveNineRefined.caps_phase57_five_seventeen_fifth_seventeen_third69_one_refined_profile
      width rows hc base hb hfive hseventeen hfifth hone
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,
    profile_next width rows hc base hb m y v z u r s k A B a b e alpha beta gamma f g h old⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_values
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1) :
    (Q rows base 65).getD 5 0∈[0,1,7,8,9] := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_profile
      width rows hc base hb hfive hseventeen hfifth hone
  exact p.sixth65_values

theorem caps_phase57_five_seventeen_fifth_seventeen_four69two_fifth_not_three
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2) :
    (Q rows base 69).getD 4 0≠3 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_profile
      width rows hc base hb hfive hseventeen hfifth hone
  obtain ⟨y65,n66,l67,z68,q69,e65,f66,g67,h68,column⟩ := p.two_column htwo
  simpa only [column.qval] using column.not_three

theorem caps_phase57_five_seventeen_fifth_seventeen_four69two_eight_rows
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1)
    (htwo : (Q rows base 69).getD 3 0=2)
    (height : (Q rows base 69).getD 4 0=8) :
    (Q rows base 65).take 6=[5,17,11,12,9,8] ∧ H rows base 65 6=0 ∧
    (Q rows base 66).take 6=[11,15,4,5,9,17] ∧
    (Q rows base 67).take 6=[11,8,10,9,15,7] ∧ H rows base 67 6=0 ∧
    (Q rows base 68).take 6=[3,18,1,0,11,15] ∧ H rows base 68 5=1 := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_profile
      width rows hc base hb hfive hseventeen hfifth hone
  obtain ⟨y65,n66,l67,z68,q69,e65,f66,g67,h68,column⟩ := p.two_column htwo
  have chosen := column.eight (column.qval.trans height)
  refine ⟨?_,column.ecut.symm.trans chosen.2.1,?_,?_,
    column.gcut.symm.trans chosen.2.2.2.2.1,?_,chosen.2.2.2.2.2.2⟩
  · simpa only [chosen.1] using column.q65
  · simpa only [chosen.2.2.1] using column.q66
  · simpa only [chosen.2.2.2.1] using column.q67
  · simpa only [chosen.2.2.2.2.2.1] using column.q68

#print axioms profile_incoming65
#print axioms profile_two_column
#print axioms profile_sources
#print axioms profile_next
#print axioms caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_third69_one_sixth65_values
#print axioms caps_phase57_five_seventeen_fifth_seventeen_four69two_fifth_not_three
#print axioms caps_phase57_five_seventeen_fifth_seventeen_four69two_eight_rows
end W20ScalarT240.Terminal65SeventeenElevenTwelveNineSixth
