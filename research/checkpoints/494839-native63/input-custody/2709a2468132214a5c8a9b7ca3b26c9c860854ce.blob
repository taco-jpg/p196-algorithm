import P196.W20ScalarT240.Terminal65SeventeenElevenTwelveNineAlgebra
import P196.W20ScalarT240.Terminal61EightTwelveFourteenThirteenSixthActual
import P196.W20ScalarT240.Terminal69OneFourthActual
import P196.W20ScalarT240.Terminal73SeventeenEighteenClosedActual

namespace W20ScalarT240.Terminal65SeventeenElevenTwelveNine
open ExceptionalPrefix ColumnNormalization Terminal76Boundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

abbrev Q (rows : List (List Nat)) (base s : Nat) : List Nat := rows.getD (base+s) []
abbrev H (rows : List (List Nat)) (base s i : Nat) : Nat :=
  highCarryAt (Q rows base s) (scalarCarry (base+s)) i

private abbrev take_value := p196FiveSeventeenIncomingValue

/-- The four new cut5 inlets, all four actual images, and the full accepted
69-to-73 history are retained. The 69 cut4 inlets live inside later69. -/
structure ActualProfile (rows : List (List Nat)) (base : Nat) (a b c d : Fin 2) : Prop where
  acut : a.val=H rows base 65 5
  bcut : b.val=H rows base 66 5
  ccut : c.val=H rows base 67 5
  dcut : d.val=H rows base 68 5
  source_zero : a.val=0
  q65 : (Q rows base 65).take 5=[5,17,11,12,9]
  q66 : (Q rows base 66).take 5=[11,15,4,5,9]
  q67 : (Q rows base 67).take 5=[11,8,10,9,14+b.val]
  q68 : (Q rows base 68).take 5=[3,18,1,0,fifth68 b.val c.val]
  q69 : (Q rows base 69).take 4=[12,10,1,fourth69 b.val c.val d.val]
  forward65 : (Q rows base 66).take 5=(step 65 ((Q rows base 65).take 5) a.val).take 5
  forward66 : (Q rows base 67).take 5=(step 66 ((Q rows base 66).take 5) b.val).take 5
  forward67 : (Q rows base 68).take 5=(step 67 ((Q rows base 67).take 5) c.val).take 5
  forward68 : (Q rows base 69).take 4=(step 68 ((Q rows base 68).take 5) d.val).take 4
  later69 : ∃ w : Fin 19, ∃ A B C D : Fin 2,
    Terminal69OneFourth.ActualProfile rows base w A B C D
  ports :
    (b.val=0 ∧ c.val=1 ∧ (Q rows base 69).getD 3 0=1) ∨
    (b.val=1 ∧ c.val=0 ∧ (Q rows base 69).getD 3 0=2)
  future73 :
    ((Q rows base 69).getD 3 0=1 ∧ (Q rows base 73).getD 2 0∈[9,10,11,12]) ∨
    ((Q rows base 69).getD 3 0=2 ∧ (Q rows base 73).getD 2 0∈[13,14,15,16])

theorem caps_phase65_seventeen_eleven_twelve_nine_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,17,11,12,9])
    (zero : H rows base 65 5=0) :
    ∃ a b c d : Fin 2, ActualProfile rows base a b c d := by
  have hw : 5≤width := caps_width_five width rows hc
  obtain ⟨a,acut,out65⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 65 (by decide) (by decide)
      5 (by decide) hw 5 (by decide)
  have az : a.val=0 := acut.trans zero
  have raw66 : (Q rows base 66).take 5=[11,15,4,5,9] := by
    calc
      _ = (step 65 [5,17,11,12,9] 0).take 5 := by
        simpa only [entry,az] using out65
      _ = [11,15,4,5,9] := image65
  obtain ⟨b,bcut,out66⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 66 (by decide) (by decide)
      5 (by decide) hw 5 (by decide)
  have raw67 : (Q rows base 67).take 5=[11,8,10,9,14+b.val] := by
    calc
      _ = (step 66 [11,15,4,5,9] b.val).take 5 := by
        simpa only [raw66] using out66
      _ = [11,8,10,9,14+b.val] := image66 b.val (Nat.le_of_lt_succ b.isLt)
  obtain ⟨c,ccut,out67⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 67 (by decide) (by decide)
      5 (by decide) hw 5 (by decide)
  have raw68 : (Q rows base 68).take 5=[3,18,1,0,fifth68 b.val c.val] := by
    calc
      _ = (step 67 [11,8,10,9,14+b.val] c.val).take 5 := by
        simpa only [raw67] using out67
      _ = [3,18,1,0,fifth68 b.val c.val] :=
        image67 b.val c.val (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
  obtain ⟨d,dcut,out68⟩ := Terminal73ThirdLower.late_forward
    width rows hc base hb 68 (by decide) (by decide)
      5 (by decide) hw 4 (by decide)
  have raw69 : (Q rows base 69).take 4=[12,10,1,fourth69 b.val c.val d.val] := by
    calc
      _ = (step 68 [3,18,1,0,fifth68 b.val c.val] d.val).take 4 := by
        simpa only [raw68] using out68
      _ = [12,10,1,fourth69 b.val c.val d.val] :=
        image68 b.val c.val d.val (Nat.le_of_lt_succ b.isLt)
          (Nat.le_of_lt_succ c.isLt) (Nat.le_of_lt_succ d.isLt)
  have entry69 : (Q rows base 69).take 3=[12,10,1] := by
    have cropped := congrArg (fun q : List Nat => q.take 3) raw69
    simpa only [List.take_take] using cropped
  have value69 : (Q rows base 69).getD 3 0=fourth69 b.val c.val d.val :=
    take_value _ _ 4 3 (by decide) raw69
  obtain ⟨w,A,B,C,D,later⟩ := Terminal69OneFourth.caps_phase69_one_fourth_profile
    width rows hc base hb entry69
  have value73 : (Q rows base 73).getD 2 0=
      (Terminal69OneFourth.row73 w A B C D).getD 2 0 :=
    take_value _ _ 3 2 (by decide) later.q73
  have relation : Terminal69OneFourth.Selected
      ((Q rows base 69).getD 3 0) ((Q rows base 73).getD 2 0) := by
    simpa only [later.wval,←value73] using later.selected
  have allowed : (Q rows base 69).getD 3 0∈[0,1,2,3,5,6,7] :=
    Terminal69OneFourth.source_values _ _ relation
  have notThree : (Q rows base 69).getD 3 0≠3 := by
    intro three
    have selectedThree : Terminal69OneFourth.Selected 3 ((Q rows base 73).getD 2 0) := by
      simpa only [three] using relation
    have seventeen := three_future _ selectedThree
    have excluded := Terminal73SeventeenEighteenClosed.caps_phase73_third_not_seventeen_eighteen
      width rows hc base hb
    exact excluded (List.mem_cons.mpr (Or.inl seventeen))
  have chosen := selected b.val c.val d.val ((Q rows base 69).getD 3 0)
    (Nat.le_of_lt_succ b.isLt) (Nat.le_of_lt_succ c.isLt)
    (Nat.le_of_lt_succ d.isLt) value69 allowed notThree
  have values : (Q rows base 69).getD 3 0=1 ∨ (Q rows base 69).getD 3 0=2 := by
    rcases chosen with one | two
    · exact Or.inl one.2.2
    · exact Or.inr two.2.2
  exact ⟨a,b,c,d,{
    acut := acut
    bcut := bcut
    ccut := ccut
    dcut := dcut
    source_zero := az
    q65 := entry
    q66 := raw66
    q67 := raw67
    q68 := raw68
    q69 := raw69
    forward65 := out65
    forward66 := out66
    forward67 := out67
    forward68 := out68
    later69 := ⟨w,A,B,C,D,later⟩
    ports := chosen
    future73 := small_future _ _ values relation }⟩

theorem caps_phase65_seventeen_eleven_twelve_nine_future69
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (entry : (Q rows base 65).take 5=[5,17,11,12,9])
    (zero : H rows base 65 5=0) :
    (Q rows base 69).getD 3 0∈[1,2] ∧
    ((H rows base 66 5=0 ∧ H rows base 67 5=1 ∧ (Q rows base 69).getD 3 0=1) ∨
     (H rows base 66 5=1 ∧ H rows base 67 5=0 ∧ (Q rows base 69).getD 3 0=2)) := by
  obtain ⟨a,b,c,d,p⟩ := caps_phase65_seventeen_eleven_twelve_nine_profile
    width rows hc base hb entry zero
  have values : (Q rows base 69).getD 3 0∈[1,2] := by
    rcases p.ports with one | two
    · exact List.mem_cons.mpr (Or.inl one.2.2)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl two.2.2)))
  exact ⟨values,by simpa only [p.bcut,p.ccut] using p.ports⟩

/-- The unchanged original57 caller retains its complete earlier54-to-69
profile. The third69=1 condition is an actual coordinate equality. -/
structure OriginalProfile (width : Nat) (rows : List (List Nat)) (base : Nat)
    (m y v z u r s k : Fin 19) (A B a b e alpha beta gamma f g h : Fin 2) : Prop where
  prior : Terminal61EightTwelveFourteenThirteenSixth.OriginalProfile
    width rows base m y v z u r s k A B a b e alpha beta gamma f g h
  source65 : (Q rows base 65).take 5=[5,17,11,12,9]
  source65cut5 : H rows base 65 5=0
  future : ∃ a65 b66 c67 d68 : Fin 2, ActualProfile rows base a65 b66 c67 d68

theorem caps_phase57_five_seventeen_fifth_seventeen_third69_one_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1) :
    ∃ m y v z u r s k : Fin 19, ∃ A B a b e alpha beta gamma f g h : Fin 2,
      OriginalProfile width rows base m y v z u r s k A B a b e alpha beta gamma f g h := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    Terminal61EightTwelveFourteenThirteenSixth.caps_phase57_five_seventeen_fifth_seventeen_sixth_profile
      width rows hc base hb hfive hseventeen hfifth
  obtain ⟨x,a61,b62,c63,d64,y61,u62,v63,w64,q65,E,F,G,J,column⟩ := p.column
  have source := incoming_one ((Q rows base 65).getD 3 0)
    (H rows base 65 4) ((Q rows base 69).getD 2 0) column.prior.ports69 hone
  have ports61 := edge_ports width (base+61) _ _
    (p196LateLowerEdge width rows hc _
      (by rcases hb with rfl | rfl | rfl <;> decide))
  have len61 : (Q rows base 61).length=width := ports61.1
  have hw6 : 6≤width := by
    have length := congrArg List.length column.q61
    simp only [List.length_take,len61,List.length_cons,List.length_nil] at length
    omega
  have forced := Terminal61EightTwelveFourteenThirteenSixth.profile_low65_zero
    width rows hc base hb hw6 x a61 b62 c63 d64
      y61 u62 v63 w64 q65 E F G J column source.2
  have entry : (Q rows base 65).take 5=[5,17,11,12,9] := forced.2.2.2.2.2.2.1
  have zero : H rows base 65 5=0 := forced.2.2.2.2.2.2.2
  obtain ⟨a65,b66,c67,d68,future⟩ := caps_phase65_seventeen_eleven_twelve_nine_profile
    width rows hc base hb entry zero
  exact ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,{
    prior := p
    source65 := entry
    source65cut5 := zero
    future := ⟨a65,b66,c67,d68,future⟩ }⟩

theorem caps_phase57_five_seventeen_fifth_seventeen_third69_one_ports
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (base : Nat) (hb : base=0 ∨ base=80 ∨ base=160)
    (hfive : (Q rows base 57).getD 2 0=5)
    (hseventeen : (Q rows base 57).getD 3 0=17)
    (hfifth : (Q rows base 57).getD 4 0=17)
    (hone : (Q rows base 69).getD 2 0=1) :
    (Q rows base 69).getD 3 0∈[1,2] ∧
      (((Q rows base 69).getD 3 0=1 ∧ (Q rows base 73).getD 2 0∈[9,10,11,12]) ∨
       ((Q rows base 69).getD 3 0=2 ∧ (Q rows base 73).getD 2 0∈[13,14,15,16])) := by
  obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,alpha,beta,gamma,f,g,h,p⟩ :=
    caps_phase57_five_seventeen_fifth_seventeen_third69_one_profile
      width rows hc base hb hfive hseventeen hfifth hone
  obtain ⟨a65,b66,c67,d68,future⟩ := p.future
  have values : (Q rows base 69).getD 3 0∈[1,2] := by
    rcases future.ports with one | two
    · exact List.mem_cons.mpr (Or.inl one.2.2)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl two.2.2)))
  exact ⟨values,future.future73⟩

#print axioms caps_phase65_seventeen_eleven_twelve_nine_profile
#print axioms caps_phase65_seventeen_eleven_twelve_nine_future69
#print axioms caps_phase57_five_seventeen_fifth_seventeen_third69_one_profile
#print axioms caps_phase57_five_seventeen_fifth_seventeen_third69_one_ports
end W20ScalarT240.Terminal65SeventeenElevenTwelveNine
