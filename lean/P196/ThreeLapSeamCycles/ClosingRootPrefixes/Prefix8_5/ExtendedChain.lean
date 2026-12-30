import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.SixEdges
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.TwelveEdges.Core

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges N228ClosingPrefix856TenEdges
open N228ClosingPrefix856TwelveEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Eight actual incoming edges for the whole leading pair8,5 force4,7.
The moving-boundary length premise comes from the same phase73 word. -/
theorem literal_eight_closing_prefix85_source (A B P R U V W Z T : List Nat)
    (h68 : Accept closing68 A B) (h69 : Accept f3 B P)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z) (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ F, P=4::7::F := by
  obtain ⟨c,E,b,D,hU,bE,hc,hV,bD,hlo,hhi,hB0,hB1⟩ :=
    literal_six_closing_prefix85_source P R U V W Z T h70 h71 h72 h73 h74 h75
  have hwV : 4≤V.length := by
    rw [hV]
    simp only [List.length_cons]
    omega
  have hn68 := accepted_length closing68 A B (by decide) h68
  have hn69 := accepted_length f3 B P (by decide) h69
  have hn70 := accepted_length closing70 P R (by decide) h70
  have hn71 := accepted_length closing71 R U (by decide) h71
  have hn72 := accepted_length closing72 U V (by decide) h72
  have hwA : 3≤A.length := by omega
  have h71' : Accept closing71 R (1::4::c::E) := by
    simpa only [hU] using h71
  obtain ⟨F,hR⟩ := phase71_prefix14_preimage R (c::E) h71'
  have h70' : Accept closing70 P (10::11::F) := by
    simpa only [hR] using h70
  obtain ⟨a,b,G,hP,ha,hb⟩ := phase70_prefix1011_preimage P F h70'
  have h69' : Accept f3 B (a::b::G) := by
    simpa only [hP] using h69
  obtain ⟨rfl,rfl⟩ := literal_68_69_pair A B G a b hwA ha hb h68 h69'
  exact ⟨G,hP⟩

/-- Ten actual incoming edges force7,13,18 in the same phase68 source.
Every scalar inverse and exclusion used here is already accepted. -/
theorem literal_ten_closing_prefix85_source (A B C D P R U V W Z T : List Nat)
    (h66 : Accept f8 A B) (h67 : Accept f1 B C)
    (h68 : Accept closing68 C D) (h69 : Accept f3 D P)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z) (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ E, C=7::13::18::E := by
  obtain ⟨c,E,b,F,hU,bE,hc,hV,bF,hlo,hhi,hF0,hF1⟩ :=
    literal_six_closing_prefix85_source P R U V W Z T h70 h71 h72 h73 h74 h75
  have hwV : 4≤V.length := by
    rw [hV]
    simp only [List.length_cons]
    omega
  have hn68 := accepted_length closing68 C D (by decide) h68
  have hn69 := accepted_length f3 D P (by decide) h69
  have hn70 := accepted_length closing70 P R (by decide) h70
  have hn71 := accepted_length closing71 R U (by decide) h71
  have hn72 := accepted_length closing72 U V (by decide) h72
  have hwC : 3≤C.length := by omega
  obtain ⟨G,hP⟩ := literal_eight_closing_prefix85_source
    C D P R U V W Z T h68 h69 h70 h71 h72 h73 h74 h75
  have h69' : Accept f3 D (4::7::G) := by
    simpa only [hP] using h69
  obtain ⟨H,hD⟩ := phase69_prefix47_preimage D G h69'
  have h68' : Accept closing68 C (11::13::H) := by
    simpa only [hD] using h68
  rcases phase68_prefix1113_preimage C H hwC h68' with ⟨J,hC⟩ | ⟨J,hC⟩
  · have h67' : Accept f1 B (7::4::J) := by
      simpa only [hC] using h67
    exact False.elim (literal_66_67_no_prefix74 A B J h66 h67')
  · exact ⟨J,hC⟩

/-- Twelve incoming edges for the whole pair8,5 retain the phase64/65
suffix carries and rule out phase66 head14 by the actual phase64 bound. -/
theorem literal_twelve_closing_prefix85_sources
    (X Y A B C D P R U V W Z T : List Nat)
    (h64 : Accept closing64 X Y) (h65 : Accept closing65 Y A)
    (h66 : Accept f8 A B) (h67 : Accept f1 B C)
    (h68 : Accept closing68 C D) (h69 : Accept f3 D P)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ A65 A66, Y=12::A65 ∧ exitCarry A65.reverse 0=1 ∧ A=5::A66 ∧
      ((∃ A64, X=9::A64 ∧ exitCarry A64.reverse 1=0) ∨
       ∃ A64, X=18::A64) := by
  obtain ⟨E,hC⟩ := literal_ten_closing_prefix85_source
    A B C D P R U V W Z T h66 h67 h68 h69 h70 h71 h72 h73 h74 h75
  have h67' : Accept f1 B (7::13::18::E) := by
    rw [←hC]
    exact h67
  obtain ⟨F,hB⟩ := phase67_head7_preimage B (13::18::E) h67'
  have h66' : Accept f8 A (13::F) := by
    rw [←hB]
    exact h66
  have hA5 : ∃ A66, A=5::A66 := by
    rcases phase66_head13_preimage A F h66' with h5|⟨G,h14⟩
    · exact h5
    · have h65' : Accept closing65 Y (14::G) := by
        rw [←h14]
        exact h65
      obtain ⟨H,hY⟩ := phase65_head14_preimage Y G h65'
      have h64' : Accept closing64 X (17::H) := by
        rw [←hY]
        exact h64
      have hb := phase64_head_bound X H 17 h64'
      omega
  obtain ⟨A66,hA⟩ := hA5
  have h65' : Accept closing65 Y (5::A66) := by
    rw [←hA]
    exact h65
  obtain ⟨A65,hY,hk⟩ := phase65_head5_preimage Y A66 h65'
  have h64' : Accept closing64 X (12::A65) := by
    rw [←hY]
    exact h64
  exact ⟨A65,A66,hY,hk,hA,phase64_head12_preimage X A65 h64'⟩


/-- The actual incoming64..75 chain at each of the three independent roots. -/
theorem first228_prefix85_phase64_65_66_sources (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ A65 A66,
      Q ((76*k.val+217)%228)=12::A65 ∧ exitCarry A65.reverse 0=1 ∧
      Q ((76*k.val+218)%228)=5::A66 ∧
      ((∃ A64, Q ((76*k.val+216)%228)=9::A64 ∧ exitCarry A64.reverse 1=0) ∨
       ∃ A64, Q ((76*k.val+216)%228)=18::A64) := by
  let s : Nat := (76*k.val+216)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hs5 : s+5<228 := by dsimp [s]; omega
  have hs6 : s+6<228 := by dsimp [s]; omega
  have hs7 : s+7<228 := by dsimp [s]; omega
  have hs8 : s+8<228 := by dsimp [s]; omega
  have hs9 : s+9<228 := by dsimp [s]; omega
  have hs10 : s+10<228 := by dsimp [s]; omega
  have hs11 : s+11<228 := by dsimp [s]; omega
  have hm0 : s%76=64 := by dsimp [s]; omega
  have hm1 : (s+1)%76=65 := by dsimp [s]; omega
  have hm2 : (s+2)%76=66 := by dsimp [s]; omega
  have hm3 : (s+3)%76=67 := by dsimp [s]; omega
  have hm4 : (s+4)%76=68 := by dsimp [s]; omega
  have hm5 : (s+5)%76=69 := by dsimp [s]; omega
  have hm6 : (s+6)%76=70 := by dsimp [s]; omega
  have hm7 : (s+7)%76=71 := by dsimp [s]; omega
  have hm8 : (s+8)%76=72 := by dsimp [s]; omega
  have hm9 : (s+9)%76=73 := by dsimp [s]; omega
  have hm10 : (s+10)%76=74 := by dsimp [s]; omega
  have hm11 : (s+11)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have ha4 : s+4+1=s+5 := by omega
  have ha5 : s+5+1=s+6 := by omega
  have ha6 : s+6+1=s+7 := by omega
  have ha7 : s+7+1=s+8 := by omega
  have ha8 : s+8+1=s+9 := by omega
  have ha9 : s+9+1=s+10 := by omega
  have ha10 : s+10+1=s+11 := by omega
  have ha11 : s+11+1=s+12 := by omega
  have hz : (s+12)%228=76*k.val := by dsimp [s]; omega
  have hr0 : (76*k.val+216)%228=s := rfl
  have hr1 : (76*k.val+217)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+218)%228=s+2 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have he4 := hl (s+4) hs4
  have he5 := hl (s+5) hs5
  have he6 := hl (s+6) hs6
  have he7 := hl (s+7) hs7
  have he8 := hl (s+8) hs8
  have he9 := hl (s+9) hs9
  have he10 := hl (s+10) hs10
  have he11 := hl (s+11) hs11
  have h64 : Accept closing64 (Q s) (Q (s+1)) := by
    simpa only [hm0,table64,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h65 : Accept closing65 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table65,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h66 : Accept f8 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table66,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h67 : Accept f1 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table67,Nat.mod_eq_of_lt hs3,ha3,Nat.mod_eq_of_lt hs4] using he3
  have h68 : Accept closing68 (Q (s+4)) (Q (s+5)) := by
    simpa only [hm4,table68,Nat.mod_eq_of_lt hs4,ha4,Nat.mod_eq_of_lt hs5] using he4
  have h69 : Accept f3 (Q (s+5)) (Q (s+6)) := by
    simpa only [hm5,table69,Nat.mod_eq_of_lt hs5,ha5,Nat.mod_eq_of_lt hs6] using he5
  have h70 : Accept closing70 (Q (s+6)) (Q (s+7)) := by
    simpa only [hm6,table70,Nat.mod_eq_of_lt hs6,ha6,Nat.mod_eq_of_lt hs7] using he6
  have h71 : Accept closing71 (Q (s+7)) (Q (s+8)) := by
    simpa only [hm7,table71,Nat.mod_eq_of_lt hs7,ha7,Nat.mod_eq_of_lt hs8] using he7
  have h72 : Accept closing72 (Q (s+8)) (Q (s+9)) := by
    simpa only [hm8,table72,Nat.mod_eq_of_lt hs8,ha8,Nat.mod_eq_of_lt hs9] using he8
  have h73 : Accept f1 (Q (s+9)) (Q (s+10)) := by
    simpa only [hm9,table73,Nat.mod_eq_of_lt hs9,ha9,Nat.mod_eq_of_lt hs10] using he9
  have h74 : Accept closingEven (Q (s+10)) (Q (s+11)) := by
    simpa only [hm10,table74,Nat.mod_eq_of_lt hs10,ha10,Nat.mod_eq_of_lt hs11] using he10
  have h75 : Accept closingOdd (Q (s+11)) (8::5::T) := by
    simpa only [hm11,table75,Nat.mod_eq_of_lt hs11,ha11,hz,hroot] using he11
  obtain ⟨A65,A66,hY,hk,hA,hX⟩ := literal_twelve_closing_prefix85_sources
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) (Q (s+4)) (Q (s+5))
    (Q (s+6)) (Q (s+7)) (Q (s+8)) (Q (s+9)) (Q (s+10)) (Q (s+11)) T
    h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75
  refine ⟨A65,A66,?_,hk,?_,?_⟩
  · simpa only [hr1] using hY
  · simpa only [hr2] using hA
  · rcases hX with ⟨A64,hX,hcarry⟩|⟨A64,hX⟩
    · exact Or.inl ⟨A64,by simpa only [hr0] using hX,hcarry⟩
    · exact Or.inr ⟨A64,by simpa only [hr0] using hX⟩


#print axioms literal_eight_closing_prefix85_source
#print axioms literal_ten_closing_prefix85_source
#print axioms literal_twelve_closing_prefix85_sources
#print axioms first228_prefix85_phase64_65_66_sources
end N228ClosingPrefix85
