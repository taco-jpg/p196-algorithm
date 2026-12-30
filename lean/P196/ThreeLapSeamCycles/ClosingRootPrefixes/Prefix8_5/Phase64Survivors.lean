import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase65ThreeCases
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase64TenSources
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase64MiddleRefinement
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase64Preimages
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase63Triples

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856TwelveEdges
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

private theorem original62_64_survivors (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) :
    Accept closing62 (Q ((76*k.val+214)%228)) (Q ((76*k.val+215)%228)) ∧
      Accept f5 (Q ((76*k.val+215)%228)) (Q ((76*k.val+216)%228)) ∧
      Accept closing64 (Q ((76*k.val+216)%228)) (Q ((76*k.val+217)%228)) := by
  let s : Nat := (76*k.val+214)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=62 := by dsimp [s]; omega
  have hm1 : (s+1)%76=63 := by dsimp [s]; omega
  have hm2 : (s+2)%76=64 := by dsimp [s]; omega
  have hr1 : (76*k.val+215)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+216)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+217)%228=s+3 := by dsimp [s]; omega
  have hn : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h62 : Accept closing62 (Q s) (Q (s+1)) := by
    simpa only [hm0,table62,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have h63 : Accept f5 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table63,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have h64 : Accept closing64 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table64,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  refine ⟨?_,?_,?_⟩
  · change Accept closing62 (Q s) (Q ((76*k.val+215)%228))
    rw [hr1]
    exact h62
  · rw [hr1,hr2]
    exact h63
  · rw [hr2,hr3]
    exact h64

private theorem middle_source_survivor (P R S T : List Nat)
    (h62 : Accept closing62 P R) (h63 : Accept f5 R S)
    (h64 : Accept closing64 S (12::14::13::T)) :
    ∃ F63 F64, bounded F63 ∧ bounded F64 ∧
      R=8::12::13::F63 ∧ S=18::5::8::F64 ∧
      exitCarry F63.reverse 0=1 ∧
      exitCarry (5::8::F64).reverse 1=0 ∧
      exitCarry (8::F64).reverse 1=0 := by
  obtain ⟨a,b,c,F64,hS,b64,hk,hp,hq⟩ :=
    phase64_prefix121413_preimages S T h64
  have ht : Accept f5 R (a::b::c::F64) := by
    simpa only [hS] using h63
  have hc : c=8 ∨ c=17 := by
    rcases hq with ⟨hc8,hq0⟩|⟨hc17,hq1⟩
    · exact Or.inl hc8
    · exact Or.inr hc17
  rcases hp with ⟨rfl,rfl,hp0⟩|⟨rfl,rfl,hp0⟩|⟨rfl,rfl,hp1⟩
  · exact False.elim (phases62_63_no_prefix95_eight_or_seventeen
      P R F64 c hc h62 ht)
  · obtain ⟨hc8,F63,b63,hR,hcarry63⟩ :=
      phases62_63_prefix185_source P R F64 c hc h62 ht
    subst c
    have hq0 : exitCarry (8::F64).reverse 1=0 := by
      rcases hq with ⟨hc8,hq0⟩|⟨hc17,hq1⟩
      · exact hq0
      · omega
    exact ⟨F63,F64,b63,b64,hR,hS,hcarry63,hp0,hq0⟩
  · exact False.elim (phases62_63_no_prefix1814 P R (c::F64) h62 ht)

/-- A leading8,5 root retains only these three correlated necessary
phase63/64/65/66 families. All five remainders belong to the same original
stream and independent lap; their bounds, phase67 source and actual
suffix carries are retained. No family is asserted to be attainable. -/
theorem first228_prefix85_phase63_67_survivors (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ F63 F64 F65 F66 F67,
      bounded F63 ∧ bounded F64 ∧ bounded F65 ∧ bounded F66 ∧ bounded F67 ∧
      Q ((76*k.val+219)%228)=13::6::9::F67 ∧ exitCarry F67.reverse 0=0 ∧
      ((Q ((76*k.val+215)%228)=8::10::10::F63 ∧
        Q ((76*k.val+216)%228)=18::1::2::F64 ∧
        Q ((76*k.val+217)%228)=12::10::3::F65 ∧
        Q ((76*k.val+218)%228)=5::1::8::F66 ∧
        exitCarry F65.reverse 0=1 ∧ exitCarry F63.reverse 0=1 ∧
        exitCarry (1::2::F64).reverse 1=0 ∧ exitCarry (2::F64).reverse 1=0) ∨
       (Q ((76*k.val+215)%228)=8::10::13::F63 ∧
        Q ((76*k.val+216)%228)=18::1::7::F64 ∧
        Q ((76*k.val+217)%228)=12::10::8::F65 ∧
        Q ((76*k.val+218)%228)=5::1::17::F66 ∧
        exitCarry F65.reverse 0=0 ∧ exitCarry F63.reverse 0=0 ∧
        exitCarry (1::7::F64).reverse 1=0 ∧ exitCarry (7::F64).reverse 1=0) ∨
       (Q ((76*k.val+215)%228)=8::12::13::F63 ∧
        Q ((76*k.val+216)%228)=18::5::8::F64 ∧
        Q ((76*k.val+217)%228)=12::14::13::F65 ∧
        Q ((76*k.val+218)%228)=5::10::8::F66 ∧
        exitCarry F65.reverse 0=1 ∧ exitCarry F63.reverse 0=1 ∧
        exitCarry (5::8::F64).reverse 1=0 ∧ exitCarry (8::F64).reverse 1=0)) := by
  obtain ⟨F65,F66,F67,b65,b66,b67,h67,hcarry67,hcases⟩ :=
    first228_prefix85_phase65_66_three_cases Q h k T hroot
  obtain ⟨h62,h63,h64⟩ := original62_64_survivors Q h k
  rcases hcases with ⟨h66,h65,hcarry65⟩|⟨h66,h65,hcarry65⟩|⟨h66,h65,hcarry65⟩
  · have ht64 : Accept closing64 (Q ((76*k.val+216)%228))
        (12::10::3::F65) := by simpa only [h65] using h64
    obtain ⟨F64,b64,hS,hcarry641,hcarry642⟩ :=
      phases62_64_prefix12103_source (Q ((76*k.val+214)%228))
        (Q ((76*k.val+215)%228)) (Q ((76*k.val+216)%228)) F65 h62 h63 ht64
    have ht63 : Accept f5 (Q ((76*k.val+215)%228)) (18::1::2::F64) := by
      simpa only [hS] using h63
    obtain ⟨F63,b63,hpre⟩ := phase63_prefix181_two_seven_preimages
      (Q ((76*k.val+215)%228)) F64 2 (Or.inl rfl) ht63
    have hR : Q ((76*k.val+215)%228)=8::10::10::F63 ∧
        exitCarry F63.reverse 0=1 := by
      rcases hpre with ⟨hx,hR,hc⟩|⟨hx,hR,hc⟩
      · exact ⟨hR,hc⟩
      · omega
    refine ⟨F63,F64,F65,F66,F67,b63,b64,b65,b66,b67,h67,hcarry67,?_⟩
    exact Or.inl ⟨hR.1,hS,h65,h66,hcarry65,hR.2,hcarry641,hcarry642⟩
  · have ht64 : Accept closing64 (Q ((76*k.val+216)%228))
        (12::10::8::F65) := by simpa only [h65] using h64
    obtain ⟨F64,b64,hS,hcarry641,hcarry642⟩ :=
      phases62_64_prefix12108_source (Q ((76*k.val+214)%228))
        (Q ((76*k.val+215)%228)) (Q ((76*k.val+216)%228)) F65 h62 h63 ht64
    have ht63 : Accept f5 (Q ((76*k.val+215)%228)) (18::1::7::F64) := by
      simpa only [hS] using h63
    obtain ⟨F63,b63,hpre⟩ := phase63_prefix181_two_seven_preimages
      (Q ((76*k.val+215)%228)) F64 7 (Or.inr rfl) ht63
    have hR : Q ((76*k.val+215)%228)=8::10::13::F63 ∧
        exitCarry F63.reverse 0=0 := by
      rcases hpre with ⟨hx,hR,hc⟩|⟨hx,hR,hc⟩
      · omega
      · exact ⟨hR,hc⟩
    refine ⟨F63,F64,F65,F66,F67,b63,b64,b65,b66,b67,h67,hcarry67,?_⟩
    exact Or.inr (Or.inl
      ⟨hR.1,hS,h65,h66,hcarry65,hR.2,hcarry641,hcarry642⟩)
  · have ht64 : Accept closing64 (Q ((76*k.val+216)%228))
        (12::14::13::F65) := by simpa only [h65] using h64
    obtain ⟨F63,F64,b63,b64,hR,hS,hcarry63,hcarry641,hcarry642⟩ :=
      middle_source_survivor (Q ((76*k.val+214)%228))
        (Q ((76*k.val+215)%228)) (Q ((76*k.val+216)%228)) F65 h62 h63 ht64
    refine ⟨F63,F64,F65,F66,F67,b63,b64,b65,b66,b67,h67,hcarry67,?_⟩
    exact Or.inr (Or.inr
      ⟨hR,hS,h65,h66,hcarry65,hcarry63,hcarry641,hcarry642⟩)

#print axioms first228_prefix85_phase63_67_survivors
end N228ClosingPrefix85
