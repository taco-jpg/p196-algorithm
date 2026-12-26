import P196.N228ClosingPrefix86.Phase67EarlierSources
import P196.N228ClosingPrefix85.Phase65Sources
import P196.N228ClosingPrefix85.Phase64Exclusion

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
open N228ClosingPrefix856EightEdges N228ClosingPrefix856TenEdges
open N228ClosingPrefix856TwelveEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- Reuse the accepted local phase64..66 restrictions on the actual
predecessors of prefix13,6,9. No leading85 hypothesis is used. -/
theorem phases64_65_66_prefix1369_three_cases
    (X Y A T : List Nat)
    (h64 : Accept closing64 X Y) (h65 : Accept closing65 Y A)
    (h66 : Accept f8 A (13::6::9::T)) :
    ∃ b c d e F65 F66,
      bounded F65 ∧ bounded F66 ∧
      Y=12::d::e::F65 ∧ A=5::b::c::F66 ∧
      exitCarry (d::e::F65).reverse 0=1 ∧
      ((∃ W, bounded W ∧ X=9::W ∧ exitCarry W.reverse 1=0) ∨
       (∃ W, bounded W ∧ X=18::W)) ∧
      Accept closing64 X (12::d::e::F65) ∧
      Accept closing65 (12::d::e::F65) (5::b::c::F66) ∧
      Accept f8 (5::b::c::F66) (13::6::9::T) ∧
      ((b=1 ∧ c=8 ∧ d=10 ∧ e=3 ∧ exitCarry F65.reverse 0=1) ∨
       (b=1 ∧ c=17 ∧ d=10 ∧ e=8 ∧ exitCarry F65.reverse 0=0) ∨
       (b=10 ∧ c=8 ∧ d=14 ∧ e=13 ∧ exitCarry F65.reverse 0=1)) := by
  rcases phase66_head13_preimage A (6::9::T) h66 with ⟨U,hA⟩ | ⟨U,hA⟩
  · have h65' : Accept closing65 Y (5::U) := by
      simpa only [hA] using h65
    obtain ⟨V,hY,hVcarry⟩ := phase65_head5_preimage Y U h65'
    have h64' : Accept closing64 X (12::V) := by
      simpa only [hY] using h64
    have hXcases :
        (∃ W, bounded W ∧ X=9::W ∧ exitCarry W.reverse 1=0) ∨
        (∃ W, bounded W ∧ X=18::W) := by
      rcases phase64_head12_preimage X V h64' with ⟨W,hX,hW⟩ | ⟨W,hX⟩
      · have bW : bounded W := by
          intro q hq
          apply h64.1 q
          rw [hX]
          simp [hq]
        exact Or.inl ⟨W,bW,hX,hW⟩
      · have bW : bounded W := by
          intro q hq
          apply h64.1 q
          rw [hX]
          simp [hq]
        exact Or.inr ⟨W,bW,hX⟩
    have h66' : Accept f8 (5::U) (13::6::9::T) := by
      simpa only [hA] using h66
    obtain ⟨b,c,F66,bF66,hU,hb,hc⟩ :=
      N228ClosingPrefix85.phase66_prefix1369_after5 U T h66'
    have hA' : A=5::b::c::F66 := by simpa only [hU] using hA
    have e65 : Accept closing65 (12::V) (5::b::c::F66) := by
      simpa only [hY,hA'] using h65
    have e66 : Accept f8 (5::b::c::F66) (13::6::9::T) := by
      simpa only [hA'] using h66
    obtain ⟨F65,bF65,hcases⟩ :=
      N228ClosingPrefix85.phase65_prefix5_pairs_after12 V F66 b c hb hc e65
    rcases hcases with ⟨hb1,hc8,hV,hcarry⟩ | ⟨hb1,hc17,hV,hcarry⟩ |
      ⟨hb10,hc8,hV,hcarry⟩ | ⟨hb10,hc17,hV,hcarry⟩
    · have hY' : Y=12::10::3::F65 := by simpa only [hV] using hY
      refine ⟨b,c,10,3,F65,F66,bF65,bF66,hY',hA',?_,hXcases,?_,?_,e66,
        Or.inl ⟨hb1,hc8,rfl,rfl,hcarry⟩⟩
      · simpa only [hV] using hVcarry
      · simpa only [hY'] using h64
      · simpa only [hY',hA'] using h65
    · have hY' : Y=12::10::8::F65 := by simpa only [hV] using hY
      refine ⟨b,c,10,8,F65,F66,bF65,bF66,hY',hA',?_,hXcases,?_,?_,e66,
        Or.inr (Or.inl ⟨hb1,hc17,rfl,rfl,hcarry⟩)⟩
      · simpa only [hV] using hVcarry
      · simpa only [hY'] using h64
      · simpa only [hY',hA'] using h65
    · have hY' : Y=12::14::13::F65 := by simpa only [hV] using hY
      refine ⟨b,c,14,13,F65,F66,bF65,bF66,hY',hA',?_,hXcases,?_,?_,e66,
        Or.inr (Or.inr ⟨hb10,hc8,rfl,rfl,hcarry⟩)⟩
      · simpa only [hV] using hVcarry
      · simpa only [hY'] using h64
      · simpa only [hY',hA'] using h65
    · have hbad : Accept closing64 X (12::14::18::F65) := by
        simpa only [hY,hV] using h64
      exact False.elim (N228ClosingPrefix85.phase64_no_prefix121418 X F65 hbad)
  · have h65' : Accept closing65 Y (14::U) := by
      simpa only [hA] using h65
    obtain ⟨V,hY⟩ := phase65_head14_preimage Y U h65'
    have h64' : Accept closing64 X (17::V) := by simpa only [hY] using h64
    have hbound := phase64_head_bound X V 17 h64'
    exact False.elim (by omega)

/-- All three edges are taken from one original Q and its independent lap. -/
theorem first228_phase219_prefix1369_three_cases
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat)
    (ht : Q ((76*k.val+219)%228)=13::6::9::T) :
    ∃ b c d e F65 F66,
      bounded F65 ∧ bounded F66 ∧
      Q ((76*k.val+217)%228)=12::d::e::F65 ∧ Q ((76*k.val+218)%228)=5::b::c::F66 ∧
      exitCarry (d::e::F65).reverse 0=1 ∧
      ((∃ W, bounded W ∧ Q ((76*k.val+216)%228)=9::W ∧ exitCarry W.reverse 1=0) ∨
       (∃ W, bounded W ∧ Q ((76*k.val+216)%228)=18::W)) ∧
      Accept closing64 (Q ((76*k.val+216)%228)) (12::d::e::F65) ∧
      Accept closing65 (12::d::e::F65) (5::b::c::F66) ∧
      Accept f8 (5::b::c::F66) (13::6::9::T) ∧
      ((b=1 ∧ c=8 ∧ d=10 ∧ e=3 ∧ exitCarry F65.reverse 0=1) ∨
       (b=1 ∧ c=17 ∧ d=10 ∧ e=8 ∧ exitCarry F65.reverse 0=0) ∨
       (b=10 ∧ c=8 ∧ d=14 ∧ e=13 ∧ exitCarry F65.reverse 0=1)) := by
  let s := (76*k.val+216)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=64 := by dsimp [s]; omega
  have hm1 : (s+1)%76=65 := by dsimp [s]; omega
  have hm2 : (s+2)%76=66 := by dsimp [s]; omega
  have hr1 : s+1=(76*k.val+217)%228 := by dsimp [s]; omega
  have hr2 : s+2=(76*k.val+218)%228 := by dsimp [s]; omega
  have hr3 : s+3=(76*k.val+219)%228 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have h64 : Accept closing64 (Q s) (Q (s+1)) := by
    simpa only [hm0,table64,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h65 : Accept closing65 (Q (s+1)) (Q (s+2)) := by
    have hn : s+1+1=s+2 := by omega
    simpa only [hm1,table65,hn,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have h66 : Accept f8 (Q (s+2)) (Q (s+3)) := by
    have hn : s+2+1=s+3 := by omega
    simpa only [hm2,table66,hn,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have ht' : Q (s+3)=13::6::9::T := by rw [hr3]; exact ht
  rw [ht'] at h66
  obtain ⟨b,c,d,e,F65,F66,bF65,bF66,hY,hA,hcarry,hXcases,e64,e65,e66,hcases⟩ :=
    phases64_65_66_prefix1369_three_cases (Q s) (Q (s+1)) (Q (s+2)) T h64 h65 h66
  exact ⟨b,c,d,e,F65,F66,bF65,bF66,by simpa only [hr1] using hY,
    by simpa only [hr2] using hA,hcarry,by simpa only [s] using hXcases,
    by simpa only [s] using e64,e65,e66,hcases⟩

/-- The earlier classification retains every later correlated case from the
phase67 consumer, joining the additional edges on its same actual tail H. -/
theorem first228_prefix86_phase65_earlier_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T : List Nat) (hroot : Q (76*k.val)=8::6::T) :
    ∃ z A B C D c d E F G H b65 c65 d65 e65 F65 F66,
      ((z=17 ∧ Q ((76*k.val+225)%228)=10::5::10::B ∧
          exitCarry B.reverse 0=0 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
          Q ((76*k.val+224)%228)=1::4::15::A ∧
          Q ((76*k.val+223)%228)=10::11::17::C ∧ exitCarry C.reverse 0=0) ∨
       (z=16 ∧ Q ((76*k.val+225)%228)=10::5::9::B ∧
          exitCarry B.reverse 0=1 ∧ Q ((76*k.val+222)%228)=4::7::D ∧
          Q ((76*k.val+224)%228)=1::4::14::A ∧
          Q ((76*k.val+223)%228)=10::11::16::C ∧ exitCarry C.reverse 0=1)) ∧
      bounded E ∧ bounded F ∧ bounded G ∧ bounded H ∧
      Q ((76*k.val+219)%228)=13::6::9::H ∧ exitCarry H.reverse 0=0 ∧
      Q ((76*k.val+220)%228)=7::13::18::G ∧
      Q ((76*k.val+221)%228)=11::13::d::F ∧
      Q ((76*k.val+222)%228)=4::7::c::E ∧
      Accept f1 (13::6::9::H) (7::13::18::G) ∧
      Accept closing68 (7::13::18::G) (11::13::d::F) ∧
      Accept f3 (11::13::d::F) (4::7::c::E) ∧
      Accept closing70 (4::7::c::E) (10::11::z::C) ∧
      ((z=17 ∧ c=9 ∧ exitCarry E.reverse 0=1 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=9 ∧ exitCarry E.reverse 0=0 ∧ d=9 ∧ exitCarry F.reverse 0=0) ∨
       (z=16 ∧ c=18 ∧ d=8 ∧ exitCarry F.reverse 0=1)) ∧
      bounded F65 ∧ bounded F66 ∧
      Q ((76*k.val+217)%228)=12::d65::e65::F65 ∧
      Q ((76*k.val+218)%228)=5::b65::c65::F66 ∧
      exitCarry (d65::e65::F65).reverse 0=1 ∧
      ((∃ W, bounded W ∧ Q ((76*k.val+216)%228)=9::W ∧ exitCarry W.reverse 1=0) ∨
       (∃ W, bounded W ∧ Q ((76*k.val+216)%228)=18::W)) ∧
      Accept closing64 (Q ((76*k.val+216)%228)) (12::d65::e65::F65) ∧
      Accept closing65 (12::d65::e65::F65) (5::b65::c65::F66) ∧
      Accept f8 (5::b65::c65::F66) (13::6::9::H) ∧
      ((b65=1 ∧ c65=8 ∧ d65=10 ∧ e65=3 ∧ exitCarry F65.reverse 0=1) ∨
       (b65=1 ∧ c65=17 ∧ d65=10 ∧ e65=8 ∧ exitCarry F65.reverse 0=0) ∨
       (b65=10 ∧ c65=8 ∧ d65=14 ∧ e65=13 ∧ exitCarry F65.reverse 0=1)) := by
  obtain ⟨z,A,B,C,D,hLate,c,d,E,F,G,H,bE,bF,bG,bH,h67,hH,h68,h69,h70,e67,e68,e69,e70,hEarlier⟩ :=
    first228_prefix86_phase67_earlier_sources Q h k T hroot
  obtain ⟨b65,c65,d65,e65,F65,F66,bF65,bF66,h65,h66,hcarry,h64cases,e64,edge65,e66,hcases⟩ :=
    first228_phase219_prefix1369_three_cases Q h k H h67
  exact ⟨z,A,B,C,D,c,d,E,F,G,H,b65,c65,d65,e65,F65,F66,
    hLate,bE,bF,bG,bH,h67,hH,h68,h69,h70,e67,e68,e69,e70,hEarlier,
    bF65,bF66,h65,h66,hcarry,h64cases,e64,edge65,e66,hcases⟩

#print axioms phases64_65_66_prefix1369_three_cases
#print axioms first228_phase219_prefix1369_three_cases
#print axioms first228_prefix86_phase65_earlier_sources
end N228ClosingPrefix86
