import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.ExtendedChain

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

private theorem phase67_three_scalar (b c k : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h1 : 4+(13+(b+(c+k)/10)/10)%10=7)
    (h2 : (b+1)%10+(b+(c+k)/10)%10=13)
    (h3 : (c+(b+1)/10)%10+(c+k)%10=18) :
    b=6 ∧ c=9 ∧ k=0 := by
  have hq : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have hr0 : (b+(c+k)/10)/10=0 := by
    rcases hr with hz | ho
    · exact hz
    · rw [ho] at h1
      simp at h1
  have hb9 : b≤9 := by omega
  have hne : b≠9 := by
    intro he
    have hq0 : (c+k)/10=0 := by omega
    rw [he,hq0] at h2
    simp at h2
  have hb8 : b≤8 := by omega
  have hl0 : (b+1)/10=0 := by omega
  have hd1 := Nat.mod_add_div (b+1) 10
  have hd2 := Nat.mod_add_div (b+(c+k)/10) 10
  rw [hl0] at hd1
  rw [hr0] at hd2
  have hb6 : b=6 := by omega
  have hq0 : (c+k)/10=0 := by omega
  subst b
  have h3' : c%10+(c+k)%10=18 := by simpa using h3
  have hcq : c/10=0 := by omega
  have hd3 := Nat.mod_add_div c 10
  have hd4 := Nat.mod_add_div (c+k) 10
  rw [hcq] at hd3
  rw [hq0] at hd4
  exact ⟨rfl,by omega,by omega⟩

private theorem phase67_prefix13_formula (b c k : Nat) :
    prefixFrame f1 [13,b,c] k =
      [4+(13+(b+(c+k)/10)/10)%10,
       (b+1)%10+(b+(c+k)/10)%10,
       (c+(b+1)/10)%10+(c+k)%10] := by
  simp [prefixFrame,f1,digits,exitCarry]

/-- The actual phase67 preimage of7,13,18 is13,6,9.
The reverse-input0 carry is attached to its same physical remainder. -/
theorem phase67_prefix71318_preimage (P T : List Nat)
    (h67 : Accept f1 P (7::13::18::T)) :
    ∃ F, bounded F ∧ P=13::6::9::F ∧ exitCarry F.reverse 0=0 := by
  obtain ⟨A,rfl⟩ := phase67_head7_preimage P (13::18::T) h67
  obtain ⟨b,c,F,rfl⟩ : ∃ b c F, A=b::c::F := by
    have hn := accepted_length f1 (13::A) (7::13::18::T) (by decide) h67
    cases A with
    | nil => simp at hn
    | cons b A =>
      cases A with
      | nil => simp at hn
      | cons c F => exact ⟨b,c,F,rfl⟩
  have hb : b≤18 := h67.1 b (by simp)
  have hc : c≤18 := h67.1 c (by simp)
  have bF : bounded F := fun z hz => h67.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => bF z (List.mem_reverse.mp hz))
  have hp := take_window_prefix f1 [13,b,c] F
  have hw := h67.2.2.1
  change frameWindow f1 ([13,b,c]++F)=[]++(7::13::18::T)++[10] at hw
  rw [hw] at hp
  have hp' : prefixFrame f1 [13,b,c] (exitCarry F.reverse 0)=[7,13,18] := by
    simpa [f1] using hp.symm
  rw [phase67_prefix13_formula] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨rfl,rfl,hk0⟩ := phase67_three_scalar b c (exitCarry F.reverse 0)
    hb hc hk hp'.1 hp'.2.1 hp'.2.2.1
  exact ⟨F,bF,rfl,hk0⟩

/-- Ten shared incoming edges for the whole leading pair8,5 retain the
same phase67 source and its physical suffix carry. -/
theorem literal_ten_closing_prefix85_phase67_source
    (A B C D P R U V W Z T : List Nat)
    (h66 : Accept f8 A B) (h67 : Accept f1 B C)
    (h68 : Accept closing68 C D) (h69 : Accept f3 D P)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z) (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ F, bounded F ∧ B=13::6::9::F ∧ exitCarry F.reverse 0=0 := by
  obtain ⟨E,hC⟩ := literal_ten_closing_prefix85_source
    A B C D P R U V W Z T h66 h67 h68 h69 h70 h71 h72 h73 h74 h75
  have h67' : Accept f1 B (7::13::18::E) := by
    simpa only [hC] using h67
  exact phase67_prefix71318_preimage B E h67'

/-- Each independent root keeps its own actual phase67 word. -/
theorem first228_prefix85_phase67_source (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ F, bounded F ∧ Q ((76*k.val+219)%228)=13::6::9::F ∧
      exitCarry F.reverse 0=0 := by
  let s : Nat := (76*k.val+218)%228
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
  have hm0 : s%76=66 := by dsimp [s]; omega
  have hm1 : (s+1)%76=67 := by dsimp [s]; omega
  have hm2 : (s+2)%76=68 := by dsimp [s]; omega
  have hm3 : (s+3)%76=69 := by dsimp [s]; omega
  have hm4 : (s+4)%76=70 := by dsimp [s]; omega
  have hm5 : (s+5)%76=71 := by dsimp [s]; omega
  have hm6 : (s+6)%76=72 := by dsimp [s]; omega
  have hm7 : (s+7)%76=73 := by dsimp [s]; omega
  have hm8 : (s+8)%76=74 := by dsimp [s]; omega
  have hm9 : (s+9)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have ha4 : s+4+1=s+5 := by omega
  have ha5 : s+5+1=s+6 := by omega
  have ha6 : s+6+1=s+7 := by omega
  have ha7 : s+7+1=s+8 := by omega
  have ha8 : s+8+1=s+9 := by omega
  have ha9 : s+9+1=s+10 := by omega
  have hz : (s+10)%228=76*k.val := by dsimp [s]; omega
  have hr : (76*k.val+219)%228=s+1 := by dsimp [s]; omega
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
  have h66 : Accept f8 (Q s) (Q (s+1)) := by
    simpa only [hm0,table66,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h67 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table67,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h68 : Accept closing68 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table68,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h69 : Accept f3 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table69,Nat.mod_eq_of_lt hs3,ha3,Nat.mod_eq_of_lt hs4] using he3
  have h70 : Accept closing70 (Q (s+4)) (Q (s+5)) := by
    simpa only [hm4,table70,Nat.mod_eq_of_lt hs4,ha4,Nat.mod_eq_of_lt hs5] using he4
  have h71 : Accept closing71 (Q (s+5)) (Q (s+6)) := by
    simpa only [hm5,table71,Nat.mod_eq_of_lt hs5,ha5,Nat.mod_eq_of_lt hs6] using he5
  have h72 : Accept closing72 (Q (s+6)) (Q (s+7)) := by
    simpa only [hm6,table72,Nat.mod_eq_of_lt hs6,ha6,Nat.mod_eq_of_lt hs7] using he6
  have h73 : Accept f1 (Q (s+7)) (Q (s+8)) := by
    simpa only [hm7,table73,Nat.mod_eq_of_lt hs7,ha7,Nat.mod_eq_of_lt hs8] using he7
  have h74 : Accept closingEven (Q (s+8)) (Q (s+9)) := by
    simpa only [hm8,table74,Nat.mod_eq_of_lt hs8,ha8,Nat.mod_eq_of_lt hs9] using he8
  have h75 : Accept closingOdd (Q (s+9)) (8::5::T) := by
    simpa only [hm9,table75,Nat.mod_eq_of_lt hs9,ha9,hz,hroot] using he9
  obtain ⟨F,bF,hB,hcarry⟩ := literal_ten_closing_prefix85_phase67_source
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) (Q (s+4)) (Q (s+5))
    (Q (s+6)) (Q (s+7)) (Q (s+8)) (Q (s+9)) T
    h66 h67 h68 h69 h70 h71 h72 h73 h74 h75
  exact ⟨F,bF,by simpa only [hr] using hB,hcarry⟩

#print axioms phase67_prefix71318_preimage
#print axioms literal_ten_closing_prefix85_phase67_source
#print axioms first228_prefix85_phase67_source
end N228ClosingPrefix85
