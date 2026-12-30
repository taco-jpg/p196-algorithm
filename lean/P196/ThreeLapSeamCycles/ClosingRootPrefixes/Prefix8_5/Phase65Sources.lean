import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase67Source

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

private theorem phase66_next_two_scalar (b c k : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h1 : b%10+(5+(b+(c+k)/10)/10)=6)
    (h2 : (c+b/10)%10+(b+(c+k)/10)%10=9) :
    (b=1 ∨ b=10) ∧ (c=8 ∨ c=17) := by
  have hq : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hqCases : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
  have hrCases : (b+(c+k)/10)/10=0 ∨ (b+(c+k)/10)/10=1 := by omega
  have hbCases : b/10=0 ∨ b/10=1 := by omega
  have hd := Nat.mod_add_div b 10
  have hb' : b=1 ∨ b=10 := by
    rcases hrCases with hr0|hr0 <;> rcases hbCases with hb0|hb0
    all_goals
      rw [hb0] at hd
      rw [hr0] at h1
      omega
  refine ⟨hb',?_⟩
  rcases hb' with rfl|rfl
  · have hcdec := Nat.mod_add_div c 10
    have hcCases : c/10=0 ∨ c/10=1 := by omega
    rcases hqCases with hq0|hq0 <;> rcases hcCases with hc0|hc0
    all_goals
      rw [hc0] at hcdec
      simp only [hq0,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at h2
      omega
  · have hcdec := Nat.mod_add_div (c+1) 10
    have hcCases : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
    rcases hqCases with hq0|hq0 <;> rcases hcCases with hc0|hc0
    all_goals
      rw [hc0] at hcdec
      simp only [hq0,Nat.reduceDiv,Nat.reduceAdd,Nat.reduceMod,Nat.add_zero] at h2
      omega

private theorem phase66_prefix5_formula (b c k : Nat)
    (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame f8 [5,b,c] k =
      [13,b%10+(5+(b+(c+k)/10)/10),
       (c+b/10)%10+(b+(c+k)/10)%10] := by
  have hq : (c+k)/10≤1 := by omega
  have hr : (b+(c+k)/10)/10≤1 := by omega
  have hz : (5+(b+(c+k)/10)/10)/10=0 := by omega
  have hm : 5+(b+(c+k)/10)/10<10 := by omega
  simp [prefixFrame,f8,digits,exitCarry,hz,Nat.mod_eq_of_lt hm]

/-- Once the actual phase66 source head is5, its next two cells are
restricted by the physical target13,6,9. No carry is chosen for the remainder. -/
theorem phase66_prefix1369_after5 (S T : List Nat)
    (h66 : Accept f8 (5::S) (13::6::9::T)) :
    ∃ b c F, bounded F ∧ S=b::c::F ∧ (b=1 ∨ b=10) ∧ (c=8 ∨ c=17) := by
  obtain ⟨b,c,F,rfl⟩ : ∃ b c F, S=b::c::F := by
    have hn := accepted_length f8 (5::S) (13::6::9::T) (by decide) h66
    cases S with
    | nil => simp at hn
    | cons b S =>
      cases S with
      | nil => simp at hn
      | cons c F => exact ⟨b,c,F,rfl⟩
  have hb : b≤18 := h66.1 b (by simp)
  have hc : c≤18 := h66.1 c (by simp)
  have bF : bounded F := fun z hz => h66.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => bF z (List.mem_reverse.mp hz))
  have hp := take_window_prefix f8 [5,b,c] F
  have hw := h66.2.2.1
  change frameWindow f8 ([5,b,c]++F)=[]++(13::6::9::T)++[5] at hw
  rw [hw] at hp
  have hp' : prefixFrame f8 [5,b,c] (exitCarry F.reverse 0)=[13,6,9] := by
    simpa [f8] using hp.symm
  rw [phase66_prefix5_formula b c _ hb hc hk] at hp'
  simp only [List.cons.injEq] at hp'
  obtain ⟨hb',hc'⟩ := phase66_next_two_scalar b c _ hb hc hk hp'.2.1 hp'.2.2.1
  exact ⟨b,c,F,bF,rfl,hb',hc'⟩

private theorem phase65_next_two_scalar (b c d e k : Nat)
    (hb : b=1 ∨ b=10) (hc : c=8 ∨ c=17)
    (hd : d≤18) (he : e≤18) (hk : k≤1)
    (h1 : 2+(12+(d+(e+k)/10)/10)%10=5)
    (h2 : (d+1)%10+(d+(e+k)/10)%10=b)
    (h3 : (e+(d+1)/10)%10+(e+k)%10=c) :
    (b=1 ∧ c=8 ∧ d=10 ∧ e=3 ∧ k=1) ∨
    (b=1 ∧ c=17 ∧ d=10 ∧ e=8 ∧ k=0) ∨
    (b=10 ∧ c=8 ∧ d=14 ∧ e=13 ∧ k=1) ∨
    (b=10 ∧ c=17 ∧ d=14 ∧ e=18 ∧ k=0) := by
  have hq : (e+k)/10≤1 := by omega
  have hr : (d+(e+k)/10)/10≤1 := by omega
  have hr1 : (d+(e+k)/10)/10=1 := by omega
  rcases hb with rfl | rfl
  · have hd10 : d=10 := by omega
    subst d
    have hq0 : (e+k)/10=0 := by omega
    rcases hc with rfl | rfl
    · have hek : e=3 ∧ k=1 := by omega
      exact Or.inl ⟨rfl,rfl,rfl,hek.1,hek.2⟩
    · have hek : e=8 ∧ k=0 := by omega
      exact Or.inr (Or.inl ⟨rfl,rfl,rfl,hek.1,hek.2⟩)
  · have hd14 : d=14 := by omega
    subst d
    have hq1 : (e+k)/10=1 := by omega
    rcases hc with rfl | rfl
    · have hek : e=13 ∧ k=1 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,hek.1,hek.2⟩))
    · have hek : e=18 ∧ k=0 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,hek.1,hek.2⟩))

private theorem phase65_prefix12_formula (d e k : Nat) :
    prefixFrame closing65 [12,d,e] k =
      [2+(12+(d+(e+k)/10)/10)%10,
       (d+1)%10+(d+(e+k)/10)%10,
       (e+(d+1)/10)%10+(e+k)%10] := by
  simp [prefixFrame,closing65,digits,exitCarry]

/-- The same actual phase65 remainder supplies the displayed reverse-input0
carry. Both phase66 digits stay correlated with its phase65 preimage. -/
theorem phase65_prefix5_pairs_after12 (S T : List Nat) (b c : Nat)
    (hb : b=1 ∨ b=10) (hc : c=8 ∨ c=17)
    (h65 : Accept closing65 (12::S) (5::b::c::T)) :
    ∃ F, bounded F ∧
      ((b=1 ∧ c=8 ∧ S=10::3::F ∧ exitCarry F.reverse 0=1) ∨
       (b=1 ∧ c=17 ∧ S=10::8::F ∧ exitCarry F.reverse 0=0) ∨
       (b=10 ∧ c=8 ∧ S=14::13::F ∧ exitCarry F.reverse 0=1) ∨
       (b=10 ∧ c=17 ∧ S=14::18::F ∧ exitCarry F.reverse 0=0)) := by
  obtain ⟨d,e,F,rfl⟩ : ∃ d e F, S=d::e::F := by
    have hn := accepted_length closing65 (12::S) (5::b::c::T) (by decide) h65
    cases S with
    | nil => simp at hn
    | cons d S =>
      cases S with
      | nil => simp at hn
      | cons e F => exact ⟨d,e,F,rfl⟩
  have hd : d≤18 := h65.1 d (by simp)
  have he : e≤18 := h65.1 e (by simp)
  have bF : bounded F := fun z hz => h65.1 z (by simp [hz])
  have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
    (fun z hz => bF z (List.mem_reverse.mp hz))
  have hp := take_window_prefix closing65 [12,d,e] F
  have hw := h65.2.2.1
  change frameWindow closing65 ([12,d,e]++F)=[]++(5::b::c::T)++[4] at hw
  rw [hw] at hp
  have hp' : prefixFrame closing65 [12,d,e] (exitCarry F.reverse 0)=[5,b,c] := by
    simpa [closing65] using hp.symm
  rw [phase65_prefix12_formula] at hp'
  simp only [List.cons.injEq] at hp'
  have hs := phase65_next_two_scalar b c d e _ hb hc hd he hk
    hp'.1 hp'.2.1 hp'.2.2.1
  refine ⟨F,bF,?_⟩
  rcases hs with ⟨rfl,rfl,rfl,rfl,hk1⟩ | ⟨rfl,rfl,rfl,rfl,hk0⟩ |
    ⟨rfl,rfl,rfl,rfl,hk1⟩ | ⟨rfl,rfl,rfl,rfl,hk0⟩
  · exact Or.inl ⟨rfl,rfl,rfl,hk1⟩
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl,hk0⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,rfl,rfl,hk1⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨rfl,rfl,rfl,hk0⟩))

/-- Each independent original8,5 root has one of four correlated pairs of
actual phase65/66 triples. Phase67 and every displayed tail remain physical
parts of the same Q; no converse existence assertion is made. -/
theorem first228_prefix85_phase65_66_triples (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ F65 F66 F67, bounded F65 ∧ bounded F66 ∧ bounded F67 ∧
      Q ((76*k.val+219)%228)=13::6::9::F67 ∧ exitCarry F67.reverse 0=0 ∧
      ((Q ((76*k.val+218)%228)=5::1::8::F66 ∧
        Q ((76*k.val+217)%228)=12::10::3::F65 ∧ exitCarry F65.reverse 0=1) ∨
       (Q ((76*k.val+218)%228)=5::1::17::F66 ∧
        Q ((76*k.val+217)%228)=12::10::8::F65 ∧ exitCarry F65.reverse 0=0) ∨
       (Q ((76*k.val+218)%228)=5::10::8::F66 ∧
        Q ((76*k.val+217)%228)=12::14::13::F65 ∧ exitCarry F65.reverse 0=1) ∨
       (Q ((76*k.val+218)%228)=5::10::17::F66 ∧
        Q ((76*k.val+217)%228)=12::14::18::F65 ∧ exitCarry F65.reverse 0=0)) := by
  obtain ⟨A65,A66,hY,hcarry65,hA,h64⟩ :=
    first228_prefix85_phase64_65_66_sources Q h k T hroot
  obtain ⟨F67,bF67,hB,hcarry67⟩ := first228_prefix85_phase67_source Q h k T hroot
  let s : Nat := (76*k.val+217)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hm0 : s%76=65 := by dsimp [s]; omega
  have hm1 : (s+1)%76=66 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have hr1 : (76*k.val+218)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+219)%228=s+2 := by dsimp [s]; omega
  have hY' : Q s=12::A65 := by simpa only [s] using hY
  have hA' : Q (s+1)=5::A66 := by simpa only [hr1] using hA
  have hB' : Q (s+2)=13::6::9::F67 := by simpa only [hr2] using hB
  have hl := (literal_first228_iff_original Q).mpr h
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h65 : Accept closing65 (12::A65) (5::A66) := by
    simpa only [hm0,table65,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1,hY',hA'] using he0
  have h66 : Accept f8 (5::A66) (13::6::9::F67) := by
    simpa only [hm1,table66,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2,hA',hB'] using he1
  obtain ⟨b,c,F66,bF66,hA66,hb,hc⟩ := phase66_prefix1369_after5 A66 F67 h66
  have h65' : Accept closing65 (12::A65) (5::b::c::F66) := by
    simpa only [hA66] using h65
  obtain ⟨F65,bF65,hcases⟩ := phase65_prefix5_pairs_after12 A65 F66 b c hb hc h65'
  refine ⟨F65,F66,F67,bF65,bF66,bF67,hB,hcarry67,?_⟩
  rcases hcases with ⟨rfl,rfl,hS,hcarry⟩ | ⟨rfl,rfl,hS,hcarry⟩ |
    ⟨rfl,rfl,hS,hcarry⟩ | ⟨rfl,rfl,hS,hcarry⟩
  · exact Or.inl ⟨by simpa only [hA66] using hA,by simpa only [hS] using hY,hcarry⟩
  · exact Or.inr (Or.inl ⟨by simpa only [hA66] using hA,by simpa only [hS] using hY,hcarry⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨by simpa only [hA66] using hA,by simpa only [hS] using hY,hcarry⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨by simpa only [hA66] using hA,by simpa only [hS] using hY,hcarry⟩))

#print axioms phase66_prefix1369_after5
#print axioms phase65_prefix5_pairs_after12
#print axioms first228_prefix85_phase65_66_triples
end N228ClosingPrefix85
