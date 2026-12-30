import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.Phase72LowThird
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.SixEdges

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase72_one_four_ten (A B : List Nat)
    (h : Accept closing72 (1::4::A) (10::5::10::B)) :
    ∃ c E, A=c::E ∧ bounded E ∧ (c=6 ∨ c=15) := by
  cases A with
  | nil =>
    have hn := accepted_length closing72 [1,4] (10::5::10::B) (by decide) h
    simp at hn
  | cons c E =>
    have hc : c≤18 := h.1 c (by simp)
    have bE : bounded E := fun z hz => h.1 z (by simp [hz])
    have hk : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (by simpa [bounded] using bE)
    have he : (c+exitCarry E.reverse 1)/10≤1 := by omega
    have hg : (4+(c+exitCarry E.reverse 1)/10)/10=0 := by omega
    have hm : (4+(c+exitCarry E.reverse 1)/10)%10 =
        4+(c+exitCarry E.reverse 1)/10 := Nat.mod_eq_of_lt (by omega)
    have hp := take_window_prefix closing72 [1,4,c] E
    have hw := h.2.2.1
    change frameWindow closing72 ([1,4,c]++E) =
      []++(10::5::10::B)++[5] at hw
    rw [hw] at hp
    have hp' : prefixFrame closing72 [1,4,c] (exitCarry E.reverse 1) =
        [10,5,10] := by
      simpa [closing72] using hp.symm
    have hf : prefixFrame closing72 [1,4,c] (exitCarry E.reverse 1) =
        [10,5,c%10+(4+(c+exitCarry E.reverse 1)/10)] := by
      simp [prefixFrame,closing72,digits,exitCarry,hg,hm]
    rw [hf] at hp'
    have hcell := congrArg (fun L : List Nat => (L.drop 2).headD 0) hp'
    have hthird : c%10+(4+(c+exitCarry E.reverse 1)/10)=10 := by
      simpa using hcell
    have choices : c=6 ∨ c=15 := by
      have arithmetic : ∀ (c k : Nat), c≤18 → k≤1 →
          c%10+(4+(c+k)/10)=10 → c=6 ∨ c=15 := by
        intro c k hc hk h
        have hd := Nat.mod_add_div c 10
        have hcq : c/10=0 ∨ c/10=1 := by omega
        have hq : (c+k)/10=0 ∨ (c+k)/10=1 := by omega
        rcases hcq with hcq | hcq
        · rcases hq with hq | hq
          · left
            rw [hcq] at hd
            rw [hq] at h
            omega
          · have hc5 : c=5 := by
              rw [hcq] at hd
              rw [hq] at h
              omega
            subst c
            have hz : (5+k)/10=0 := Nat.div_eq_of_lt (by omega)
            omega
        · rcases hq with hq | hq
          · have hc16 : c=16 := by
              rw [hcq] at hd
              rw [hq] at h
              omega
            subst c
            have hp : (16+k)/10=1 := by omega
            omega
          · right
            rw [hcq] at hd
            rw [hq] at h
            omega
      exact arithmetic c (exitCarry E.reverse 1) hc hk hthird
    exact ⟨c,E,rfl,bE,choices⟩

/-- The same three actual incoming edges for a10,5,10 target restrict
the phase72 source to1,4,6 or1,4,15, with its physical suffix. -/
theorem phases70_72_prefix10510_source (P R U B : List Nat)
    (h70 : Accept closing70 P R)
    (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U (10::5::10::B)) :
    ∃ c E, U=1::4::c::E ∧ bounded E ∧ (c=6 ∨ c=15) := by
  obtain ⟨a,b,A,rfl,ha,hb⟩ :=
    N228ClosingPrefix856SixEdges.phase72_prefix105_preimage U (10::B) h72
  obtain ⟨rfl,rfl⟩ :=
    N228ClosingPrefix856SixEdges.literal_70_71_pair P R A a b ha hb h70 h71
  obtain ⟨c,E,rfl,bE,hc⟩ := phase72_one_four_ten A B h72
  exact ⟨c,E,rfl,bE,hc⟩

/-- Six necessary phase72 prefixes remain correlated with the same actual
phase73 word and its physical suffix carry. The original root tail is
arbitrary, and each of the three lap roots is handled independently. -/
theorem first228_prefix86_phase72_six_cases (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::6::T) :
    ∃ A B,
      ((Q ((76*k.val+225)%228)=10::1::0::B ∧
          exitCarry B.reverse 0=0 ∧
          (Q ((76*k.val+224)%228)=1::0::0::A ∨
            (Q ((76*k.val+224)%228)=10::9::9::A ∧
              exitCarry A.reverse 1=1))) ∨
       (Q ((76*k.val+225)%228)=10::5::10::B ∧
          exitCarry B.reverse 0=0 ∧
          (Q ((76*k.val+224)%228)=1::4::6::A ∨
            Q ((76*k.val+224)%228)=1::4::15::A)) ∨
       (Q ((76*k.val+225)%228)=10::5::9::B ∧
          exitCarry B.reverse 0=1 ∧
          (Q ((76*k.val+224)%228)=1::4::5::A ∨
            Q ((76*k.val+224)%228)=1::4::14::A))) := by
  obtain ⟨b,c,B,hV,hcase⟩ := first228_prefix86_phase73_sharp Q h k T hroot
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+222)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=70 := by dsimp [s]; omega
  have hm1 : (s+1)%76=71 := by dsimp [s]; omega
  have hm2 : (s+2)%76=72 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have hr2 : (76*k.val+224)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+225)%228=s+3 := by dsimp [s]; omega
  have h70 : Accept closing70 (Q s) (Q (s+1)) := by
    simpa only [hm0,N228ClosingPrefix856SixEdges.table70,
      Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using hl s hs
  have h71 : Accept closing71 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,N228ClosingPrefix856SixEdges.table71,
      Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using hl (s+1) hs1
  have h72 : Accept closing72 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,N228ClosingPrefix856FourEdges.table72,
      Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using hl (s+2) hs2
  have hV' : Q (s+3)=10::b::c::B := by
    simpa only [hr3] using hV
  have h72' : Accept closing72 (Q (s+2)) (10::b::c::B) := by
    simpa only [hV'] using h72
  rcases hcase with ⟨rfl,rfl,hB⟩|⟨rfl,rfl,hB⟩|⟨rfl,rfl,hB⟩
  · obtain ⟨A,hA⟩ := literal_71_72_prefix1010_source
      (Q (s+1)) (Q (s+2)) B h71 h72'
    have hA' : Q ((76*k.val+224)%228)=1::0::0::A ∨
        (Q ((76*k.val+224)%228)=10::9::9::A ∧
          exitCarry A.reverse 1=1) := by
      simpa only [hr2] using hA
    exact ⟨A,B,Or.inl ⟨hV,hB,hA'⟩⟩
  · obtain ⟨d,A,hA,_,hd⟩ := phases70_72_prefix10510_source
      (Q s) (Q (s+1)) (Q (s+2)) B h70 h71 h72'
    have hA' : Q ((76*k.val+224)%228)=1::4::6::A ∨
        Q ((76*k.val+224)%228)=1::4::15::A := by
      rcases hd with rfl|rfl
      · exact Or.inl (by simpa only [hr2] using hA)
      · exact Or.inr (by simpa only [hr2] using hA)
    exact ⟨A,B,Or.inr (Or.inl ⟨hV,hB,hA'⟩)⟩
  · obtain ⟨d,A,hA,_,hd⟩ := N228ClosingPrefix85.phases70_72_prefix1059_source
      (Q s) (Q (s+1)) (Q (s+2)) B h70 h71 h72'
    have hA' : Q ((76*k.val+224)%228)=1::4::5::A ∨
        Q ((76*k.val+224)%228)=1::4::14::A := by
      rcases hd with rfl|rfl
      · exact Or.inl (by simpa only [hr2] using hA)
      · exact Or.inr (by simpa only [hr2] using hA)
    exact ⟨A,B,Or.inr (Or.inr ⟨hV,hB,hA'⟩)⟩

#print axioms phases70_72_prefix10510_source
#print axioms first228_prefix86_phase72_six_cases
end N228ClosingPrefix86
