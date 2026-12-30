import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Phase73Tail
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.SixEdges.Core

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase72_one_four_third (A B : List Nat)
    (h : Accept closing72 (1::4::A) (10::5::9::B)) :
    ∃ c E, A=c::E ∧ bounded E ∧ (c=5 ∨ c=14) := by
  cases A with
  | nil =>
    have hn := accepted_length closing72 [1,4] (10::5::9::B) (by decide) h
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
      []++(10::5::9::B)++[5] at hw
    rw [hw] at hp
    have hp' : prefixFrame closing72 [1,4,c] (exitCarry E.reverse 1) =
        [10,5,9] := by
      simpa [closing72] using hp.symm
    have hf : prefixFrame closing72 [1,4,c] (exitCarry E.reverse 1) =
        [10,5,c%10+(4+(c+exitCarry E.reverse 1)/10)] := by
      simp [prefixFrame,closing72,digits,exitCarry,hg,hm]
    rw [hf] at hp'
    have hcell := congrArg (fun L : List Nat => (L.drop 2).headD 0) hp'
    have hthird : c%10+(4+(c+exitCarry E.reverse 1)/10)=9 := by
      simpa using hcell
    have choices : c=5 ∨ c=14 := by
      have arithmetic : ∀ (c k : Nat), c≤18 → k≤1 →
          c%10+(4+(c+k)/10)=9 → c=5 ∨ c=14 := by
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
          · have hc4 : c=4 := by
              rw [hcq] at hd
              rw [hq] at h
              omega
            subst c
            have hz : (4+k)/10=0 := Nat.div_eq_of_lt (by omega)
            omega
        · rcases hq with hq | hq
          · have hc15 : c=15 := by
              rw [hcq] at hd
              rw [hq] at h
              omega
            subst c
            have hp : (15+k)/10=1 := by omega
            omega
          · right
            rw [hcq] at hd
            rw [hq] at h
            omega
      exact arithmetic c (exitCarry E.reverse 1) hc hk hthird
    exact ⟨c,E,rfl,bE,choices⟩

/-- Three shared incoming edges for an actual10,5,9 target retain only
phase72 source prefixes1,4,5 and1,4,14 with the physical source tail. -/
theorem phases70_72_prefix1059_source (P R U B : List Nat)
    (h70 : Accept closing70 P R)
    (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U (10::5::9::B)) :
    ∃ c E, U=1::4::c::E ∧ bounded E ∧ (c=5 ∨ c=14) := by
  obtain ⟨a,b,A,rfl,ha,hb⟩ :=
    N228ClosingPrefix856SixEdges.phase72_prefix105_preimage U (9::B) h72
  obtain ⟨rfl,rfl⟩ :=
    N228ClosingPrefix856SixEdges.literal_70_71_pair P R A a b ha hb h70 h71
  obtain ⟨c,E,rfl,bE,hc⟩ := phase72_one_four_third A B h72
  exact ⟨c,E,rfl,bE,hc⟩

/-- Six actual incoming edges for the whole leading pair8,5 retain the same
phase72 and phase73 words, their physical tails, and both phase73 exits.
No third root coefficient or fixed width is assumed. -/
theorem literal_six_closing_prefix85_source (P R U V W Z T : List Nat)
    (h70 : Accept closing70 P R) (h71 : Accept closing71 R U)
    (h72 : Accept closing72 U V) (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ c E b D, U=1::4::c::E ∧ bounded E ∧ (c=5 ∨ c=14) ∧
      V=10::5::9::b::D ∧ bounded D ∧ 9≤b ∧ b≤14 ∧
      exitCarry (b::D) 0=0 ∧ exitCarry (b::D).reverse 0=1 := by
  obtain ⟨b,D,A,hV,bD,hlo,hhi,hB0,hB1,hW,hAlign,hA⟩ :=
    literal_closing_prefix85_phase73_tail U V W Z T h72 h73 h74 h75
  have h72' : Accept closing72 U (10::5::9::b::D) := by
    simpa only [hV] using h72
  obtain ⟨c,E,hU,bE,hc⟩ :=
    phases70_72_prefix1059_source P R U (b::D) h70 h71 h72'
  exact ⟨c,E,b,D,hU,bE,hc,hV,bD,hlo,hhi,hB0,hB1⟩

/-- All three actual roots retain the same two predecessor words.
Necessary structure only; no equal-root or fixed-width premise. -/
theorem first228_prefix85_six_edge_source (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ c E b D, Q ((76*k.val+224)%228)=1::4::c::E ∧
      bounded E ∧ (c=5 ∨ c=14) ∧
      Q ((76*k.val+225)%228)=10::5::9::b::D ∧ bounded D ∧
      9≤b ∧ b≤14 ∧ exitCarry (b::D) 0=0 ∧
      exitCarry (b::D).reverse 0=1 := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+222)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hs5 : s+5<228 := by dsimp [s]; omega
  have hm0 : s%76=70 := by dsimp [s]; omega
  have hm1 : (s+1)%76=71 := by dsimp [s]; omega
  have hm2 : (s+2)%76=72 := by dsimp [s]; omega
  have hm3 : (s+3)%76=73 := by dsimp [s]; omega
  have hm4 : (s+4)%76=74 := by dsimp [s]; omega
  have hm5 : (s+5)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have ha4 : s+4+1=s+5 := by omega
  have ha5 : s+5+1=s+6 := by omega
  have hz : (s+6)%228=76*k.val := by dsimp [s]; omega
  have hr2 : (76*k.val+224)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+225)%228=s+3 := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have he4 := hl (s+4) hs4
  have he5 := hl (s+5) hs5
  have h70 : Accept closing70 (Q s) (Q (s+1)) := by
    simpa only [hm0,table70,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h71 : Accept closing71 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table71,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h72 : Accept closing72 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table72,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h73 : Accept f1 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table73,Nat.mod_eq_of_lt hs3,ha3,Nat.mod_eq_of_lt hs4] using he3
  have h74 : Accept closingEven (Q (s+4)) (Q (s+5)) := by
    simpa only [hm4,table74,Nat.mod_eq_of_lt hs4,ha4,Nat.mod_eq_of_lt hs5] using he4
  have h75 : Accept closingOdd (Q (s+5)) (8::5::T) := by
    simpa only [hm5,table75,Nat.mod_eq_of_lt hs5,ha5,hz,hroot] using he5
  obtain ⟨c,E,b,D,hU,bE,hc,hV,bD,hlo,hhi,hB0,hB1⟩ :=
    literal_six_closing_prefix85_source
      (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) (Q (s+4)) (Q (s+5))
      T h70 h71 h72 h73 h74 h75
  refine ⟨c,E,b,D,?_,bE,hc,?_,bD,hlo,hhi,hB0,hB1⟩
  · simpa only [hr2] using hU
  · simpa only [hr3] using hV

#print axioms phases70_72_prefix1059_source
#print axioms literal_six_closing_prefix85_source
#print axioms first228_prefix85_six_edge_source
end N228ClosingPrefix85
