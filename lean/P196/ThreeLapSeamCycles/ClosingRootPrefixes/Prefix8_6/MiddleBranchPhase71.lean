import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.EightEdges.Core

namespace N228ClosingPrefix86
open N152CarrySeparation NeutralRunInverse TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
open N228ClosingPrefix856FourEdges N228ClosingPrefix856SixEdges
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem middlebranch_third_scalar (d k c : Nat)
    (hd : d≤18) (hk : k≤1) (hc : c=6 ∨ c=15)
    (ht : (d+k)/10=1)
    (h : (d+1)%10+(d+k)%10=c) :
    (c=6 ∧ d=12 ∧ k=1) ∨ (c=15 ∧ d=17 ∧ k=0) := by
  have hlow : 10≤d := by
    have hcases : (d=9 ∧ k=1) ∨ 10≤d := by omega
    rcases hcases with ⟨rfl,rfl⟩ | hh
    · simp at h
      omega
    · exact hh
  have hq : (d+1)/10=1 := by omega
  have hdec1 := Nat.mod_add_div (d+1) 10
  have hdec2 := Nat.mod_add_div (d+k) 10
  rw [hq] at hdec1
  rw [ht] at hdec2
  rcases hc with hc | hc
  · exact Or.inl ⟨hc,by omega,by omega⟩
  · exact Or.inr ⟨hc,by omega,by omega⟩

private theorem middlebranch_prefix1011_formula (d k : Nat) :
    prefixFrame closing71 [10,11,d] k =
      [(10+(11+(d+k)/10)/10)%10,
       2+(11+(d+k)/10)%10,
       (d+1)%10+(d+k)%10] := by
  simp [prefixFrame,closing71,digits,exitCarry]

/-- Reuse the accepted10,11 pair preimage and refine only its third cell.
The reverse-input0 carry belongs to the same physical remainder F. -/
theorem phase71_prefix146_or1415_preimage (R E : List Nat) (c : Nat)
    (hc : c=6 ∨ c=15) (h71 : Accept closing71 R (1::4::c::E)) :
    ∃ F, bounded F ∧
      ((c=6 ∧ R=10::11::12::F ∧ exitCarry F.reverse 0=1) ∨
       (c=15 ∧ R=10::11::17::F ∧ exitCarry F.reverse 0=0)) := by
  obtain ⟨A,rfl⟩ := N228ClosingPrefix856EightEdges.phase71_prefix14_preimage R (c::E) h71
  cases A with
  | nil =>
    have hn := accepted_length closing71 [10,11] (1::4::c::E) (by decide) h71
    simp at hn
  | cons d F =>
    have hd : d≤18 := h71.1 d (by simp)
    have bF : bounded F := fun z hz => h71.1 z (by simp [hz])
    have hk : exitCarry F.reverse 0≤1 := exit_bound F.reverse 0 (by decide)
      (fun z hz => bF z (List.mem_reverse.mp hz))
    have hp := take_window_prefix closing71 [10,11,d] F
    have hw := h71.2.2.1
    change frameWindow closing71 ([10,11,d]++F)=
      []++(1::4::c::E)++[10] at hw
    rw [hw] at hp
    have hp' : prefixFrame closing71 [10,11,d] (exitCarry F.reverse 0)=
        [1,4,c] := by
      simpa [closing71] using hp.symm
    rw [middlebranch_prefix1011_formula] at hp'
    simp only [List.cons.injEq] at hp'
    have h2 := hp'.2.1
    have ht : (d+exitCarry F.reverse 0)/10=1 := by
      have hcases : (d+exitCarry F.reverse 0)/10=0 ∨
          (d+exitCarry F.reverse 0)/10=1 := by omega
      rcases hcases with hz | ho
      · rw [hz] at h2
        simp at h2
      · exact ho
    have hchoices := middlebranch_third_scalar d (exitCarry F.reverse 0) c
      hd hk hc ht hp'.2.2.1
    refine ⟨F,bF,?_⟩
    rcases hchoices with ⟨hc,rfl,hk⟩ | ⟨hc,rfl,hk⟩
    · exact Or.inl ⟨hc,rfl,hk⟩
    · exact Or.inr ⟨hc,rfl,hk⟩

/-- The actual phase71 edge of each independent First228 lap retains the
same phase72 target, phase71 source and reverse-input0 source suffix carry.
This is conditional predecessor structure, with no width or root-prefix premise. -/
theorem first228_phase224_prefix146_or1415_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (c : Nat) (E : List Nat)
    (hc : c=6 ∨ c=15)
    (ht : Q ((76*k.val+224)%228)=1::4::c::E) :
    ∃ F, bounded F ∧
      ((c=6 ∧ Q ((76*k.val+223)%228)=10::11::12::F ∧
          exitCarry F.reverse 0=1) ∨
       (c=15 ∧ Q ((76*k.val+223)%228)=10::11::17::F ∧
          exitCarry F.reverse 0=0)) := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+223)%228
  have hk := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hn : s+1<228 := by dsimp [s]; omega
  have hm : s%76=71 := by dsimp [s]; omega
  have hi : s+1=(76*k.val+224)%228 := by dsimp [s]; omega
  have he := hl s hs
  have he' : Accept closing71 (Q s) (Q (s+1)) := by
    simpa only [hm,table71,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hn] using he
  have h71 : Accept closing71 (Q ((76*k.val+223)%228)) (1::4::c::E) := by
    simpa only [hi,ht] using he'
  exact phase71_prefix146_or1415_preimage
    (Q ((76*k.val+223)%228)) E c hc h71

#print axioms phase71_prefix146_or1415_preimage
#print axioms first228_phase224_prefix146_or1415_source
end N228ClosingPrefix86
