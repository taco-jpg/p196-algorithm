import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5.Core
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_6.Phase73Sharp

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem phase73_prefix1059_exact_tail (B A : List Nat)
    (hB : exitCarry B.reverse 0=1)
    (h73 : Accept f1 (10::5::9::B) (1::12::9::A)) :
    A=NeutralRunInverse.aligned B 0 0 ∧ exitCarry B 0=0 := by
  have hw := ((accept1 (10::5::9::B) (1::12::9::A)).mp h73).2.2
  rw [odd_window] at hw
  have ht : NeutralRunInverse.aligned B 0 0++[5+exitCarry B 0+5] =
      A++[10] := by
    simp [aligned_cons,high_cons,hB,exitCarry] at hw
    exact hw.2.2
  have hr := congrArg List.reverse ht
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.cons.injEq] at hr
  have heq := congrArg List.reverse hr.2
  refine ⟨?_,?_⟩
  · simpa only [List.reverse_reverse] using heq.symm
  · omega

private theorem phase73_tail_head_bound (b : Nat) (D : List Nat)
    (hb : b≤18) (hD : bounded D)
    (hB : exitCarry (b::D).reverse 0=1)
    (hA : exitCarry (NeutralRunInverse.aligned (b::D) 0 0).reverse 1=0) :
    9≤b ∧ b≤14 := by
  have hk := exit_bound D.reverse 0 (by decide)
    (by simpa [bounded] using hD)
  rw [high_cons] at hB
  rw [aligned_cons,high_cons] at hA
  simp only [Nat.add_zero] at hA
  have hhead : b%10+(b+exitCarry D.reverse 0)%10≤9 := by omega
  constructor <;> omega

/-- The same four closing edges constrain the full physical phase73 tail.
The terminal output cell forces its forward exit to zero; its reverse exit
is one, and its aligned image has reverse exit zero. Hence its first cell
is between9 and14. No root third coefficient or fixed width is assumed. -/
theorem literal_closing_prefix85_phase73_tail (U V W Z T : List Nat)
    (h72 : Accept N228ClosingPrefix856FourEdges.closing72 U V)
    (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ b D A, V=10::5::9::b::D ∧ bounded D ∧ 9≤b ∧ b≤14 ∧
      exitCarry (b::D) 0=0 ∧ exitCarry (b::D).reverse 0=1 ∧
      W=1::12::9::A ∧ A=NeutralRunInverse.aligned (b::D) 0 0 ∧
      exitCarry A.reverse 1=0 := by
  obtain ⟨A,C,hW,hA,hZ,bC,hC,hT⟩ :=
    literal_closing_prefix85_source U V W Z T h72 h73 h74 h75
  have h73' : Accept f1 V (1::12::9::A) := by
    simpa only [hW] using h73
  obtain ⟨B,hV,hB⟩ :=
    N228ClosingPrefix86.phases72_73_prefix1129_preimage U V A h72 h73'
  have h73'' : Accept f1 (10::5::9::B) (1::12::9::A) := by
    simpa only [hV] using h73'
  obtain ⟨hAlign,hB0⟩ := phase73_prefix1059_exact_tail B A hB h73''
  cases B with
  | nil => simp [exitCarry] at hB
  | cons b D =>
    have hb : b≤18 := h73''.1 b (by simp)
    have hD : bounded D := fun x hx => h73''.1 x (by simp [hx])
    have hAligned : exitCarry
        (NeutralRunInverse.aligned (b::D) 0 0).reverse 1=0 := by
      simpa only [hAlign] using hA
    obtain ⟨hlo,hhi⟩ := phase73_tail_head_bound b D hb hD hB hAligned
    exact ⟨b,D,A,hV,hD,hlo,hhi,hB0,hB,hW,hAlign,hA⟩

/-- Full phase73 tail identities at all three actual lap roots, retaining
the same phase74 word and the actual227-to0 terminal edge. -/
theorem first228_prefix85_phase73_tail (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=8::5::T) :
    ∃ b D A, Q ((76*k.val+225)%228)=10::5::9::b::D ∧
      bounded D ∧ 9≤b ∧ b≤14 ∧
      exitCarry (b::D) 0=0 ∧ exitCarry (b::D).reverse 0=1 ∧
      Q ((76*k.val+226)%228)=1::12::9::A ∧
      A=NeutralRunInverse.aligned (b::D) 0 0 ∧ exitCarry A.reverse 1=0 := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+224)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hm0 : s%76=72 := by dsimp [s]; omega
  have hm1 : (s+1)%76=73 := by dsimp [s]; omega
  have hm2 : (s+2)%76=74 := by dsimp [s]; omega
  have hm3 : (s+3)%76=75 := by dsimp [s]; omega
  have ha1 : s+1+1=s+2 := by omega
  have ha2 : s+2+1=s+3 := by omega
  have ha3 : s+3+1=s+4 := by omega
  have hz : (s+4)%228=76*k.val := by dsimp [s]; omega
  have hr1 : (76*k.val+225)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+226)%228=s+2 := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have he2 := hl (s+2) hs2
  have he3 := hl (s+3) hs3
  have h72 : Accept N228ClosingPrefix856FourEdges.closing72 (Q s) (Q (s+1)) := by
    simpa only [hm0,N228ClosingPrefix856FourEdges.table72,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h73 : Accept f1 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,N228ClosingPrefix856FourEdges.table73,Nat.mod_eq_of_lt hs1,ha1,Nat.mod_eq_of_lt hs2] using he1
  have h74 : Accept closingEven (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table74,Nat.mod_eq_of_lt hs2,ha2,Nat.mod_eq_of_lt hs3] using he2
  have h75 : Accept closingOdd (Q (s+3)) (8::5::T) := by
    simpa only [hm3,table75,Nat.mod_eq_of_lt hs3,ha3,hz,hroot] using he3
  obtain ⟨b,D,A,hV,hD,hlo,hhi,hB0,hB,hW,hAlign,hA⟩ :=
    literal_closing_prefix85_phase73_tail
      (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75
  refine ⟨b,D,A,?_,hD,hlo,hhi,hB0,hB,?_,hAlign,hA⟩
  · simpa only [hr1] using hV
  · simpa only [hr2] using hW

#print axioms literal_closing_prefix85_phase73_tail
#print axioms first228_prefix85_phase73_tail
end N228ClosingPrefix85
