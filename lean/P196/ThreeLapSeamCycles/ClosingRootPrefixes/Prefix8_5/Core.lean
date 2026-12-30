import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_5_6.FourEdges.Core

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The actual phase75 edge ending in 8,5 fixes the preceding 6,4,2 prefix
and the reverse carry of the same remaining word. The remainder may be empty. -/
theorem phase75_prefix85_structure (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ C, Z=6::4::2::C ∧ bounded C ∧ exitCarry C.reverse 0=1 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::5::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 5::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=2 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      refine ⟨C,rfl,bC,hgC,?_⟩
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2

private theorem phase74_six_head (a : Nat) (A T : List Nat)
    (h : Accept closingEven (a::A) (6::T)) : a=1 ∨ a=10 := by
  have ha : a≤18 := h.1 a (by simp)
  let k := exitCarry A.reverse 1
  have hk : k≤1 := exit_bound A.reverse 1 (by decide)
    (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
  have hp := take_window_prefix closingEven [a] A
  have hw := h.2.2.1
  change frameWindow closingEven ([a]++A)=[]++(6::T)++[2] at hw
  rw [hw] at hp
  have hp' : prefixFrame closingEven [a] k=[6] := by
    simpa [closingEven,k] using hp.symm
  have hv := congrArg (fun L : List Nat => L.headD 0) hp'
  have hq : (a+k)/10=0 ∨ (a+k)/10=1 := by omega
  have hh : a%10+(5+(a+k)/10)=6 := by
    rcases hq with hq|hq
    all_goals simpa [prefixFrame,closingEven,digits,exitCarry,hq] using hv
  exact N228ClosingPrefix844.Finite.head_checked
    ⟨a,by omega⟩ ⟨k,by omega⟩ hh

/-- Four shared closing edges force the general 8,5 root's actual predecessor
to start with1,12,9. Both physical remaining words and their opposite carry
requirements are retained. No third root coefficient or width premise is used. -/
theorem literal_closing_prefix85_source (U V W Z T : List Nat)
    (h72 : Accept N228ClosingPrefix856FourEdges.closing72 U V)
    (h73 : Accept f1 V W)
    (h74 : Accept closingEven W Z)
    (h75 : Accept closingOdd Z (8::5::T)) :
    ∃ A C, W=1::12::9::A ∧ exitCarry A.reverse 1=0 ∧
      Z=6::4::2::C ∧ bounded C ∧ exitCarry C.reverse 0=1 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
  obtain ⟨C,rfl,bC,hC,hT⟩ := phase75_prefix85_structure Z T h75
  obtain ⟨a,A,rfl,hl,hA⟩ :=
    N228ClosingPrefix844.phase74_prefix642_structure W C h74
  have ha := phase74_six_head a (12::9::A) (4::2::C) h74
  rcases ha with ha|ha
  · subst a
    exact ⟨A,C,rfl,hA,rfl,bC,hC,hT⟩
  · subst a
    exact False.elim
      (N228ClosingPrefix856FourEdges.literal_72_73_no_prefix10129 U V A h72 h73)

/-- The complete actual four-edge closing cut at each independent lap root.
This is necessary structure for the whole leading pair8,5, not an exclusion
or an existence claim. All finite tails and the wrap from227 to0 are retained. -/
theorem first228_prefix85_closing_cut (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat)
    (hroot : Q (76*k.val)=[8,5]++T) :
    ∃ A C, Q ((76*k.val+226)%228)=1::12::9::A ∧
      exitCarry A.reverse 1=0 ∧
      Q ((76*k.val+227)%228)=6::4::2::C ∧ bounded C ∧
      exitCarry C.reverse 0=1 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
  change Q (76*k.val)=8::5::T at hroot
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
  have hr2 : (76*k.val+226)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+227)%228=s+3 := by dsimp [s]; omega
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
  obtain ⟨A,C,hW,hA,hZ,bC,hC,hT⟩ := literal_closing_prefix85_source
    (Q s) (Q (s+1)) (Q (s+2)) (Q (s+3)) T h72 h73 h74 h75
  refine ⟨A,C,?_,hA,?_,bC,hC,hT⟩
  · simpa only [hr2] using hW
  · simpa only [hr3] using hZ

#print axioms phase75_prefix85_structure
#print axioms literal_closing_prefix85_source
#print axioms first228_prefix85_closing_cut
end N228ClosingPrefix85
