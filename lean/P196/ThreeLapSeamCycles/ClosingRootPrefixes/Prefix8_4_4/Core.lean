import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_4_4.Scalars
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core
import P196.SeamPeriod76.LiteralCheckerBridge.PeriodicAdapter

namespace N228ClosingPrefix844
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 200000
open Finite

private theorem prefix_formula (a b d k : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hd : d ≤ 18) (hk : k ≤ 1) :
    prefixFrame closingEven [a,b,d] k =
      [a%10+(5+(a+(b+(d+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(d+k)/10)/10)%10,
       (d+(b+a/10)/10)%10+(b+(d+k)/10)%10] := by
  have h1 : (d+k)/10 ≤ 1 := by omega
  have h2 : (b+(d+k)/10)/10 ≤ 1 := by omega
  have h3 : (a+(b+(d+k)/10)/10)/10 ≤ 1 := by omega
  have ht : (a+(b+(d+k)/10)/10)/10=0 ∨ (a+(b+(d+k)/10)/10)/10=1 := by omega
  rcases ht with hz | hz <;> simp [prefixFrame,closingEven,digits,exitCarry,hz]

theorem prefix642_preimage (a b d k : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18) (hd : d ≤ 18) (hk : k ≤ 1)
    (hp : prefixFrame closingEven [a,b,d] k = [6,4,2]) :
    b=12 ∧ d=9 ∧ k=0 ∧ (b+a/10)/10=1 := by
  have h1 : (d+k)/10 ≤ 1 := by omega
  have h2 : (b+(d+k)/10)/10 ≤ 1 := by omega
  rw [prefix_formula a b d k ha hb hd hk] at hp
  simp only [List.cons.injEq] at hp
  have haa : a=1 ∨ a=10 := head_checked ⟨a,Nat.lt_succ_of_le ha⟩
    ⟨(b+(d+k)/10)/10,Nat.lt_succ_of_le h2⟩ hp.1
  rcases haa with rfl | rfl
  · have hbb : b=3 ∨ b=12 := second_checked ⟨0,by decide⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨(d+k)/10,Nat.lt_succ_of_le h1⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact third_checked ⟨0,by decide⟩ ⟨0,by decide⟩
        ⟨d,Nat.lt_succ_of_le hd⟩ ⟨k,Nat.lt_succ_of_le hk⟩ hp.2.2.1
    · exact third_checked ⟨0,by decide⟩ ⟨1,by decide⟩
        ⟨d,Nat.lt_succ_of_le hd⟩ ⟨k,Nat.lt_succ_of_le hk⟩ hp.2.2.1
  · have hbb : b=3 ∨ b=12 := second_checked ⟨1,by decide⟩
      ⟨b,Nat.lt_succ_of_le hb⟩ ⟨(d+k)/10,Nat.lt_succ_of_le h1⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact third_checked ⟨1,by decide⟩ ⟨0,by decide⟩
        ⟨d,Nat.lt_succ_of_le hd⟩ ⟨k,Nat.lt_succ_of_le hk⟩ hp.2.2.1
    · exact third_checked ⟨1,by decide⟩ ⟨1,by decide⟩
        ⟨d,Nat.lt_succ_of_le hd⟩ ⟨k,Nat.lt_succ_of_le hk⟩ hp.2.2.1

#print axioms prefix642_preimage
end N228ClosingPrefix844

namespace N228ClosingPrefix844
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem phase74_prefix642_structure (P T : List Nat)
    (h : Accept closingEven P (6::4::2::T)) :
    ∃ a A, P=a::12::9::A ∧ (12+a/10)/10=1 ∧ exitCarry A.reverse 1=0 := by
  have hlen := accepted_length closingEven P (6::4::2::T) (by decide) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hd := h.1 d (by simp)
        have hk : exitCarry A.reverse 1≤1 :=
          exit_bound A.reverse 1 (by decide)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp := take_window_prefix closingEven [a,b,d] A
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,d]++A) = []++(6::4::2::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) = [6,4,2] := by
          simpa [closingEven] using hp.symm
        obtain ⟨hb12,hd9,hzero,hcarry⟩ := prefix642_preimage a b d _ ha hb hd hk hp'
        subst b; subst d
        exact ⟨a,A,rfl,hcarry,hzero⟩

theorem prefix129_last_ge_nine (a d k : Nat)
    (hl : (12+a/10)/10=1) (he : (d+k)/10=0) :
    9 ≤ (prefixFrame closingEven [a,12,9,d] k).getLastD 0 := by
  by_cases hg : (a+1)/10=0
  all_goals
    simp [prefixFrame,closingEven,digits,exitCarry,he,hl,hg] <;> omega

theorem phase74_prefix642_tail (P T : List Nat)
    (h : Accept closingEven P (6::4::2::T)) :
    ∃ c U, T=c::U ∧ 9≤c := by
  obtain ⟨a,A,rfl,hl,hA⟩ := phase74_prefix642_structure P T h
  cases A with
  | nil => simp [exitCarry] at hA
  | cons d D =>
    have hlen := accepted_length closingEven (a::12::9::d::D) (6::4::2::T) (by decide) h
    cases T with
    | nil => simp at hlen
    | cons c U =>
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hA
      have hp := take_window_prefix closingEven [a,12,9,d] D
      have hw := h.2.2.1
      change frameWindow closingEven ([a,12,9,d]++D) = []++(6::4::2::c::U)++[2] at hw
      rw [hw] at hp
      have hp' : prefixFrame closingEven [a,12,9,d] (exitCarry D.reverse 1) = [6,4,2,c] := by
        simpa [closingEven] using hp.symm
      have hn := prefix129_last_ge_nine a d (exitCarry D.reverse 1) hl hA
      rw [hp'] at hn
      exact ⟨c,U,rfl,by simpa using hn⟩

#print axioms phase74_prefix642_tail
end N228ClosingPrefix844

namespace N228ClosingPrefix844
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem literal_closing_prefix84_third (P Z T : List Nat) (z : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (8::4::z::T)) : z=18 := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::4::z::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 4::z::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=2 := by omega
      have hgC : exitCarry C.reverse 0=0 := by omega
      subst c
      have wt' : z::T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
        simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
      obtain ⟨d,D,rfl,hd⟩ := phase74_prefix642_tail P C h74
      have bd := bC d (by simp)
      have bD : bounded D := fun z hz => bC z (by simp [hz])
      have hD := exit_bound D.reverse 0 (by decide) (by simpa [bounded] using bD)
      rw [N152CarrySeparation.TerminalPrefixProduct.high_cons] at hgC
      rw [aligned_cons] at wt'
      simp only [List.cons_append,List.cons.injEq] at wt'
      omega

/-- In particular, the entire prefix844 family is impossible. -/
theorem literal_closing_no_prefix844 (P Z T : List Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (8::4::4::T)) : False := by
  have h := literal_closing_prefix84_third P Z T 4 h74 h75
  omega

#print axioms literal_closing_prefix84_third
#print axioms literal_closing_no_prefix844
end N228ClosingPrefix844

namespace N228ClosingPrefix844
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge MovingWall N76CycleLift N228ClosingPrefix
set_option Elab.async false
set_option maxHeartbeats 1000000

theorem original_closing_prefix84_third (P Z T : List Nat) (z : Nat)
    (h74 : mwedgeOK 10 (localEdge 74 P Z) = true)
    (h75 : mwedgeOK 10 (localEdge 75 Z (8::4::z::T)) = true) : z=18 := by
  apply literal_closing_prefix84_third P Z T z
  · simpa only [table74] using (table_accept_iff_original 74 (by decide) P Z).mpr h74
  · simpa only [table75] using (table_accept_iff_original 75 (by decide) Z (8::4::z::T)).mpr h75

/-- The two actual incoming original edges force the third coefficient to
be eighteen after root prefix84, at every independently indexed lap root. -/
theorem first228_prefix84_third (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) (z : Nat)
    (hroot : Q (76*k.val)=8::4::z::T) : z=18 := by
  have hl := (literal_first228_iff_original Q).mpr h
  let s : Nat := (76*k.val+226)%228
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=74 := by dsimp [s]; omega
  have hm1 : (s+1)%76=75 := by dsimp [s]; omega
  have hz : (s+2)%228=76*k.val := by dsimp [s]; omega
  have he0 := hl s hs
  have he1 := hl (s+1) hs1
  have h74 : Accept closingEven (Q s) (Q (s+1)) := by
    simpa only [hm,table74,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1] using he0
  have h75 : Accept closingOdd (Q (s+1)) (8::4::z::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  exact literal_closing_prefix84_third (Q s) (Q (s+1)) T z h74 h75

theorem original_closing_no_prefix844 (P Z T : List Nat)
    (h74 : mwedgeOK 10 (localEdge 74 P Z) = true)
    (h75 : mwedgeOK 10 (localEdge 75 Z ([8,4,4]++T)) = true) : False := by
  have h := original_closing_prefix84_third P Z T 4 h74 h75
  omega

theorem first228_no_prefix844 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [8,4,4]++T := by
  intro hroot
  have h := first228_prefix84_third Q h k T 4 hroot
  omega

#print axioms original_closing_prefix84_third
#print axioms first228_prefix84_third
#print axioms original_closing_no_prefix844
#print axioms first228_no_prefix844
end N228ClosingPrefix844
