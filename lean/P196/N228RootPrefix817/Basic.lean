import P196.N228ClosingPrefix817.Core
import P196.N228RootPrefix817.Early
import P196.N228RootPrefix817.Late
import P196.N76LiteralBridge.PeriodicAdapter

namespace N228RootPrefix817
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

open MovingWall N76CycleLift N228ClosingPrefix N228ClosingPrefix817

theorem no_literal_opening_family (Q : Nat → List Nat)
    (h0 : HasPrefix prefixes0 (Q 0))
    (hE : ∀ t, t<23 → Accept (tableFrame t) (Q t) (Q (t+1))) : False := by
  have h1 := step0 (Q 0) (Q 1) (hE 0 (by decide)) h0
  have h2 := step1 (Q 1) (Q 2) (hE 1 (by decide)) h1
  have h3 := step2 (Q 2) (Q 3) (hE 2 (by decide)) h2
  have h4 := step3 (Q 3) (Q 4) (hE 3 (by decide)) h3
  have h5 := step4 (Q 4) (Q 5) (hE 4 (by decide)) h4
  have h6 := step5 (Q 5) (Q 6) (hE 5 (by decide)) h5
  have h7 := step6 (Q 6) (Q 7) (hE 6 (by decide)) h6
  have h8 := step7 (Q 7) (Q 8) (hE 7 (by decide)) h7
  have h9 := step8 (Q 8) (Q 9) (hE 8 (by decide)) h8
  have h10 := step9 (Q 9) (Q 10) (hE 9 (by decide)) h9
  have h11 := step10 (Q 10) (Q 11) (hE 10 (by decide)) h10
  have h12 := step11 (Q 11) (Q 12) (hE 11 (by decide)) h11
  have h13 := step12 (Q 12) (Q 13) (hE 12 (by decide)) h12
  have h14 := step13 (Q 13) (Q 14) (hE 13 (by decide)) h13
  have h15 := step14 (Q 14) (Q 15) (hE 14 (by decide)) h14
  have h16 := step15 (Q 15) (Q 16) (hE 15 (by decide)) h15
  have h17 := step16 (Q 16) (Q 17) (hE 16 (by decide)) h16
  have h18 := step17 (Q 17) (Q 18) (hE 17 (by decide)) h17
  have h19 := step18 (Q 18) (Q 19) (hE 18 (by decide)) h18
  have h20 := step19 (Q 19) (Q 20) (hE 19 (by decide)) h19
  have h21 := step20 (Q 20) (Q 21) (hE 20 (by decide)) h20
  have h22 := step21 (Q 21) (Q 22) (hE 21 (by decide)) h21
  have h23 := step22 (Q 22) (Q 23) (hE 22 (by decide)) h22
  obtain ⟨P,hP,_,_⟩ := h23
  exact List.not_mem_nil hP

/-- Two actual closing frames and twenty-three actual opening frames exclude817,
with arbitrary remaining word and no width or mass restriction. -/
theorem first228_no_prefix817 (Q : Nat → List Nat)
    (h : N228Construction.First228 Q) (k : Fin 3) (T : List Nat) :
    Q (76*k.val) ≠ [8,17]++T := by
  intro hroot
  change Q (76*k.val)=8::17::T at hroot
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
  have h75 : Accept closingOdd (Q (s+1)) (8::17::T) := by
    have ha : s+1+1=s+2 := by omega
    simpa only [hm1,table75,Nat.mod_eq_of_lt hs1,ha,hz,hroot] using he1
  have hlen := phase75_prefix817_tail_length (Q (s+1)) T h75
  cases T with
  | nil => simp at hlen
  | cons z T =>
    cases T with
    | nil => simp at hlen
    | cons w U =>
      have hquartet := literal_closing_prefix817_quartet (Q s) (Q (s+1)) U z w h74 h75
      have h0 : HasPrefix prefixes0 (Q (76*k.val)) :=
        ⟨[8,17,z,w],initial_member z w hquartet,U,hroot⟩
      apply no_literal_opening_family (fun i => Q (76*k.val+i))
        (by simpa only [Nat.add_zero] using h0)
      intro i hi
      have ht : 76*k.val+i<228 := by omega
      have ht' : 76*k.val+i+1<228 := by omega
      have hmod : (76*k.val+i)%76=i := by omega
      have hnext : (76*k.val+i+1)%228=76*k.val+(i+1) := by omega
      have he := hl (76*k.val+i) ht
      simpa only [hmod,Nat.mod_eq_of_lt ht,hnext] using he

#print axioms no_literal_opening_family
#print axioms first228_no_prefix817
end N228RootPrefix817
