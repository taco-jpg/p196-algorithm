import P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111
import P196.Direct196Nongrowth.OldestSixLiftedFork

namespace P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

/-- Link each already retained actual F row to its unique correlated lifted case. -/
private theorem lifted_case_for_member
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ FocusedElevenIncomingClock0000111.focusedCases)
    (w : Word) (hw : w ∈ options) :
    ∃ (q r u v : Word) (allowed : List Word),
      (w,q,r,u,v,allowed) ∈ OldestSixLiftedFork.liftedCases := by
  have checked : FocusedElevenIncomingClock0000111.focusedCases.all (fun item =>
      item.2.2.2.all (fun w => decide
        (w ∈ OldestSixLiftedFork.liftedCases.map (fun row => row.1)))) = true := by
    decide
  have hmem : w ∈ OldestSixLiftedFork.liftedCases.map (fun row => row.1) :=
    of_decide_eq_true
      ((List.all_eq_true.mp ((List.all_eq_true.mp checked) (p,s,z,options) hp)) w hw)
  obtain ⟨row,hrow,heq⟩ := List.mem_map.mp hmem
  rcases row with ⟨p',q,r,u,v,allowed⟩
  change p' = w at heq
  subst p'
  exact ⟨q,r,u,v,allowed,hrow⟩

/-- Extend the accepted seven-row actual history with one earlier canonical row.
The old public bounds are retained without strengthening. -/
theorem actual196_history
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ FocusedElevenIncomingClock0000111.focusedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    13 ≤ L ∧ 20 ≤ t ∧ 2*L ≤ t+6 ∧ t+16 ≤ 4*L ∧
    ∃ (h a b c e f j k : Nat → Nat) (H A B C E F J K : Nat),
      Canonical (orbit 196 (t-8)) h H ∧
      Canonical (orbit 196 (t-7)) a A ∧
      Canonical (orbit 196 (t-6)) b B ∧
      Canonical (orbit 196 (t-5)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧
      Canonical (orbit 196 (t-1)) k K ∧
      FocusedElevenIncomingClock0000111.History a b c e f j k A B C E F J K L s z options ∧
      ∃ (q r u v : Word) (allowed : List Word),
        (wordPrefix (columnSum f F) 6,q,r,u,v,allowed) ∈ OldestSixLiftedFork.liftedCases ∧
        OldestSixLiftedFork.LiftedHistory h a b c e H A B C E F q r u v allowed ∧
        L = H+4 ∧
        [carry (columnSum h H) H,carry (columnSum a A) A,
         carry (columnSum b B) B,carry (columnSum c C) C,
         carry (columnSum e E) E,carry (columnSum f F) F,
         carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1] := by
  obtain ⟨hL13,ht20,hUpper,hLower,a,b,c,e,f,j,k,A,B,C,E,F,J,K,
      ha,hb,hc,he,hf,hj,hk,hHistory⟩ :=
    FocusedElevenIncomingClock0000111.actual196_history
      t d L hd hL p s z options hp hcurrent
  have hparts := hHistory
  obtain ⟨_hA,_hB,_hC,_hE,hF,_hJ,_hK,_hap5,_hbp5,_hcp5,_hep5,
      hfp,_hjp,_hkp,hAF,_hBF,_hCF,_hEF,_hJF,_hKF,hLF,
      hca,hcb,hcc,hce,hcf,hcj,hck,_hceback⟩ := hparts
  obtain ⟨q,r,u,v,allowed,hcase⟩ :=
    lifted_case_for_member p s z options hp (wordPrefix (columnSum f F) 6) hfp
  obtain ⟨h,H,hh⟩ := canonical_exists (orbit 196 (t-8))
    (orbit_positive 196 (by decide) (t-8))
  have hht : Canonical (orbit 196 ((t-3)-5)) h H := by
    simpa only [show (t-3)-5 = t-8 by omega] using hh
  have hat : Canonical (orbit 196 ((t-3)-4)) a A := by
    simpa only [show (t-3)-4 = t-7 by omega] using ha
  have hbt : Canonical (orbit 196 ((t-3)-3)) b B := by
    simpa only [show (t-3)-3 = t-6 by omega] using hb
  have hct : Canonical (orbit 196 ((t-3)-2)) c C := by
    simpa only [show (t-3)-2 = t-5 by omega] using hc
  have het : Canonical (orbit 196 ((t-3)-1)) e E := by
    simpa only [show (t-3)-1 = t-4 by omega] using he
  have hLifted := OldestSixLiftedFork.numeric_after_twelve_history
    196 (t-3) (by decide) (by omega) h a b c e f H A B C E F
      hht hat hbt hct het hf hF (wordPrefix (columnSum f F) 6)
      q r u v allowed hcase rfl
  have hLiftedParts := hLifted
  obtain ⟨_hFour,_hH,_hAllowed,_hap6,_hbp6,_hcp6,_hep6,hch,hAH⟩ := hLiftedParts
  have hwidth : L = H+4 := by omega
  have hclock :
      [carry (columnSum h H) H,carry (columnSum a A) A,
       carry (columnSum b B) B,carry (columnSum c C) C,
       carry (columnSum e E) E,carry (columnSum f F) F,
       carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1] := by
    rw [hch,hca,hcb,hcc,hce,hcf,hcj,hck]
  exact ⟨hL13,ht20,hUpper,hLower,h,a,b,c,e,f,j,k,H,A,B,C,E,F,J,K,
    hh,ha,hb,hc,he,hf,hj,hk,hHistory,q,r,u,v,allowed,hcase,hLifted,hwidth,hclock⟩

#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111
