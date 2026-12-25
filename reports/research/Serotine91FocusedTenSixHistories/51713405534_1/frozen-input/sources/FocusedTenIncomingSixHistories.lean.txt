import P196.Direct196Nongrowth.FocusedTenOlderRows
import P196.Direct196Nongrowth.FocusedTenSixForkCuts

/-! Actual196 histories retaining the supplied recent and older canonical rows.
The finite links below only compose the existing 38 transition cases.
No inverse enumeration or orbit computation is performed here. -/
namespace P196.Direct196Nongrowth.FocusedTenIncomingSixHistories
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

def twoLiftedCases : List (Word × Word × Word × List Word) := [([18,7,4,5,11,9],[9,3,12,2,5,9],[4,11,15,10,12,9],[[13,7,8,2,9,9]]),([18,7,4,5,11,9],[9,3,12,2,5,14],[4,11,15,10,12,6],[[13,7,8,2,9,16]]),([18,7,4,5,2,18],[9,3,12,2,1,9],[4,11,15,10,10,9],[[13,7,8,2,8,1],[13,7,8,2,8,10]]),([18,7,4,5,11,10],[9,3,12,2,5,15],[4,11,15,10,12,7],[[13,7,8,2,9,17]])]

def fourLiftedCases : List (Word × Word × Word × Word × Word × List Word) := [([18,16,13,5,2,0],[9,8,6,12,10,9],[4,14,2,16,4,9],[2,7,1,8,2,4],[1,3,10,13,10,11],[[10,2,8,5,5,6],[10,2,8,5,5,15],[10,11,8,5,5,6],[10,11,8,5,5,15],[10,11,8,5,14,6],[10,11,8,5,14,15]]),([18,16,13,5,2,0],[9,8,6,12,10,9],[4,14,2,16,4,14],[2,7,1,8,2,7],[1,3,10,13,10,13],[[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]]),([18,16,13,5,11,9],[9,8,6,12,15,4],[4,14,2,16,7,2],[2,7,1,8,3,11],[1,3,10,13,11,5],[[10,2,8,14,15,9],[10,11,8,5,15,9]]),([18,16,13,5,11,9],[9,8,6,12,15,9],[4,14,2,16,7,4],[2,7,1,8,3,12],[1,3,10,13,11,5],[[10,2,8,14,15,9],[10,11,8,5,15,9]]),([18,16,13,5,2,9],[9,8,6,12,10,14],[4,14,2,16,4,17],[2,7,1,8,2,8],[1,3,10,13,10,13],[[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]]),([18,16,13,5,11,18],[9,8,6,12,15,8],[4,14,2,16,7,4],[2,7,1,8,3,12],[1,3,10,13,11,5],[[10,2,8,14,15,9],[10,11,8,5,15,9]]),([18,16,13,5,2,1],[9,8,6,12,10,10],[4,14,2,16,4,15],[2,7,1,8,2,7],[1,3,10,13,10,13],[[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]]),([18,16,13,5,2,10],[9,8,6,12,10,14],[4,14,2,16,4,17],[2,7,1,8,2,8],[1,3,10,13,10,13],[[10,2,8,5,5,8],[10,2,8,5,5,17],[10,11,8,5,5,8],[10,11,8,5,5,17],[10,11,8,5,14,8],[10,11,8,5,14,17]]),([18,16,13,5,11,10],[9,8,6,12,15,4],[4,14,2,16,7,2],[2,7,1,8,3,11],[1,3,10,13,11,5],[[10,2,8,14,15,9],[10,11,8,5,15,9]])]

private def nextWords (p : Word) : List Word :=
  ((FocusedTenSixForkCuts.transitionCases.find? (fun row => decide (row.1 = p))).getD
    ([],0,[])).2.2

private def twoStarts : List Word := twoLiftedCases.map (fun row => row.1)
private def fourStarts : List Word := fourLiftedCases.map (fun row => row.1)

private theorem two_links :
    twoStarts.all (fun p => decide
      ((p,0,nextWords p) ∈ FocusedTenSixForkCuts.transitionCases ∧
       (nextWords p).all (fun q => decide
        ((q,0,nextWords q) ∈ FocusedTenSixForkCuts.transitionCases ∧
         (nextWords q).all (fun r => decide
          ((r,1,nextWords r) ∈ FocusedTenSixForkCuts.transitionCases ∧
           (p,q,r,nextWords r) ∈ twoLiftedCases)) = true)) = true)) = true := by
  decide

private theorem four_links :
    fourStarts.all (fun p => decide
      ((p,0,nextWords p) ∈ FocusedTenSixForkCuts.transitionCases ∧
       (nextWords p).all (fun q => decide
        ((q,0,nextWords q) ∈ FocusedTenSixForkCuts.transitionCases ∧
         (nextWords q).all (fun r => decide
          ((r,0,nextWords r) ∈ FocusedTenSixForkCuts.transitionCases ∧
           (nextWords r).all (fun u => decide
            ((u,0,nextWords u) ∈ FocusedTenSixForkCuts.transitionCases ∧
             (nextWords u).all (fun v => decide
              ((v,1,nextWords v) ∈ FocusedTenSixForkCuts.transitionCases ∧
               (p,q,r,u,v,nextWords v) ∈ fourLiftedCases)) = true)) = true)) = true)) = true)) = true := by
  decide

private theorem focused_two_start
    (p s z w : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases)
    (hw : w ∈ options)
    (hfive : w.take 5 ∈ FocusedTenOlderRows.twoCases.map (fun row => row.1)) :
    w ∈ twoStarts := by
  have checked : FocusedTenIncomingDeepCases.focusedCases.all (fun item =>
    item.2.2.2.all (fun v => decide
      (v.take 5 ∈ FocusedTenOlderRows.twoCases.map (fun row => row.1) →
       v ∈ twoStarts))) = true := by
    decide
  exact (of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked) (p,s,z,options) hp)) w hw)) hfive

private theorem focused_four_start
    (p s z w : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases)
    (hw : w ∈ options)
    (hfive : w.take 5 ∈ FocusedTenOlderRows.fourCases.map (fun row => row.1)) :
    w ∈ fourStarts := by
  have checked : FocusedTenIncomingDeepCases.focusedCases.all (fun item =>
    item.2.2.2.all (fun v => decide
      (v.take 5 ∈ FocusedTenOlderRows.fourCases.map (fun row => row.1) →
       v ∈ fourStarts))) = true := by
    decide
  exact (of_decide_eq_true
    ((List.all_eq_true.mp ((List.all_eq_true.mp checked) (p,s,z,options) hp)) w hw)) hfive

private theorem two_lift
    (n t : Nat) (hn : 0 < n) (ht : 10 ≤ t)
    (h c e d : Nat → Nat) (H C E L : Nat)
    (hh : Canonical (orbit n (t-3)) h H)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e E)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hp : wordPrefix (columnSum d L) 6 ∈ twoStarts) :
    ∃ allowed : List Word,
      (wordPrefix (columnSum d L) 6,wordPrefix (columnSum e E) 6,
        wordPrefix (columnSum c C) 6,allowed) ∈ twoLiftedCases ∧
      6 ≤ H ∧ wordPrefix (columnSum h H) 6 ∈ allowed ∧
      carry (columnSum h H) H = 1 ∧ C = H+1 := by
  obtain ⟨hrow1,hlinks1⟩ := of_decide_eq_true
    ((List.all_eq_true.mp two_links) (wordPrefix (columnSum d L) 6) hp)
  obtain ⟨hE,hep,_hce,_hLE⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n t hn (by omega)
      e d E L he hd hL (wordPrefix (columnSum d L) 6) 0
      (nextWords (wordPrefix (columnSum d L) 6)) hrow1 rfl
  obtain ⟨hrow2,hlinks2⟩ := of_decide_eq_true
    ((List.all_eq_true.mp hlinks1) (wordPrefix (columnSum e E) 6) hep)
  have hct : Canonical (orbit n ((t-1)-1)) c C := by
    simpa only [show (t-1)-1 = t-2 by omega] using hc
  obtain ⟨hC,hcp,_hcc,_hEC⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n (t-1) hn (by omega)
      c e C E hct he hE (wordPrefix (columnSum e E) 6) 0
      (nextWords (wordPrefix (columnSum e E) 6)) hrow2 rfl
  obtain ⟨hrow3,hcase⟩ := of_decide_eq_true
    ((List.all_eq_true.mp hlinks2) (wordPrefix (columnSum c C) 6) hcp)
  have hht : Canonical (orbit n ((t-2)-1)) h H := by
    simpa only [show (t-2)-1 = t-3 by omega] using hh
  obtain ⟨hH,hhp,hch,hCH⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n (t-2) hn (by omega)
      h c H C hht hc hC (wordPrefix (columnSum c C) 6) 1
      (nextWords (wordPrefix (columnSum c C) 6)) hrow3 rfl
  exact ⟨nextWords (wordPrefix (columnSum c C) 6),hcase,hH,hhp,hch,hCH⟩

private theorem four_lift
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (h a b c e d : Nat → Nat) (H A B C E L : Nat)
    (hh : Canonical (orbit n (t-5)) h H)
    (ha : Canonical (orbit n (t-4)) a A)
    (hb : Canonical (orbit n (t-3)) b B)
    (hc : Canonical (orbit n (t-2)) c C)
    (he : Canonical (orbit n (t-1)) e E)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hp : wordPrefix (columnSum d L) 6 ∈ fourStarts) :
    ∃ allowed : List Word,
      (wordPrefix (columnSum d L) 6,wordPrefix (columnSum e E) 6,
        wordPrefix (columnSum c C) 6,wordPrefix (columnSum b B) 6,
        wordPrefix (columnSum a A) 6,allowed) ∈ fourLiftedCases ∧
      6 ≤ H ∧ wordPrefix (columnSum h H) 6 ∈ allowed ∧
      carry (columnSum h H) H = 1 ∧ A = H+1 := by
  obtain ⟨hrow1,hlinks1⟩ := of_decide_eq_true
    ((List.all_eq_true.mp four_links) (wordPrefix (columnSum d L) 6) hp)
  obtain ⟨hE,hep,_hce,_hLE⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n t hn (by omega)
      e d E L he hd hL (wordPrefix (columnSum d L) 6) 0
      (nextWords (wordPrefix (columnSum d L) 6)) hrow1 rfl
  obtain ⟨hrow2,hlinks2⟩ := of_decide_eq_true
    ((List.all_eq_true.mp hlinks1) (wordPrefix (columnSum e E) 6) hep)
  have hct : Canonical (orbit n ((t-1)-1)) c C := by
    simpa only [show (t-1)-1 = t-2 by omega] using hc
  obtain ⟨hC,hcp,_hcc,_hEC⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n (t-1) hn (by omega)
      c e C E hct he hE (wordPrefix (columnSum e E) 6) 0
      (nextWords (wordPrefix (columnSum e E) 6)) hrow2 rfl
  obtain ⟨hrow3,hlinks3⟩ := of_decide_eq_true
    ((List.all_eq_true.mp hlinks2) (wordPrefix (columnSum c C) 6) hcp)
  have hbt : Canonical (orbit n ((t-2)-1)) b B := by
    simpa only [show (t-2)-1 = t-3 by omega] using hb
  obtain ⟨hB,hbp,_hcb,_hCB⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n (t-2) hn (by omega)
      b c B C hbt hc hC (wordPrefix (columnSum c C) 6) 0
      (nextWords (wordPrefix (columnSum c C) 6)) hrow3 rfl
  obtain ⟨hrow4,hlinks4⟩ := of_decide_eq_true
    ((List.all_eq_true.mp hlinks3) (wordPrefix (columnSum b B) 6) hbp)
  have hat : Canonical (orbit n ((t-3)-1)) a A := by
    simpa only [show (t-3)-1 = t-4 by omega] using ha
  obtain ⟨hA,hap,_hca,_hBA⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n (t-3) hn (by omega)
      a b A B hat hb hB (wordPrefix (columnSum b B) 6) 0
      (nextWords (wordPrefix (columnSum b B) 6)) hrow4 rfl
  obtain ⟨hrow5,hcase⟩ := of_decide_eq_true
    ((List.all_eq_true.mp hlinks4) (wordPrefix (columnSum a A) 6) hap)
  have hht : Canonical (orbit n ((t-4)-1)) h H := by
    simpa only [show (t-4)-1 = t-5 by omega] using hh
  obtain ⟨hH,hhp,hch,hAH⟩ :=
    FocusedTenSixForkCuts.numeric_predecessor_after_eight n (t-4) hn (by omega)
      h a H A hht ha hA (wordPrefix (columnSum a A) 6) 1
      (nextWords (wordPrefix (columnSum a A) 6)) hrow5 rfl
  exact ⟨nextWords (wordPrefix (columnSum a A) 6),hcase,hH,hhp,hch,hAH⟩

def LiftedOlderHistory (t : Nat) (e f j k : Nat → Nat)
    (E F J K L : Nat) : Prop :=
  (∃ (q r : Word) (c : Nat → Nat) (C : Nat),
    (wordPrefix (columnSum f F) 5,q,r) ∈ FocusedTenOlderRows.twoCases ∧
    Canonical (orbit 196 (t-5)) c C ∧
    FocusedTenOlderRows.TwoHistory c e C E F q r ∧
    ∃ (h : Nat → Nat) (H : Nat) (allowed : List Word),
      Canonical (orbit 196 (t-6)) h H ∧
      (wordPrefix (columnSum f F) 6,wordPrefix (columnSum e E) 6,
        wordPrefix (columnSum c C) 6,allowed) ∈ twoLiftedCases ∧
      6 ≤ H ∧ wordPrefix (columnSum h H) 6 ∈ allowed ∧
      carry (columnSum h H) H = 1 ∧ C = H+1 ∧ L = H+4 ∧
      [carry (columnSum h H) H,carry (columnSum c C) C,
        carry (columnSum e E) E,carry (columnSum f F) F,
        carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,1,1,1]) ∨
  (∃ (q r u v : Word) (a b c : Nat → Nat) (A B C : Nat),
    (wordPrefix (columnSum f F) 5,q,r,u,v) ∈ FocusedTenOlderRows.fourCases ∧
    Canonical (orbit 196 (t-7)) a A ∧ Canonical (orbit 196 (t-6)) b B ∧
    Canonical (orbit 196 (t-5)) c C ∧
    FocusedTenOlderRows.FourHistory a b c e A B C E F q r u v ∧
    ∃ (h : Nat → Nat) (H : Nat) (allowed : List Word),
      Canonical (orbit 196 (t-8)) h H ∧
      (wordPrefix (columnSum f F) 6,wordPrefix (columnSum e E) 6,
        wordPrefix (columnSum c C) 6,wordPrefix (columnSum b B) 6,
        wordPrefix (columnSum a A) 6,allowed) ∈ fourLiftedCases ∧
      6 ≤ H ∧ wordPrefix (columnSum h H) 6 ∈ allowed ∧
      carry (columnSum h H) H = 1 ∧ A = H+1 ∧ L = H+4 ∧
      [carry (columnSum h H) H,carry (columnSum a A) A,
        carry (columnSum b B) B,carry (columnSum c C) C,
        carry (columnSum e E) E,carry (columnSum f F) F,
        carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1])

theorem actual196_history
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word)
    (hp : (p,s,zs) ∈ FocusedTenIncomingDeepCases.currentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    14 ≤ L ∧ 21 ≤ t ∧ 2*L ≤ t+7 ∧ t+20 ≤ 4*L ∧
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit 196 (t-4)) e E ∧ Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧ Canonical (orbit 196 (t-1)) k K ∧
      ∃ (z : Word) (options : List Word),
        (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases ∧
        FocusedTenIncomingDeepCases.History e f j k E F J K L s z options ∧
        LiftedOlderHistory t e f j k E F J K L := by
  obtain ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
      hselected,hhistory,holder⟩ :=
    FocusedTenOlderRows.actual196_older_history t d L hd hL p s zs hp hcurrent
  have hkeep := hhistory
  obtain ⟨_hE,hF,_hJ,_hK,_he0,_hf0,hfp,_hjp,_hkp,_hEF,_hJF,_hKF,
      hLF,_hce,hcf,hcj,hck,_hback⟩ := hhistory
  refine ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
    hselected,hkeep,?_⟩
  rcases holder with htwo | hfour
  · obtain ⟨q,r,c,C,hcase,hc,hhist⟩ := htwo
    have hhistKeep := hhist
    obtain ⟨_hC,_hE,_hcp,_hep,hCF,_hEF,hcc,hce⟩ := hhist
    have hmap : wordPrefix (columnSum f F) 5 ∈
        FocusedTenOlderRows.twoCases.map (fun row => row.1) :=
      List.mem_map.mpr ⟨(wordPrefix (columnSum f F) 5,q,r),hcase,rfl⟩
    have hstart : wordPrefix (columnSum f F) 6 ∈ twoStarts :=
      focused_two_start p s z (wordPrefix (columnSum f F) 6) options
        hselected hfp (by
          change wordPrefix (columnSum f F) 5 ∈
            FocusedTenOlderRows.twoCases.map (fun row => row.1)
          exact hmap)
    obtain ⟨h,H,hh⟩ := canonical_exists
      (orbit 196 (t-6)) (orbit_positive 196 (by decide) (t-6))
    have hht : Canonical (orbit 196 ((t-3)-3)) h H := by
      simpa only [show (t-3)-3 = t-6 by omega] using hh
    have hct : Canonical (orbit 196 ((t-3)-2)) c C := by
      simpa only [show (t-3)-2 = t-5 by omega] using hc
    have het : Canonical (orbit 196 ((t-3)-1)) e E := by
      simpa only [show (t-3)-1 = t-4 by omega] using he
    obtain ⟨allowed,hpath,hH,hhp,hch,hCH⟩ :=
      two_lift 196 (t-3) (by decide) (by omega) h c e f H C E F
        hht hct het hf hF hstart
    refine Or.inl ⟨q,r,c,C,hcase,hc,hhistKeep,h,H,allowed,hh,hpath,hH,hhp,
      hch,hCH,?_,?_⟩
    · omega
    · simp only [hch,hcc,hce,hcf,hcj,hck]
  · obtain ⟨q,r,u,v,a,b,c,A,B,C,hcase,ha,hb,hc,hhist⟩ := hfour
    have hhistKeep := hhist
    obtain ⟨_hA,_hB,_hC,_hE,_hap,_hbp,_hcp,_hep,
      hAF,_hBF,_hCF,_hEF,hca,hcb,hcc,hce⟩ := hhist
    have hmap : wordPrefix (columnSum f F) 5 ∈
        FocusedTenOlderRows.fourCases.map (fun row => row.1) :=
      List.mem_map.mpr ⟨(wordPrefix (columnSum f F) 5,q,r,u,v),hcase,rfl⟩
    have hstart : wordPrefix (columnSum f F) 6 ∈ fourStarts :=
      focused_four_start p s z (wordPrefix (columnSum f F) 6) options
        hselected hfp (by
          change wordPrefix (columnSum f F) 5 ∈
            FocusedTenOlderRows.fourCases.map (fun row => row.1)
          exact hmap)
    obtain ⟨h,H,hh⟩ := canonical_exists
      (orbit 196 (t-8)) (orbit_positive 196 (by decide) (t-8))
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
    obtain ⟨allowed,hpath,hH,hhp,hch,hAH⟩ :=
      four_lift 196 (t-3) (by decide) (by omega) h a b c e f H A B C E F
        hht hat hbt hct het hf hF hstart
    refine Or.inr ⟨q,r,u,v,a,b,c,A,B,C,hcase,ha,hb,hc,hhistKeep,
      h,H,allowed,hh,hpath,hH,hhp,hch,hAH,?_,?_⟩
    · omega
    · simp only [hch,hca,hcb,hcc,hce,hcf,hcj,hck]

#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedTenIncomingSixHistories
