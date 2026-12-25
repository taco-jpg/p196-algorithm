import P196.Direct196Nongrowth.FocusedTenIncomingSixHistories
import P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts

namespace P196.Direct196Nongrowth.FocusedTenSevenLiftHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem covered_two
    (p s z : Word) (options : List Word)
    (w q r : Word) (allowed : List Word) (x : Word)
    (hp : (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases)
    (hw : w ∈ options)
    (hcase : (w,q,r,allowed) ∈ FocusedTenIncomingSixHistories.twoLiftedCases)
    (hx : x ∈ allowed) :
    [x,r,q,w,z,s,p] ∈ FixedIncomingSevenLiftCuts.originalHistories := by
  have checked : FocusedTenIncomingDeepCases.focusedCases.all (fun item =>
    FocusedTenIncomingSixHistories.twoLiftedCases.all (fun row => decide
      (row.1 ∈ item.2.2.2 →
       row.2.2.2.all (fun a => decide
         ([a,row.2.2.1,row.2.1,row.1,item.2.2.1,item.2.1,item.1] ∈
          FixedIncomingSevenLiftCuts.originalHistories)) = true))) = true := by
    decide
  have hrows := (List.all_eq_true.mp checked) (p,s,z,options) hp
  have hallowed := (of_decide_eq_true
    ((List.all_eq_true.mp hrows) (w,q,r,allowed) hcase)) hw
  exact of_decide_eq_true ((List.all_eq_true.mp hallowed) x hx)

private theorem covered_four
    (p s z : Word) (options : List Word)
    (w q r u v : Word) (allowed : List Word) (x : Word)
    (hp : (p,s,z,options) ∈ FocusedTenIncomingDeepCases.focusedCases)
    (hw : w ∈ options)
    (hcase : (w,q,r,u,v,allowed) ∈ FocusedTenIncomingSixHistories.fourLiftedCases)
    (hx : x ∈ allowed) :
    [x,v,u,r,q,w,z,s,p] ∈ FixedIncomingSevenLiftCuts.originalHistories := by
  have checked : FocusedTenIncomingDeepCases.focusedCases.all (fun item =>
    FocusedTenIncomingSixHistories.fourLiftedCases.all (fun row => decide
      (row.1 ∈ item.2.2.2 →
       row.2.2.2.2.2.all (fun a => decide
         ([a,row.2.2.2.2.1,row.2.2.2.1,row.2.2.1,row.2.1,row.1,
            item.2.2.1,item.2.1,item.1] ∈
          FixedIncomingSevenLiftCuts.originalHistories)) = true))) = true := by
    decide
  have hrows := (List.all_eq_true.mp checked) (p,s,z,options) hp
  have hallowed := (of_decide_eq_true
    ((List.all_eq_true.mp hrows) (w,q,r,u,v,allowed) hcase)) hw
  exact of_decide_eq_true ((List.all_eq_true.mp hallowed) x hx)

def PrunedOlderHistory (t : Nat) (e f j k : Nat → Nat)
    (E F J K L : Nat) (p : Word) : Prop :=
  (∃ (q r : Word) (c : Nat → Nat) (C : Nat),
    (wordPrefix (columnSum f F) 5,q,r) ∈ FocusedTenOlderRows.twoCases ∧
    Canonical (orbit 196 (t-5)) c C ∧
    FocusedTenOlderRows.TwoHistory c e C E F q r ∧
    ∃ (h : Nat → Nat) (H : Nat) (allowed : List Word),
      Canonical (orbit 196 (t-6)) h H ∧
      (wordPrefix (columnSum f F) 6,wordPrefix (columnSum e E) 6,
        wordPrefix (columnSum c C) 6,allowed) ∈ FocusedTenIncomingSixHistories.twoLiftedCases ∧
      6 ≤ H ∧ wordPrefix (columnSum h H) 6 ∈ allowed ∧
      carry (columnSum h H) H = 1 ∧ C = H+1 ∧ L = H+4 ∧
      [carry (columnSum h H) H,carry (columnSum c C) C,
        carry (columnSum e E) E,carry (columnSum f F) F,
        carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,1,1,1] ∧
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈ FixedIncomingSevenLiftCuts.retainedHistories) ∨
  (∃ (q r u v : Word) (a b c : Nat → Nat) (A B C : Nat),
    (wordPrefix (columnSum f F) 5,q,r,u,v) ∈ FocusedTenOlderRows.fourCases ∧
    Canonical (orbit 196 (t-7)) a A ∧ Canonical (orbit 196 (t-6)) b B ∧
    Canonical (orbit 196 (t-5)) c C ∧
    FocusedTenOlderRows.FourHistory a b c e A B C E F q r u v ∧
    ∃ (h : Nat → Nat) (H : Nat) (allowed : List Word),
      Canonical (orbit 196 (t-8)) h H ∧
      (wordPrefix (columnSum f F) 6,wordPrefix (columnSum e E) 6,
        wordPrefix (columnSum c C) 6,wordPrefix (columnSum b B) 6,
        wordPrefix (columnSum a A) 6,allowed) ∈ FocusedTenIncomingSixHistories.fourLiftedCases ∧
      6 ≤ H ∧ wordPrefix (columnSum h H) 6 ∈ allowed ∧
      carry (columnSum h H) H = 1 ∧ A = H+1 ∧ L = H+4 ∧
      [carry (columnSum h H) H,carry (columnSum a A) A,
        carry (columnSum b B) B,carry (columnSum c C) C,
        carry (columnSum e E) E,carry (columnSum f F) F,
        carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1] ∧
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈ FixedIncomingSevenLiftCuts.retainedHistories)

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
        PrunedOlderHistory t e f j k E F J K L p := by
  obtain ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
      hselected,hHistory,hOlder⟩ :=
    FocusedTenIncomingSixHistories.actual196_history t d L hd hL p s zs hp hcurrent
  have hparts := hHistory
  obtain ⟨_hE,_hF,_hJ,_hK,_he0,_hf0,hfp,hjp,hkp,hEF,hJF,hKF,hLF,
      _hce,_hcf,_hcj,_hck,_hback⟩ := hparts
  refine ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
    hselected,hHistory,?_⟩
  rcases hOlder with htwo | hfour
  · obtain ⟨q,r,c,C,hcase,hc,hTwo,h,H,allowed,hh,hpath,
        _hH,hsource,hch,hCH,hLH,hclock⟩ := htwo
    have hTwoParts := hTwo
    obtain ⟨_hC,_hE,_hcp,_hep,hCF,_hEF2,_hcc,_hce⟩ := hTwoParts
    let path : List Word := [wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6]
    have horiginal : path ∈ FixedIncomingSevenLiftCuts.originalHistories := by
      dsimp only [path]
      rw [hcurrent,hjp,hkp]
      exact covered_two p s z options
        (wordPrefix (columnSum f F) 6) (wordPrefix (columnSum e E) 6)
        (wordPrefix (columnSum c C) 6)
        allowed (wordPrefix (columnSum h H) 6) hselected hfp hpath hsource
    let ds : Nat → Nat → Nat := fun i =>
      match i with
      | 0 => h
      | 1 => c
      | 2 => e
      | 3 => f
      | 4 => j
      | 5 => k
      | _ => d
    let Ws : Nat → Nat := fun i =>
      match i with
      | 0 => H
      | 1 => C
      | 2 => E
      | 3 => F
      | 4 => J
      | 5 => K
      | _ => L
    have hcanon : ∀ i : Nat, i < path.length →
        Canonical (orbit 196 ((t-6)+i)) (ds i) (Ws i) := by
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
        change i < 7 at hi
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [ds,Ws,show (t-6)+0 = t-6 by omega] using hh
      · simpa only [ds,Ws,show (t-6)+1 = t-5 by omega] using hc
      · simpa only [ds,Ws,show (t-6)+2 = t-4 by omega] using he
      · simpa only [ds,Ws,show (t-6)+3 = t-3 by omega] using hf
      · simpa only [ds,Ws,show (t-6)+4 = t-2 by omega] using hj
      · simpa only [ds,Ws,show (t-6)+5 = t-1 by omega] using hk
      · simpa only [ds,Ws,show (t-6)+6 = t by omega] using hd
    have hwidths : ∀ i : Nat, i < path.length → 7 ≤ Ws i := by
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
        change i < 7 at hi
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Ws] <;> omega
    have hprefixes : ∀ i : Nat, i < path.length →
        wordPrefix (columnSum (ds i) (Ws i)) 6 = path[i]! := by
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
        change i < 7 at hi
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hretained := FixedIncomingSevenLiftCuts.numeric_history_in_retained
      196 (t-6) path horiginal ds Ws hcanon hwidths hprefixes
    have hretainedP : [wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈
        FixedIncomingSevenLiftCuts.retainedHistories := by
      simpa only [path,hcurrent] using hretained
    exact Or.inl ⟨q,r,c,C,hcase,hc,hTwo,h,H,allowed,hh,hpath,
      _hH,hsource,hch,hCH,hLH,hclock,hretainedP⟩
  · obtain ⟨q,r,u,v,a,b,c,A,B,C,hcase,ha,hb,hc,hFour,
        h,H,allowed,hh,hpath,_hH,hsource,hch,hAH,hLH,hclock⟩ := hfour
    have hFourParts := hFour
    obtain ⟨_hA,_hB,_hC,_hE,_hap,_hbp,_hcp,_hep,
        hAF,hBF,hCF,_hEF2,_hca,_hcb,_hcc,_hce⟩ := hFourParts
    let path : List Word := [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6]
    have horiginal : path ∈ FixedIncomingSevenLiftCuts.originalHistories := by
      dsimp only [path]
      rw [hcurrent,hjp,hkp]
      exact covered_four p s z options
        (wordPrefix (columnSum f F) 6) (wordPrefix (columnSum e E) 6)
        (wordPrefix (columnSum c C) 6) (wordPrefix (columnSum b B) 6)
        (wordPrefix (columnSum a A) 6)
        allowed (wordPrefix (columnSum h H) 6) hselected hfp hpath hsource
    let ds : Nat → Nat → Nat := fun i =>
      match i with
      | 0 => h
      | 1 => a
      | 2 => b
      | 3 => c
      | 4 => e
      | 5 => f
      | 6 => j
      | 7 => k
      | _ => d
    let Ws : Nat → Nat := fun i =>
      match i with
      | 0 => H
      | 1 => A
      | 2 => B
      | 3 => C
      | 4 => E
      | 5 => F
      | 6 => J
      | 7 => K
      | _ => L
    have hcanon : ∀ i : Nat, i < path.length →
        Canonical (orbit 196 ((t-8)+i)) (ds i) (Ws i) := by
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
        change i < 9 at hi
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [ds,Ws,show (t-8)+0 = t-8 by omega] using hh
      · simpa only [ds,Ws,show (t-8)+1 = t-7 by omega] using ha
      · simpa only [ds,Ws,show (t-8)+2 = t-6 by omega] using hb
      · simpa only [ds,Ws,show (t-8)+3 = t-5 by omega] using hc
      · simpa only [ds,Ws,show (t-8)+4 = t-4 by omega] using he
      · simpa only [ds,Ws,show (t-8)+5 = t-3 by omega] using hf
      · simpa only [ds,Ws,show (t-8)+6 = t-2 by omega] using hj
      · simpa only [ds,Ws,show (t-8)+7 = t-1 by omega] using hk
      · simpa only [ds,Ws,show (t-8)+8 = t by omega] using hd
    have hwidths : ∀ i : Nat, i < path.length → 7 ≤ Ws i := by
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
        change i < 9 at hi
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Ws] <;> omega
    have hprefixes : ∀ i : Nat, i < path.length →
        wordPrefix (columnSum (ds i) (Ws i)) 6 = path[i]! := by
      intro i hi
      have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
        change i < 9 at hi
        omega
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have hretained := FixedIncomingSevenLiftCuts.numeric_history_in_retained
      196 (t-8) path horiginal ds Ws hcanon hwidths hprefixes
    have hretainedP : [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈
        FixedIncomingSevenLiftCuts.retainedHistories := by
      simpa only [path,hcurrent] using hretained
    exact Or.inr ⟨q,r,u,v,a,b,c,A,B,C,hcase,ha,hb,hc,hFour,h,H,allowed,
      hh,hpath,_hH,hsource,hch,hAH,hLH,hclock,hretainedP⟩

#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedTenSevenLiftHistory
