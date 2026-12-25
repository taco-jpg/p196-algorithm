import P196.Direct196Nongrowth.FocusedTenSevenLiftHistory
import P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory
import P196.Direct196Nongrowth.FixedIncomingSeventhTerminalCuts

namespace P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem terminal_from_retained
    (n t : Nat) (ps : List Word)
    (hr : ps ∈ FixedIncomingSevenLiftCuts.retainedHistories)
    (d : Nat → Nat → Nat) (W : Nat → Nat)
    (hc : ∀ i : Nat, i < ps.length →
      Canonical (orbit n (t+i)) (d i) (W i))
    (hw : ∀ i : Nat, i < ps.length → 7 ≤ W i)
    (hp : ∀ i : Nat, i < ps.length →
      wordPrefix (columnSum (d i) (W i)) 6 = ps[i]!) :
    ∃ allowed : List Nat,
      (ps,allowed) ∈ FixedIncomingSeventhTerminalCuts.terminalCases ∧
      columnSum (d (ps.length-1)) (W (ps.length-1)) 6 ∈ allowed := by
  have hm := of_decide_eq_true
    ((List.all_eq_true.mp FixedIncomingSeventhTerminalCuts.covers_all_retained) ps hr)
  obtain ⟨⟨qs,allowed⟩,hcase,heq⟩ := List.mem_map.mp hm
  have hcase' : (ps,allowed) ∈ FixedIncomingSeventhTerminalCuts.terminalCases := by
    simpa only [heq] using hcase
  exact ⟨allowed,hcase',
    FixedIncomingSeventhTerminalCuts.numeric_terminal_sum
      n t ps allowed hcase' d W hc hw hp⟩

def TerminalOlderHistory (t : Nat) (e f j k : Nat → Nat)
    (E F J K L : Nat) (p : Word) (currentSeventh : Nat) : Prop :=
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
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈ FixedIncomingSevenLiftCuts.retainedHistories ∧
      ∃ sevenths : List Nat,
        ([wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p],sevenths) ∈ FixedIncomingSeventhTerminalCuts.terminalCases ∧
        currentSeventh ∈ sevenths) ∨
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
      [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p] ∈ FixedIncomingSevenLiftCuts.retainedHistories ∧
      ∃ sevenths : List Nat,
        ([wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p],sevenths) ∈ FixedIncomingSeventhTerminalCuts.terminalCases ∧
        currentSeventh ∈ sevenths)

/-- The original Ten history with the terminal sum correlated to those SAME rows. -/
theorem actual196_ten_history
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
        TerminalOlderHistory t e f j k E F J K L p (columnSum d L 6) := by
  obtain ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
      hselected,hHistory,hOlder⟩ :=
    FocusedTenSevenLiftHistory.actual196_history t d L hd hL p s zs hp hcurrent
  have hparts := hHistory
  obtain ⟨_hE,_hF,_hJ,_hK,_he0,_hf0,_hfp,_hjp,_hkp,hEF,hJF,hKF,hLF,
      _hce,_hcf,_hcj,_hck,_hback⟩ := hparts
  refine ⟨hL14,ht21,hUpper,hLower,e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,
    hselected,hHistory,?_⟩
  rcases hOlder with htwo | hfour
  · obtain ⟨q,r,c,C,hcase,hc,hTwo,h,H,allowed,hh,hpath,
        hH,hsource,hch,hCH,hLH,hclock,hretainedP⟩ := htwo
    have hTwoParts := hTwo
    obtain ⟨_hC,_hE,_hcp,_hep,hCF,_hEF2,_hcc,_hce⟩ := hTwoParts
    let path : List Word := [wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6]
    have hretained : path ∈ FixedIncomingSevenLiftCuts.retainedHistories := by
      simpa only [path,hcurrent] using hretainedP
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
    obtain ⟨sevenths,hterminal,hvalue⟩ := terminal_from_retained
      196 (t-6) path hretained ds Ws hcanon hwidths hprefixes
    have hterminalP : ([wordPrefix (columnSum h H) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p],sevenths) ∈
        FixedIncomingSeventhTerminalCuts.terminalCases := by
      simpa only [path,hcurrent] using hterminal
    change columnSum d L 6 ∈ sevenths at hvalue
    exact Or.inl ⟨q,r,c,C,hcase,hc,hTwo,h,H,allowed,hh,hpath,
      hH,hsource,hch,hCH,hLH,hclock,hretainedP,sevenths,hterminalP,hvalue⟩
  · obtain ⟨q,r,u,v,a,b,c,A,B,C,hcase,ha,hb,hc,hFour,
        h,H,allowed,hh,hpath,hH,hsource,hch,hAH,hLH,hclock,hretainedP⟩ := hfour
    have hFourParts := hFour
    obtain ⟨_hA,_hB,_hC,_hE,_hap,_hbp,_hcp,_hep,
        hAF,hBF,hCF,_hEF2,_hca,_hcb,_hcc,_hce⟩ := hFourParts
    let path : List Word := [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6]
    have hretained : path ∈ FixedIncomingSevenLiftCuts.retainedHistories := by
      simpa only [path,hcurrent] using hretainedP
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
    obtain ⟨sevenths,hterminal,hvalue⟩ := terminal_from_retained
      196 (t-8) path hretained ds Ws hcanon hwidths hprefixes
    have hterminalP : ([wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,p],sevenths) ∈
        FixedIncomingSeventhTerminalCuts.terminalCases := by
      simpa only [path,hcurrent] using hterminal
    change columnSum d L 6 ∈ sevenths at hvalue
    exact Or.inr ⟨q,r,u,v,a,b,c,A,B,C,hcase,ha,hb,hc,hFour,h,H,allowed,
      hh,hpath,hH,hsource,hch,hAH,hLH,hclock,hretainedP,sevenths,hterminalP,hvalue⟩

/-- The original Eleven history with the terminal sum correlated to those SAME rows. -/
theorem actual196_eleven_history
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
         carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1] ∧
        [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6] ∈ FixedIncomingSevenLiftCuts.retainedHistories ∧
        ∃ sevenths : List Nat,
          ([wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6],sevenths) ∈ FixedIncomingSeventhTerminalCuts.terminalCases ∧
          columnSum d L 6 ∈ sevenths := by
  obtain ⟨hL13,ht20,hUpper,hLower,h,a,b,c,e,f,j,k,H,A,B,C,E,F,J,K,
      hh,ha,hb,hc,he,hf,hj,hk,hHistory,q,r,u,v,allowed,hcase,hLifted,hwidth,hclock,
      hretained⟩ :=
    FocusedElevenSevenLiftHistory.actual196_history
      t d L hd hL p s z options hp hcurrent
  have hparts := hHistory
  obtain ⟨_hA,_hB,_hC,_hE,_hF,_hJ,_hK,_hap5,_hbp5,_hcp5,_hep5,
      _hfp,_hjp,_hkp,hAF,hBF,hCF,hEF,hJF,hKF,hLF,
      _hca,_hcb,_hcc,_hce,_hcf,_hcj,_hck,_hceback⟩ := hparts
  let path : List Word := [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6]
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
  obtain ⟨sevenths,hterminal,hvalue⟩ := terminal_from_retained
    196 (t-8) path hretained ds Ws hcanon hwidths hprefixes
  change columnSum d L 6 ∈ sevenths at hvalue
  exact ⟨hL13,ht20,hUpper,hLower,h,a,b,c,e,f,j,k,H,A,B,C,E,F,J,K,
    hh,ha,hb,hc,he,hf,hj,hk,hHistory,q,r,u,v,allowed,hcase,hLifted,hwidth,hclock,
    hretained,sevenths,hterminal,hvalue⟩

#print axioms actual196_ten_history
#print axioms actual196_eleven_history
end P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories
