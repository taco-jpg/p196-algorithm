import P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111
import P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts

namespace P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

private theorem covered_history
    (p s z : Word) (options : List Word)
    (w q r u v : Word) (allowed : List Word) (x : Word)
    (hp : (p,s,z,options) ∈ FocusedElevenIncomingClock0000111.focusedCases)
    (hw : w ∈ options)
    (hcase : (w,q,r,u,v,allowed) ∈ OldestSixLiftedFork.liftedCases)
    (hx : x ∈ allowed) :
    [x,v,u,r,q,w,z,s,p] ∈ FixedIncomingSevenLiftCuts.originalHistories := by
  have checked : FocusedElevenIncomingClock0000111.focusedCases.all (fun item =>
    OldestSixLiftedFork.liftedCases.all (fun row => decide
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
         carry (columnSum j J) J,carry (columnSum k K) K] = [1,0,0,0,0,1,1,1] ∧
        [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6] ∈ FixedIncomingSevenLiftCuts.retainedHistories := by
  obtain ⟨hL13,ht20,hUpper,hLower,h,a,b,c,e,f,j,k,H,A,B,C,E,F,J,K,
      hh,ha,hb,hc,he,hf,hj,hk,hHistory,q,r,u,v,allowed,hcase,hLifted,hwidth,hclock⟩ :=
    FocusedElevenIncomingClock10000111.actual196_history
      t d L hd hL p s z options hp hcurrent
  have hparts := hHistory
  obtain ⟨_hA,_hB,_hC,_hE,_hF,_hJ,_hK,_hap5,_hbp5,_hcp5,_hep5,
      hfp,hjp,hkp,hAF,hBF,hCF,hEF,hJF,hKF,hLF,
      _hca,_hcb,_hcc,_hce,_hcf,_hcj,_hck,_hceback⟩ := hparts
  have hlparts := hLifted
  obtain ⟨_hFour,_hH,hAllowed,hap6,hbp6,hcp6,hep6,_hch,_hAH⟩ := hlparts
  let path : List Word := [wordPrefix (columnSum h H) 6,wordPrefix (columnSum a A) 6,wordPrefix (columnSum b B) 6,wordPrefix (columnSum c C) 6,wordPrefix (columnSum e E) 6,wordPrefix (columnSum f F) 6,wordPrefix (columnSum j J) 6,wordPrefix (columnSum k K) 6,wordPrefix (columnSum d L) 6]
  have horiginal : path ∈ FixedIncomingSevenLiftCuts.originalHistories := by
    dsimp only [path]
    rw [hcurrent,hjp,hkp,hap6,hbp6,hcp6,hep6]
    exact covered_history p s z options (wordPrefix (columnSum f F) 6)
      q r u v allowed (wordPrefix (columnSum h H) 6) hp hfp hcase hAllowed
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
  exact ⟨hL13,ht20,hUpper,hLower,h,a,b,c,e,f,j,k,H,A,B,C,E,F,J,K,
    hh,ha,hb,hc,he,hf,hj,hk,hHistory,q,r,u,v,allowed,hcase,hLifted,hwidth,hclock,
    hretained⟩

#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory
