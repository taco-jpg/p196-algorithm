import P196.Direct196Nongrowth.EarlierSixAncestryCuts
import P196.Direct196Nongrowth.FocusedSixIncomingClock0111
import P196.Direct196Nongrowth.OlderFiveForcedHistory

namespace P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def focusedCases : List (Word × Word × Word × List Word) := [([1,7,15,11,4,5],[10,6,9,2,2,3],[9,16,11,9,11,10],[[18,16,13,5,15,4],[18,16,13,5,15,13]]),([1,7,15,11,4,6],[10,6,9,2,2,4],[9,16,11,9,11,11],[[18,16,13,5,15,5],[18,16,13,5,15,14]]),([1,7,15,11,4,7],[10,6,9,2,2,5],[9,16,11,9,11,12],[[18,16,13,5,15,6],[18,16,13,5,15,15]])]


def History (a b c e f j k : Nat → Nat) (A B C E F J K L : Nat)
    (s z : Word) (options : List Word) : Prop :=
  6 ≤ A ∧ 6 ≤ B ∧ 6 ≤ C ∧ 6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  wordPrefix (columnSum a A) 5 = [1,3,10,13,11] ∧
  wordPrefix (columnSum b B) 5 = [2,7,1,8,4] ∧
  wordPrefix (columnSum c C) 5 = [4,14,2,16,8] ∧
  wordPrefix (columnSum e E) 5 = [9,8,6,12,17] ∧
  wordPrefix (columnSum f F) 6 ∈ options ∧
  wordPrefix (columnSum j J) 6 = z ∧ wordPrefix (columnSum k K) 6 = s ∧
  A = F ∧ B = F ∧ C = F ∧ E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum a A) A = 0 ∧ carry (columnSum b B) B = 0 ∧
  carry (columnSum c C) C = 0 ∧ carry (columnSum e E) E = 0 ∧
  carry (columnSum f F) F = 1 ∧ carry (columnSum j J) J = 1 ∧
  carry (columnSum k K) K = 1 ∧ carry (columnSum e E) (E-1) = 0


private theorem case_bridge (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ focusedCases) :
    (p,s,[z]) ∈ FocusedSixGrandparents.grandparentCases ∧
    (z,options) ∈ EarlierSixAncestryCuts.shallowCases ∧
    options.all (fun w => decide (w.take 5 = [18,16,13,5,15])) = true := by
  have checked : focusedCases.all (fun item => decide
      ((item.1,item.2.1,[item.2.2.1]) ∈ FocusedSixGrandparents.grandparentCases ∧
       (item.2.2.1,item.2.2.2) ∈ EarlierSixAncestryCuts.shallowCases ∧
       item.2.2.2.all (fun w => decide (w.take 5 = [18,16,13,5,15])) = true)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,s,z,options) hp)


private theorem case_spec (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ focusedCases) :
    p[0]! = 1 ∧ p[2]! = 15 ∧ p[3]! = 11 ∧ p[4]! = 4 ∧
      5 ≤ p[5]! ∧ p[5]! ≤ 7 := by
  have checked : focusedCases.all (fun item => decide
      (item.1[0]! = 1 ∧ item.1[2]! = 15 ∧ item.1[3]! = 11 ∧ item.1[4]! = 4 ∧
        5 ≤ item.1[5]! ∧ item.1[5]! ≤ 7)) = true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,s,z,options) hp)


private theorem actual196_case_age
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p : Word) (hcurrent : wordPrefix (columnSum d L) 6 = p)
    (hspec : p[0]! = 1 ∧ p[2]! = 15 ∧ p[3]! = 11 ∧
      p[4]! = 4 ∧ 5 ≤ p[5]! ∧ p[5]! ≤ 7) :
    11 ≤ L ∧ 15 ≤ t := by
  let q : Nat → Nat := columnSum d L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hprefix : wordPrefix q 6 = p := hcurrent
  rw [← hprefix] at hspec
  change q 0 = 1 ∧ q 2 = 15 ∧ q 3 = 11 ∧
    q 4 = 4 ∧ 5 ≤ q 5 ∧ q 5 ≤ 7 at hspec
  obtain ⟨h0,h2,h3,h4,h5lo,h5hi⟩ := hspec
  have hL11 : 11 ≤ L := by
    by_cases hwide : 11 ≤ L
    · exact hwide
    · have hcases : L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 ∨ L = 10 := by omega
      rcases hcases with h6 | h7 | h8 | h9 | h10
      · have hs := ha.2.2.2.1 0 ha.1
        have h05 : q 0 = q 5 := by simpa only [h6] using hs
        omega
      · have hs := ha.2.2.2.1 2 (by omega)
        have h24 : q 2 = q 4 := by simpa only [h7] using hs
        omega
      · have hs := ha.2.2.2.1 2 (by omega)
        have h25 : q 2 = q 5 := by simpa only [h8] using hs
        omega
      · have hs := ha.2.2.2.1 3 (by omega)
        have h35 : q 3 = q 5 := by simpa only [h9] using hs
        omega
      · have hs := ha.2.2.2.1 4 (by omega)
        have h45 : q 4 = q 5 := by simpa only [h10] using hs
        omega
  obtain ⟨e,W,he,_hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) e d W L he hd
  exact ⟨hL11,by omega⟩

private theorem oldest_width_ten (q : Nat → Nat) (W : Nat)
    (ha : Admissible W q) (hW : 6 ≤ W)
    (hp : wordPrefix q 5 = [1,3,10,13,11]) : 10 ≤ W := by
  have h1 := congrArg (fun w : Word => w[1]!) hp
  change q 1 = 3 at h1
  have h2 := congrArg (fun w : Word => w[2]!) hp
  change q 2 = 10 at h2
  have h3 := congrArg (fun w : Word => w[3]!) hp
  change q 3 = 13 at h3
  have h4 := congrArg (fun w : Word => w[4]!) hp
  change q 4 = 11 at h4
  by_cases hwide : 10 ≤ W
  · exact hwide
  · have hcases : W = 6 ∨ W = 7 ∨ W = 8 ∨ W = 9 := by omega
    rcases hcases with h6 | h7 | h8 | h9
    · have hs := ha.2.2.2.1 1 (by omega)
      have h14 : q 1 = q 4 := by simpa only [h6] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have h24 : q 2 = q 4 := by simpa only [h7] using hs
      omega
    · have hs := ha.2.2.2.1 3 (by omega)
      have h34 : q 3 = q 4 := by simpa only [h8] using hs
      omega
    · have hcentre : q 4 % 2 = 0 := ha.2.2.2.2 4 (by omega) (by omega)
      omega


theorem numeric_after_eight
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (a b c e f j k d : Nat → Nat) (A B C E F J K L : Nat)
    (ha : Canonical (orbit n (t-7)) a A)
    (hb : Canonical (orbit n (t-6)) b B)
    (hc : Canonical (orbit n (t-5)) c C)
    (he : Canonical (orbit n (t-4)) e E)
    (hf : Canonical (orbit n (t-3)) f F)
    (hj : Canonical (orbit n (t-2)) j J)
    (hk : Canonical (orbit n (t-1)) k K)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ focusedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    History a b c e f j k A B C E F J K L s z options := by

  obtain ⟨hclockcase,hcase,hoptions⟩ := case_bridge p s z options hp
  obtain ⟨hE,hF,hJ,hK,_hee,_hff,hkp,hjp,_hFE,hJF,hKJ,hLK,
      _hceClock,hcf,hcj,hck,hceback⟩ :=
    FocusedSixIncomingClock0111.numeric_after_six n t hn (by omega)
      e f j k d E F J K L he hf hj hk hd hL p s [z] hclockcase hcurrent
  have hjprefix : wordPrefix (columnSum j J) 6 = z := by
    simpa only [List.mem_singleton] using hjp
  have hft : Canonical (orbit n ((t-2)-1)) f F := by
    simpa only [show (t-2)-1 = t-3 by omega] using hf
  obtain ⟨_hFagain,hfp,_hcfAgain,_hJFAgain⟩ :=
    EarlierSixAncestryCuts.numeric_after_six_remaining
      n (t-2) hn (by omega) f j F J hft hj hJ z options hcase hjprefix
  have hfFive : wordPrefix (columnSum f F) 5 = [18,16,13,5,15] := by
    have hh := of_decide_eq_true
      ((List.all_eq_true.mp hoptions) (wordPrefix (columnSum f F) 6) hfp)
    change [columnSum f F 0,columnSum f F 1,columnSum f F 2,
      columnSum f F 3,columnSum f F 4] = [18,16,13,5,15] at hh
    exact hh
  have hat : Canonical (orbit n ((t-3)-4)) a A := by
    simpa only [show (t-3)-4 = t-7 by omega] using ha
  have hbt : Canonical (orbit n ((t-3)-3)) b B := by
    simpa only [show (t-3)-3 = t-6 by omega] using hb
  have hct : Canonical (orbit n ((t-3)-2)) c C := by
    simpa only [show (t-3)-2 = t-5 by omega] using hc
  have het : Canonical (orbit n ((t-3)-1)) e E := by
    simpa only [show (t-3)-1 = t-4 by omega] using he
  obtain ⟨hA,hB,hC,_hEagain,hap,hbp,hcp,hep,hAF,hBF,hCF,hEF,hca,hcb,hcc,hce⟩ :=
    OlderFiveForcedHistory.numeric_four_nongrowth
      n (t-3) (by omega) a b c e f A B C E F hat hbt hct het hf hF hfFive
  exact ⟨hA,hB,hC,hE,hF,hJ,hK,hap,hbp,hcp,hep,hfp,hjprefix,hkp,
    hAF,hBF,hCF,hEF,hJF,by omega,by omega,hca,hcb,hcc,hce,hcf,hcj,hck,hceback⟩


theorem numeric_after_eight_exists
    (n t : Nat) (hn : 0 < n) (ht : 8 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ focusedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (a b c e f j k : Nat → Nat) (A B C E F J K : Nat),
      Canonical (orbit n (t-7)) a A ∧
      Canonical (orbit n (t-6)) b B ∧
      Canonical (orbit n (t-5)) c C ∧
      Canonical (orbit n (t-4)) e E ∧
      Canonical (orbit n (t-3)) f F ∧
      Canonical (orbit n (t-2)) j J ∧
      Canonical (orbit n (t-1)) k K ∧
      History a b c e f j k A B C E F J K L s z options := by
  obtain ⟨a,A,ha⟩ := canonical_exists (orbit n (t-7)) (orbit_positive n hn (t-7))
  obtain ⟨b,B,hb⟩ := canonical_exists (orbit n (t-6)) (orbit_positive n hn (t-6))
  obtain ⟨c,C,hc⟩ := canonical_exists (orbit n (t-5)) (orbit_positive n hn (t-5))
  obtain ⟨e,E,he⟩ := canonical_exists (orbit n (t-4)) (orbit_positive n hn (t-4))
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit n (t-3)) (orbit_positive n hn (t-3))
  obtain ⟨j,J,hj⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨k,K,hk⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨a,b,c,e,f,j,k,A,B,C,E,F,J,K,ha,hb,hc,he,hf,hj,hk,
    numeric_after_eight n t hn ht a b c e f j k d A B C E F J K L
      ha hb hc he hf hj hk hd hL p s z options hp hcurrent⟩


theorem actual196_history
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ focusedCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    13 ≤ L ∧ 20 ≤ t ∧ 2*L ≤ t+6 ∧ t+16 ≤ 4*L ∧
    ∃ (a b c e f j k : Nat → Nat) (A B C E F J K : Nat),
      Canonical (orbit 196 (t-7)) a A ∧
      Canonical (orbit 196 (t-6)) b B ∧
      Canonical (orbit 196 (t-5)) c C ∧
      Canonical (orbit 196 (t-4)) e E ∧
      Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧
      Canonical (orbit 196 (t-1)) k K ∧
      History a b c e f j k A B C E F J K L s z options := by

  obtain ⟨_hL11,ht15⟩ := actual196_case_age t d L hd hL p hcurrent
    (case_spec p s z options hp)
  obtain ⟨a,b,c,e,f,j,k,A,B,C,E,F,J,K,ha,hb,hc,he,hf,hj,hk,hHistory⟩ :=
    numeric_after_eight_exists 196 t (by decide) (by omega) d L hd hL p s z options hp hcurrent
  have hparts := hHistory
  rcases hparts with ⟨hA,_hB,_hC,_hE,_hF,_hJ,_hK,hap,_hbp,_hcp,_hep,
    _hfp,_hjp,_hkp,hAF,_hBF,_hCF,_hEF,_hJF,_hKF,hLF,
    _hca,_hcb,_hcc,_hce,_hcf,_hcj,_hck,_hceback⟩
  have hAdmissible : Admissible A (columnSum a A) :=
    NormalizationBridge.canonical_admissible (orbit 196 (t-7)) a A ha
  have hA10 := oldest_width_ten (columnSum a A) A hAdmissible hA hap
  obtain ⟨u,U,hu,hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds (t-7)
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (t-7)) u a U A hu ha
  exact ⟨by omega,by omega,by omega,by omega,
    a,b,c,e,f,j,k,A,B,C,E,F,J,K,ha,hb,hc,he,hf,hj,hk,hHistory⟩

#print axioms numeric_after_eight
#print axioms numeric_after_eight_exists
#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111
