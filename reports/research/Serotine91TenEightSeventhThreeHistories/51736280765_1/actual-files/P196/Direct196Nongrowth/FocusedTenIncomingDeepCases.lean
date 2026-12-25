import P196.Direct196Nongrowth.EarlierSixAncestryCuts
import P196.Direct196Nongrowth.FocusedSixIncomingClock0111

namespace P196.Direct196Nongrowth.FocusedTenIncomingDeepCases
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def currentCases : List (Word × Word × List Word) := [([1,7,15,10,9,8],[10,6,9,1,17,9],[[9,16,11,9,7,2],[9,16,11,9,7,11]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[[9,16,11,9,7,3],[9,16,11,9,7,12]])]

def focusedCases : List (Word × Word × Word × List Word) := [([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,2],[[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]),([1,7,15,10,9,8],[10,6,9,1,17,9],[9,16,11,9,7,11],[[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,3],[[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]),([1,7,15,10,9,9],[10,6,9,1,17,10],[9,16,11,9,7,12],[[18,16,13,5,2,9]])]

private def optionsFor (z : Word) : List Word :=
  if z = [9,16,11,9,7,2] then [[18,7,4,5,11,9],[18,16,13,5,2,0],[18,16,13,5,11,9]]
  else if z = [9,16,11,9,7,11] then [[18,7,4,5,2,18],[18,16,13,5,2,9],[18,16,13,5,11,18]]
  else if z = [9,16,11,9,7,3] then [[18,7,4,5,11,10],[18,16,13,5,2,1],[18,16,13,5,2,10],[18,16,13,5,11,10]]
  else [[18,16,13,5,2,9]]

private abbrev ShortConflicts (w : Word) : Prop :=
  (w[0]! ≠ w[5]! ∨ w[1]! ≠ w[4]!) ∧
    w[1]! ≠ w[5]! ∧ w[2]! ≠ w[5]! ∧
    w[3]! ≠ w[5]! ∧ w[4]! ≠ w[5]!

private theorem current_case_spec (p s : Word) (zs : List Word)
    (hp : (p,s,zs) ∈ currentCases) :
    (p,s,zs) ∈ FocusedSixGrandparents.grandparentCases ∧
    (p[0]! = 1 ∧ p[1]! = 7 ∧ p[2]! = 15 ∧ p[3]! = 10 ∧
      8 ≤ p[5]! ∧ p[5]! ≤ 9) ∧
    zs.all (fun z => decide
      ((p,s,z,optionsFor z) ∈ focusedCases ∧
       (z,optionsFor z) ∈ EarlierSixAncestryCuts.deepCases)) = true := by
  have checked : currentCases.all (fun item => decide
      ((item.1,item.2.1,item.2.2) ∈ FocusedSixGrandparents.grandparentCases ∧
      (item.1[0]! = 1 ∧ item.1[1]! = 7 ∧ item.1[2]! = 15 ∧
        item.1[3]! = 10 ∧ 8 ≤ item.1[5]! ∧ item.1[5]! ≤ 9) ∧
      item.2.2.all (fun z => decide
        ((item.1,item.2.1,z,optionsFor z) ∈ focusedCases ∧
         (z,optionsFor z) ∈ EarlierSixAncestryCuts.deepCases)) = true)) = true := by
    decide
  exact of_decide_eq_true ((List.all_eq_true.mp checked) (p,s,zs) hp)

private theorem earlier_case_conflicts (p s z : Word) (options : List Word)
    (hp : (p,s,z,options) ∈ focusedCases) :
    options.all (fun w => decide (ShortConflicts w)) = true := by
  have checked : focusedCases.all (fun item =>
      item.2.2.2.all (fun w => decide (ShortConflicts w))) = true := by
    decide
  exact (List.all_eq_true.mp checked) (p,s,z,options) hp

private theorem physical_width_eleven
    (q : Nat → Nat) (W : Nat) (ha : Admissible W q) (hW : 6 ≤ W)
    (w : Word) (hw : wordPrefix q 6 = w) (hconf : ShortConflicts w) :
    11 ≤ W := by
  rw [← hw] at hconf
  change (q 0 ≠ q 5 ∨ q 1 ≠ q 4) ∧
    q 1 ≠ q 5 ∧ q 2 ≠ q 5 ∧ q 3 ≠ q 5 ∧ q 4 ≠ q 5 at hconf
  obtain ⟨h6,h7,h8,h9,h10⟩ := hconf
  by_cases hwide : 11 ≤ W
  · exact hwide
  · have hcases : W = 6 ∨ W = 7 ∨ W = 8 ∨ W = 9 ∨ W = 10 := by omega
    rcases hcases with hW6 | hW7 | hW8 | hW9 | hW10
    · have hs0 := ha.2.2.2.1 0 ha.1
      have hs1 := ha.2.2.2.1 1 (by omega)
      have h05 : q 0 = q 5 := by simpa only [hW6] using hs0
      have h14 : q 1 = q 4 := by simpa only [hW6] using hs1
      rcases h6 with hne | hne <;> omega
    · have hs := ha.2.2.2.1 1 (by omega)
      have heq : q 1 = q 5 := by simpa only [hW7] using hs
      omega
    · have hs := ha.2.2.2.1 2 (by omega)
      have heq : q 2 = q 5 := by simpa only [hW8] using hs
      omega
    · have hs := ha.2.2.2.1 3 (by omega)
      have heq : q 3 = q 5 := by simpa only [hW9] using hs
      omega
    · have hs := ha.2.2.2.1 4 (by omega)
      have heq : q 4 = q 5 := by simpa only [hW10] using hs
      omega

private theorem actual196_case_age
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p : Word) (hcurrent : wordPrefix (columnSum d L) 6 = p)
    (hspec : p[0]! = 1 ∧ p[1]! = 7 ∧ p[2]! = 15 ∧ p[3]! = 10 ∧
      8 ≤ p[5]! ∧ p[5]! ≤ 9) :
    10 ≤ L ∧ 13 ≤ t := by
  let q : Nat → Nat := columnSum d L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (orbit 196 t) d L hd
  have hprefix : wordPrefix q 6 = p := hcurrent
  rw [← hprefix] at hspec
  change q 0 = 1 ∧ q 1 = 7 ∧ q 2 = 15 ∧ q 3 = 10 ∧
    8 ≤ q 5 ∧ q 5 ≤ 9 at hspec
  obtain ⟨h0,h1,h2,h3,h5lo,h5hi⟩ := hspec
  have hL10 : 10 ≤ L := by
    by_cases hwide : 10 ≤ L
    · exact hwide
    · have hcases : L = 6 ∨ L = 7 ∨ L = 8 ∨ L = 9 := by omega
      rcases hcases with h6 | h7 | h8 | h9
      · have hs := ha.2.2.2.1 0 ha.1
        have heq : q 0 = q 5 := by simpa only [h6] using hs
        omega
      · have hs := ha.2.2.2.1 1 (by omega)
        have heq : q 1 = q 5 := by simpa only [h7] using hs
        omega
      · have hs := ha.2.2.2.1 2 (by omega)
        have heq : q 2 = q 5 := by simpa only [h8] using hs
        omega
      · have hs := ha.2.2.2.1 3 (by omega)
        have heq : q 3 = q 5 := by simpa only [h9] using hs
        omega
  obtain ⟨e,W,he,_hlower,hupper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hwidth,_hcolumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) e d W L he hd
  exact ⟨hL10,by omega⟩

def History (e f j k : Nat → Nat) (E F J K L : Nat)
    (s z : Word) (options : List Word) : Prop :=
  6 ≤ E ∧ 6 ≤ F ∧ 6 ≤ J ∧ 6 ≤ K ∧
  columnSum e E 0 = 9 ∧ columnSum f F 0 = 18 ∧
  wordPrefix (columnSum f F) 6 ∈ options ∧
  wordPrefix (columnSum j J) 6 = z ∧ wordPrefix (columnSum k K) 6 = s ∧
  E = F ∧ J = F+1 ∧ K = F+2 ∧ L = F+3 ∧
  carry (columnSum e E) E = 0 ∧ carry (columnSum f F) F = 1 ∧
  carry (columnSum j J) J = 1 ∧ carry (columnSum k K) K = 1 ∧
  carry (columnSum e E) (E-1) = 0

theorem numeric_after_twelve
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (e f j k d : Nat → Nat) (E F J K L : Nat)
    (he : Canonical (orbit n (t-4)) e E)
    (hf : Canonical (orbit n (t-3)) f F)
    (hj : Canonical (orbit n (t-2)) j J)
    (hk : Canonical (orbit n (t-1)) k K)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ currentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (z : Word) (options : List Word),
      (p,s,z,options) ∈ focusedCases ∧ History e f j k E F J K L s z options := by
  obtain ⟨hclockcase,_hspec,hcases⟩ := current_case_spec p s zs hp
  obtain ⟨hE,hF,hJ,hK,he0,hf0,hkp,hjp,hFE,hJF,hKJ,hLK,
      hce,hcf,hcj,hck,hback⟩ :=
    FocusedSixIncomingClock0111.numeric_after_six n t hn (by omega)
      e f j k d E F J K L he hf hj hk hd hL p s zs hclockcase hcurrent
  let z : Word := wordPrefix (columnSum j J) 6
  let options : List Word := optionsFor z
  have hselected :
      (p,s,z,options) ∈ focusedCases ∧
      (z,options) ∈ EarlierSixAncestryCuts.deepCases :=
    of_decide_eq_true ((List.all_eq_true.mp hcases) z hjp)
  have hft : Canonical (orbit n ((t-2)-1)) f F := by
    simpa only [show (t-2)-1 = t-3 by omega] using hf
  obtain ⟨_hFagain,hfp,_hcfAgain,_hJFAgain⟩ :=
    EarlierSixAncestryCuts.numeric_after_ten_remaining
      n (t-2) hn (by omega) f j F J hft hj hJ z options hselected.2 rfl
  exact ⟨z,options,hselected.1,hE,hF,hJ,hK,he0,hf0,hfp,rfl,hkp,
    hFE.symm,hJF,by omega,by omega,hce,hcf,hcj,hck,hback⟩

theorem numeric_after_twelve_exists
    (n t : Nat) (hn : 0 < n) (ht : 12 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ currentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit n (t-4)) e E ∧ Canonical (orbit n (t-3)) f F ∧
      Canonical (orbit n (t-2)) j J ∧ Canonical (orbit n (t-1)) k K ∧
      ∃ (z : Word) (options : List Word),
        (p,s,z,options) ∈ focusedCases ∧ History e f j k E F J K L s z options := by
  obtain ⟨e,E,he⟩ := canonical_exists (orbit n (t-4)) (orbit_positive n hn (t-4))
  obtain ⟨f,F,hf⟩ := canonical_exists (orbit n (t-3)) (orbit_positive n hn (t-3))
  obtain ⟨j,J,hj⟩ := canonical_exists (orbit n (t-2)) (orbit_positive n hn (t-2))
  obtain ⟨k,K,hk⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn (t-1))
  exact ⟨e,f,j,k,E,F,J,K,he,hf,hj,hk,
    numeric_after_twelve n t hn ht e f j k d E F J K L
      he hf hj hk hd hL p s zs hp hcurrent⟩

theorem actual196_history
    (t : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 6 ≤ L)
    (p s : Word) (zs : List Word) (hp : (p,s,zs) ∈ currentCases)
    (hcurrent : wordPrefix (columnSum d L) 6 = p) :
    14 ≤ L ∧ 21 ≤ t ∧ 2*L ≤ t+7 ∧ t+20 ≤ 4*L ∧
    ∃ (e f j k : Nat → Nat) (E F J K : Nat),
      Canonical (orbit 196 (t-4)) e E ∧ Canonical (orbit 196 (t-3)) f F ∧
      Canonical (orbit 196 (t-2)) j J ∧ Canonical (orbit 196 (t-1)) k K ∧
      ∃ (z : Word) (options : List Word),
        (p,s,z,options) ∈ focusedCases ∧ History e f j k E F J K L s z options := by
  have hspec := (current_case_spec p s zs hp).2.1
  obtain ⟨_hL10,ht13⟩ := actual196_case_age t d L hd hL p hcurrent hspec
  obtain ⟨e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,hselected,hhistory⟩ :=
    numeric_after_twelve_exists 196 t (by decide) (by omega) d L hd hL p s zs hp hcurrent
  have hkeep := hhistory
  obtain ⟨hE,hF,hJ,hK,he0,hf0,hfp,hjp,hkp,hEF,hJF,hKF,hLF,
      hce,hcf,hcj,hck,hback⟩ := hhistory
  have hconf : ShortConflicts (wordPrefix (columnSum f F) 6) :=
    of_decide_eq_true ((List.all_eq_true.mp
      (earlier_case_conflicts p s z options hselected))
      (wordPrefix (columnSum f F) 6) hfp)
  have hF11 := physical_width_eleven (columnSum f F) F
    (NormalizationBridge.canonical_admissible (orbit 196 (t-3)) f F hf)
    hF (wordPrefix (columnSum f F) 6) rfl hconf
  obtain ⟨a,A,ha,_hLower,hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨hAL,_haColumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 t) a d A L ha hd
  obtain ⟨b,B,hb,hPastLower,_hPastUpper⟩ :=
    DecimalWidthGrowth.numeric196_width_bounds (t-3)
  obtain ⟨hBF,_hbColumns⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit 196 (t-3)) b f B F hb hf
  exact ⟨by omega,by omega,by omega,by omega,
    e,f,j,k,E,F,J,K,he,hf,hj,hk,z,options,hselected,hkeep⟩

#print axioms numeric_after_twelve
#print axioms numeric_after_twelve_exists
#print axioms actual196_history
end P196.Direct196Nongrowth.FocusedTenIncomingDeepCases
