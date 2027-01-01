import P196.Direct196Overflow.COneAOneG42PairedHistory
import P196.Direct196Overflow.COneOnePairedNine

/-!
SOURCE_ONLY_UNCOMPILED.
Retain the SAME supplied actual G42/H/J rows and the original complete
paired-history conclusion. The new nine-column restriction consists of
23 correlated scalar cases, including both surviving G8=2 and G8=11 arms.
The finite checks are kernel decision proofs, not an inverse enumeration.
No occurrence, older-row exclusion, strict return or unbounded-nine claim.
-/
namespace Direct196Overflow.COneAOneG42NextColumn
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumn SevenColumnProjection
open Direct196Overflow.COneAOneG42PairedHistory
open Direct196Overflow.COneOnePairedNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- All coordinates are zero-based. Every carry refers to the SAME row
with its own width: Jfar9, Hfar10, and Gfar9 are retained jointly. -/
def G42NextCases (j8 g8 j9 h9 g9 r9 jFar9 hFar10 gFar9 : Nat) : Prop :=
  (j8=1 ∧ g8=2 ∧ j9=2 ∧ h9=3 ∧ g9=7 ∧ r9=9 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=1 ∧ g8=2 ∧ j9=3 ∧ h9=4 ∧ g9=10 ∧ r9=3 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=4 ∧ h9=5 ∧ g9=11 ∧ r9=4 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=6 ∧ h9=7 ∧ g9=16 ∧ r9=9 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=11 ∧ h9=3 ∧ g9=7 ∧ r9=9 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=1 ∧ g8=2 ∧ j9=12 ∧ h9=4 ∧ g9=10 ∧ r9=3 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=13 ∧ h9=5 ∧ g9=11 ∧ r9=4 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=1 ∧ g8=2 ∧ j9=15 ∧ h9=7 ∧ g9=16 ∧ r9=9 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=4 ∧ h9=9 ∧ g9=0 ∧ r9=2 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=5 ∧ h9=10 ∧ g9=1 ∧ r9=3 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=5 ∧ h9=10 ∧ g9=2 ∧ r9=4 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=8 ∧ h9=13 ∧ g9=7 ∧ r9=9 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=14 ∧ g9=9 ∧ r9=1 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=14 ∧ g9=9 ∧ r9=2 ∧ jFar9=0 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=14 ∧ g9=10 ∧ r9=3 ∧ jFar9=0 ∧ hFar10=1 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=9 ∧ h9=15 ∧ g9=11 ∧ r9=4 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=13 ∧ h9=9 ∧ g9=0 ∧ r9=2 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=14 ∧ h9=10 ∧ g9=1 ∧ r9=3 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=14 ∧ h9=10 ∧ g9=2 ∧ r9=4 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=17 ∧ h9=13 ∧ g9=7 ∧ r9=9 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=18 ∧ h9=14 ∧ g9=9 ∧ r9=1 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=0) ∨
  (j8=5 ∧ g8=11 ∧ j9=18 ∧ h9=14 ∧ g9=9 ∧ r9=2 ∧ jFar9=1 ∧ hFar10=0 ∧ gFar9=1) ∨
  (j8=5 ∧ g8=11 ∧ j9=18 ∧ h9=14 ∧ g9=10 ∧ r9=3 ∧ jFar9=1 ∧ hFar10=1 ∧ gFar9=1)

set_option maxHeartbeats 0 in
private theorem checked_two :
    ∀ x : Fin 19, ∀ jb hb gb : Fin 2,
      let jFar9 : Nat := (x.val+jb.val)/10
      let h9 : Nat := x.val%10+(1+jFar9)%10
      let g9 : Nat := (h9+1)%10+(h9+hb.val)%10
      let gFar9 : Nat := (g9+gb.val)/10
      let r9 : Nat := g9%10+(2+gFar9)%10
      (h9+hb.val)/10=0 →
      (r9≤4 ∨ r9=9) →
      G42NextCases 1 2 x.val h9 g9 r9 jFar9 hb.val gFar9 := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem checked_eleven :
    ∀ x : Fin 19, ∀ jb hb gb : Fin 2,
      let jFar9 : Nat := (x.val+jb.val)/10
      let h9 : Nat := x.val%10+(5+jFar9)%10
      let g9 : Nat := (h9+1)%10+(h9+hb.val)%10
      let gFar9 : Nat := (g9+gb.val)/10
      let r9 : Nat := (g9+1)%10+(11+gFar9)%10
      (h9+hb.val)/10=1 →
      (r9≤4 ∨ r9=9) →
      G42NextCases 5 11 x.val h9 g9 r9 jFar9 hb.val gFar9 := by
  decide +kernel

private theorem next_cases_nat
    (j8 g8 lowG farH j9 h9 g9 r9 jFar9 jFar10 hFar10 gFar9 gFar10 : Nat)
    (previous :
      (j8=1 ∧ g8=2 ∧ lowG=0 ∧ farH=0) ∨
      (j8=5 ∧ g8=11 ∧ lowG=1 ∧ farH=1))
    (jBound : j9≤18)
    (jBit : jFar10≤1) (hBit : hFar10≤1) (gBit : gFar10≤1)
    (reverseJ : jFar9=(j9+jFar10)/10)
    (emittedJ : h9=j9%10+(j8+jFar9)%10)
    (reverseH : farH=(h9+hFar10)/10)
    (emittedH : g9=(h9+1)%10+(h9+hFar10)%10)
    (reverseG : gFar9=(g9+gFar10)/10)
    (emittedG : r9=(g9+lowG)%10+(g8+gFar9)%10)
    (small : r9≤4 ∨ r9=9) :
    G42NextCases j8 g8 j9 h9 g9 r9 jFar9 hFar10 gFar9 := by
  rcases previous with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · subst jFar9
    subst h9
    subst g9
    subst gFar9
    subst r9
    simp only [Nat.add_zero] at small ⊢
    exact checked_two ⟨j9,by omega⟩ ⟨jFar10,by omega⟩
      ⟨hFar10,by omega⟩ ⟨gFar10,by omega⟩ reverseH.symm small
  · subst jFar9
    subst h9
    subst g9
    subst gFar9
    subst r9
    exact checked_eleven ⟨j9,by omega⟩ ⟨jFar10,by omega⟩
      ⟨hFar10,by omega⟩ ⟨gFar10,by omega⟩ reverseH.symm small

private theorem cases_bounds
    (j8 g8 j9 h9 g9 r9 jFar9 hFar10 gFar9 : Nat)
    (caseRows : G42NextCases j8 g8 j9 h9 g9 r9 jFar9 hFar10 gFar9) :
    1≤r9 ∧ (g8=2 → 3≤r9) := by
  unfold G42NextCases at caseRows
  omega


/-- Diagnostic scalar witnesses only. These finite tuples do not construct
canonical orbit rows or supply any earlier N ancestry. They preserve the
eight saved middle-port alternatives and the next shared-cut equations. -/
private def middleLocalWitness (b x c : List Nat) : Prop :=
  b.length=6 ∧ x.length=8 ∧ c.length=7 ∧
  b ∈ [[0,9,7,2,3,11],[0,9,7,11,3,15],[0,9,16,2,8,1],[0,9,16,11,8,5],[2,10,7,3,3,11],[2,10,7,12,3,16],[2,10,16,3,8,1],[2,10,16,12,8,6]] ∧
  x.all (fun z => decide (z≤18))=true ∧
  c.all (fun z => decide (z≤1))=true ∧
  let k8 := b.getD 0 0
  let m7 := b.getD 2 0
  let m8 := b.getD 3 0
  let v9 := x.getD 0 0
  let m9 := x.getD 1 0
  let l9 := x.getD 2 0
  let k9 := x.getD 3 0
  let j9 := x.getD 4 0
  let h9 := x.getD 5 0
  let g9 := x.getD 6 0
  let r9 := x.getD 7 0
  let vb := c.getD 0 0
  let mb := c.getD 1 0
  let lb := c.getD 2 0
  let kb := c.getD 3 0
  let jb := c.getD 4 0
  let hb := c.getD 5 0
  let gb := c.getD 6 0
  let j8 := if k8=0 then 1 else 5
  let g8 := if k8=0 then 2 else 11
  let lowG := if k8=0 then 0 else 1
  (v9+vb)/10=m8%2 ∧
  m9=(v9+(1-m7/10))%10+(v9+vb)%10 ∧
  l9=(m9+m8/10)%10+(m8+(m9+mb)/10)%10 ∧
  (l9+lb)/10=1 ∧
  k9=(l9+1)%10+(l9+lb)%10 ∧
  (k9+kb)/10=0 ∧ j9=k9%10+(k9+kb)%10 ∧
  h9=j9%10+(j8+(j9+jb)/10)%10 ∧
  (h9+hb)/10=lowG ∧ g9=(h9+1)%10+(h9+hb)%10 ∧
  r9=(g9+lowG)%10+(g8+(g9+gb)/10)%10 ∧
  (r9≤4 ∨ r9=9)

private def middleWitnesses : List (List Nat × List Nat × List Nat) :=
  [
    ([0,9,7,2,3,11],[3,8,10,1,2,3,7,9],[1,0,0,0,0,0,0]),
    ([0,9,7,2,3,11],[3,8,10,1,3,4,10,3],[1,0,0,1,0,1,0]),
    ([0,9,7,2,3,11],[3,8,10,2,4,5,11,4],[1,0,1,0,0,0,0]),
    ([0,9,7,11,3,15],[13,8,10,1,2,3,7,9],[1,0,0,0,0,0,0]),
    ([0,9,7,11,3,15],[13,8,10,1,3,4,10,3],[1,0,0,1,0,1,0]),
    ([0,9,7,11,3,15],[13,8,10,2,4,5,11,4],[1,0,1,0,0,0,0]),
    ([0,9,16,2,8,1],[4,8,10,1,2,3,7,9],[0,0,0,0,0,0,0]),
    ([0,9,16,2,8,1],[4,8,10,1,3,4,10,3],[0,0,0,1,0,1,0]),
    ([0,9,16,2,8,1],[4,8,10,2,4,5,11,4],[0,0,1,0,0,0,0]),
    ([0,9,16,11,8,5],[14,8,10,1,2,3,7,9],[0,0,0,0,0,0,0]),
    ([0,9,16,11,8,5],[14,8,10,1,3,4,10,3],[0,0,0,1,0,1,0]),
    ([0,9,16,11,8,5],[14,8,10,2,4,5,11,4],[0,0,1,0,0,0,0]),
    ([2,10,7,3,3,11],[13,7,10,2,4,9,0,2],[0,0,1,0,0,1,0]),
    ([2,10,7,3,3,11],[13,7,10,2,5,10,1,3],[0,0,1,1,0,0,0]),
    ([2,10,7,3,3,11],[13,7,10,2,5,10,2,4],[0,0,1,1,0,1,0]),
    ([2,10,7,3,3,11],[13,8,11,4,8,13,7,9],[1,0,1,0,0,0,0]),
    ([2,10,7,3,3,11],[13,8,11,4,9,14,9,1],[1,0,1,1,0,0,0]),
    ([2,10,7,12,3,16],[3,7,10,2,4,9,0,2],[0,0,1,0,0,1,0]),
    ([2,10,7,12,3,16],[3,7,10,2,5,10,1,3],[0,0,1,1,0,0,0]),
    ([2,10,7,12,3,16],[3,7,10,2,5,10,2,4],[0,0,1,1,0,1,0]),
    ([2,10,7,12,3,16],[3,8,11,4,8,13,7,9],[1,0,1,0,0,0,0]),
    ([2,10,7,12,3,16],[3,8,11,4,9,14,9,1],[1,0,1,1,0,0,0]),
    ([2,10,16,3,8,1],[9,9,12,6,13,9,0,2],[1,0,1,1,0,1,0]),
    ([2,10,16,3,8,1],[9,9,13,7,14,10,1,3],[1,1,0,0,0,0,0]),
    ([2,10,16,3,8,1],[9,9,13,7,14,10,2,4],[1,1,0,0,0,1,0]),
    ([2,10,16,3,8,1],[9,9,13,8,17,13,7,9],[1,1,1,1,0,0,0]),
    ([2,10,16,3,8,1],[14,8,11,4,9,14,9,1],[0,0,1,1,0,0,0]),
    ([2,10,16,12,8,6],[3,7,10,2,4,9,0,2],[1,0,1,0,0,1,0]),
    ([2,10,16,12,8,6],[3,7,10,2,5,10,1,3],[1,0,1,1,0,0,0]),
    ([2,10,16,12,8,6],[3,7,10,2,5,10,2,4],[1,0,1,1,0,1,0]),
    ([2,10,16,12,8,6],[4,8,11,4,8,13,7,9],[0,0,1,0,0,0,0]),
    ([2,10,16,12,8,6],[4,8,11,4,9,14,9,1],[0,0,1,1,0,0,0])
  ]

set_option maxHeartbeats 0 in
private theorem middle_witnesses_checked :
    middleWitnesses.all
      (fun w => decide (middleLocalWitness w.1 w.2.1 w.2.2))=true := by
  decide +kernel

theorem actual_g42_next_cases
    (t n H J : Nat) (d h j r p current : Nat → Nat)
    (canG : Canonical (orbit 196 t) d n)
    (canH : Canonical (orbit 196 (t-1)) h H)
    (canJ : Canonical (orbit 196 (t-2)) j J)
    (headG : wordPrefix (columnSum d n) 7=[10,15,1,16,7,16,2])
    (nextH : nextWidth (columnSum h H) H=n)
    (nextJ : nextWidth (columnSum j J) J=H)
    (mapH : ∀ k,k<n → nextColumns (columnSum h H) H k=columnSum d n k)
    (mapJ : ∀ k,k<H → nextColumns (columnSum j J) J k=columnSum h H k)
    (adR : Admissible (n+1) r) (adP : Admissible (n+1) p)
    (zeroR : carry r (n+1)=0) (zeroP : carry p (n+1)=0)
    (mapG : ∀ k,k<n+1 → nextColumns (columnSum d n) n k=r k)
    (mapR : ∀ k,k<n+1 → nextColumns r (n+1) k=p k)
    (mapP : ∀ k,k<n+1 → nextColumns p (n+1) k=current k)
    (cut : OneZeroCut (n+1) 7 r p) (nine : r 7=9) :
    (13≤n ∧ 19≤t ∧
    wordPrefix (columnSum h H) 7=[5,7,10,17,13,7,11] ∧
    carry (columnSum h H) H=0 ∧ H=n ∧
    carry (columnSum j J) J=1 ∧ J+1=H ∧
    columnSum j J 0=14 ∧ columnSum j J 6=17 ∧
    columnSum j J 7=9 ∧ columnSum h H 7=7 ∧
    carry (columnSum h H) 7=1 ∧ carry (columnSum h H) (H-7)=0 ∧
    carry (columnSum h H) 8=0 ∧ carry (columnSum h H) (H-8)=1 ∧
    carry (columnSum j J) 7=1 ∧ carry (columnSum j J) (J-7)=0 ∧
    carry (columnSum j J) 8=1 ∧ carry (columnSum j J) (J-8)=0 ∧
    ((columnSum j J 8=1 ∧ columnSum h H 8=11 ∧
      columnSum d n 8=2 ∧ carry (columnSum h H) (H-9)=0) ∨
     (columnSum j J 8=5 ∧ columnSum h H 8=15 ∧
      columnSum d n 8=11 ∧ carry (columnSum h H) (H-9)=1)) ∧
    carry (columnSum j J) 9=0 ∧ carry (columnSum h H) 9=1) ∧
    r 8=9 ∧ p 7=9 ∧ p 8=9 ∧ OneZeroCut (n+1) 9 r p ∧
    1≤r 9 ∧ (columnSum d n 8=2 → 3≤r 9) ∧
    G42NextCases (columnSum j J 8) (columnSum d n 8)
      (columnSum j J 9) (columnSum h H 9) (columnSum d n 9) (r 9)
      (carry (columnSum j J) (J-9)) (carry (columnSum h H) (H-10))
      (carry (columnSum d n) (n-9)) := by
  obtain ⟨u,W,canU,lower,upper⟩ := DecimalWidthGrowth.numeric196_width_bounds t
  obtain ⟨sameWidth,_⟩ :=
    SevenColumnKernel.PalindromeBridge.canonical_unique canG canU
  have three : 3≤n := by omega
  have adG := canonical_admissible _ _ _ canG
  have adH := canonical_admissible _ _ _ canH
  have adJ := canonical_admissible _ _ _ canJ
  have room : 13≤n :=
    reuseG42History[room_of_head] false n (columnSum d n) three adG headG
  have g0 : columnSum d n 0=10 :=
    congrArg (fun w : List Nat => w.getD 0 0) headG
  have g6 : columnSum d n 6=2 :=
    congrArg (fun w : List Nat => w.getD 6 0) headG
  have growingG := OverflowNormalizationNine.outer_large_overflow
    (columnSum d n) n adG (by omega)
  have lowerG :=
    Direct196Overflow.COneAOneG42G47EighthLower.actual_g42_eighth_lower
      t n d canG headG
  obtain ⟨rEight,pSeven,pEight,cutNine,gSevenCases,gEightCases⟩ :=
    growing_paired_nine_advance n 7 (columnSum d n) r p current
      (by decide) (by omega) adG adR adP growingG zeroR zeroP
      mapG mapR mapP cut (Or.inl g6) nine
  have gSeven : columnSum d n 7=16 := by omega
  have history := actual_g42_paired_history t n H J d h j
    canG canH canJ headG nextH nextJ mapH mapJ gSeven gEightCases
  have retained := history
  rcases retained with
    ⟨_room,_clock,_headH,zeroH,exactH,oneJ,exactJ,_j0,_j6,_j7,_h7,
      _low7H,_far7H,_low8H,_far8H,_low7J,_far7J,_low8J,_far8J,
      triples,low9J,low9H⟩
  have low8GBit := carry_bounded (columnSum d n) n adG.2.2.1 8 (by omega)
  have low9G :
      carry (columnSum d n) 9=(columnSum d n 8+carry (columnSum d n) 8)/10 := rfl
  have previous :
      (columnSum j J 8=1 ∧ columnSum d n 8=2 ∧
        carry (columnSum d n) 9=0 ∧ carry (columnSum h H) (H-9)=0) ∨
      (columnSum j J 8=5 ∧ columnSum d n 8=11 ∧
        carry (columnSum d n) 9=1 ∧ carry (columnSum h H) (H-9)=1) := by
    rcases triples with ⟨jEight,_hEight,gEight,farNine⟩ |
      ⟨jEight,_hEight,gEight,farNine⟩
    · exact Or.inl ⟨jEight,gEight,by omega,farNine⟩
    · exact Or.inr ⟨jEight,gEight,by omega,farNine⟩
  have reverse9J := (folded_carry_transition (columnSum j J) J 9
    (by omega) adJ.2.2.2.1).2
  rw [show J-1-9=J-10 by omega] at reverse9J
  have emitted9J := reuseG42HistoryLift[growing_emission]
    (columnSum j J) J 9 adJ (by decide) (by omega) oneJ
  rw [mapJ 9 (by omega),low9J,show (9:Nat)-1=8 by decide] at emitted9J
  simp only [Nat.add_zero] at emitted9J
  have reverse9H := (folded_carry_transition (columnSum h H) H 9
    (by omega) adH.2.2.2.1).2
  rw [show H-1-9=H-10 by omega] at reverse9H
  have emitted9H := folded_emission_no_overflow (columnSum h H) H 9
    (by omega) adH.2.2.2.1 zeroH
  rw [mapH 9 (by omega),low9H,show H-1-9=H-10 by omega] at emitted9H
  have reverse9G := (folded_carry_transition (columnSum d n) n 9
    (by omega) adG.2.2.2.1).2
  rw [show n-1-9=n-10 by omega] at reverse9G
  have emitted9G := reuseG42HistoryLift[growing_emission]
    (columnSum d n) n 9 adG (by decide) (by omega) growingG
  rw [mapG 9 (by omega),show (9:Nat)-1=8 by decide] at emitted9G
  have small := (one_zero_cut_advance (n+1) 9 r p current
    (by omega) adR adP zeroR zeroP mapR mapP cutNine).1
  have localCases := next_cases_nat
    (columnSum j J 8) (columnSum d n 8) (carry (columnSum d n) 9)
    (carry (columnSum h H) (H-9))
    (columnSum j J 9) (columnSum h H 9) (columnSum d n 9) (r 9)
    (carry (columnSum j J) (J-9)) (carry (columnSum j J) (J-10))
    (carry (columnSum h H) (H-10)) (carry (columnSum d n) (n-9))
    (carry (columnSum d n) (n-10))
    previous (adJ.2.2.1 9 (by omega))
    (carry_bounded (columnSum j J) J adJ.2.2.1 (J-10) (by omega))
    (carry_bounded (columnSum h H) H adH.2.2.1 (H-10) (by omega))
    (carry_bounded (columnSum d n) n adG.2.2.1 (n-10) (by omega))
    reverse9J emitted9J reverse9H emitted9H reverse9G emitted9G small
  have bounds := cases_bounds _ _ _ _ _ _ _ _ _ localCases
  exact ⟨history,rEight,pSeven,pEight,cutNine,bounds.1,bounds.2,localCases⟩

#print axioms G42NextCases
#print axioms actual_g42_next_cases
end Direct196Overflow.COneAOneG42NextColumn
