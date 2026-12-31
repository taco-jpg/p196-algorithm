import P196.CarrySwitchProfileFragments

/-! The literal original one-step map on finite/infinite run profiles.
Every unbounded input run supplies at most one unbounded output fragment.
All boundary emissions and the true terminal contribution remain exact. -/
namespace N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
open PaperThreeRun
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchGlobalRank
open N152CarrySeparation.CarrySwitchRunNormalize
open N152CarrySeparation.CarrySwitchRunPairing
open N152CarrySeparation.CarrySwitchRunControl
open N152CarrySeparation.CarrySwitchProfileFragments
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open Agent107.FoldedTransducer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def finiteFragments (rs : List Run) : List MarkedRun :=
  rs.map (fun r => (r.1,some r.2))

def blockFragments (a n l b delay growth : Nat) : List Run :=
  if n=0 then []
  else if growth=0 then
    if n=1 then [((a+l)%10+(a+b)%10,1)]
    else [((a+l)%10+blockDigit a b,1),
      (blockDigit a l+blockDigit a b,n-2),
      (blockDigit a l+(a+b)%10,1)]
  else [((a+l)%10+delay,1),(blockDigit a l+blockDigit a b,n-1)]

def profileBlock (a : Nat) (o : Option Nat) (l b delay growth : Nat) :
    List MarkedRun :=
  match o with
  | some n => finiteFragments (blockFragments a n l b delay growth)
  | none =>
      if growth=0 then
        [((a+l)%10+blockDigit a b,some 1),
         (blockDigit a l+blockDigit a b,none),
         (blockDigit a l+(a+b)%10,some 1)]
      else [((a+l)%10+delay,some 1),
        (blockDigit a l+blockDigit a b,none)]

def runFragments : List Run → Nat → Nat → Nat → Nat → List Run
  | [], _, _, _, _ => []
  | (a,n)::rs, l, h, delay, growth =>
      let b := labelExit (rs.map Prod.fst).reverse h
      blockFragments a n l b delay growth ++
        runFragments rs (blockCarry a l) h ((a+b)%10) growth

def profileFragments : List MarkedRun → Nat → Nat → Nat → Nat → List MarkedRun
  | [], _, _, _, _ => []
  | (a,o)::ps, l, h, delay, growth =>
      let b := labelExit (ps.map Prod.fst).reverse h
      profileBlock a o l b delay growth ++
        profileFragments ps (blockCarry a l) h ((a+b)%10) growth

def terminalFragments (o : Option Nat) : List Run :=
  o.toList.map (fun a => (a,1))

def completeFragments (rs : List Run) (center : Option Nat) : List Run :=
  let labels := rs.map Prod.fst
  let g := finalCarry labels center
  runFragments rs 0 (centerInlet labels center) g g ++
    terminalFragments (terminalExtra (terminalState labels center) center)

def completeProfileFragments (ps : List MarkedRun) (center : Option Nat) :
    List MarkedRun :=
  let labels := ps.map Prod.fst
  let g := finalCarry labels center
  profileFragments ps 0 (centerInlet labels center) g g ++
    finiteFragments (terminalFragments (terminalExtra (terminalState labels center) center))

def successor (ps : List MarkedRun) (center : Option Nat) : List MarkedRun :=
  normalizeProfile (completeProfileFragments ps center)

def successorCenter (ps : List MarkedRun) (center : Option Nat) : Option Nat :=
  terminalCenter (terminalState (ps.map Prod.fst) center) center

private theorem finite_fits (K : Nat) (rs : List Run) :
    Fits K (finiteFragments rs) rs := by
  induction rs with
  | nil => exact True.intro
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      exact ⟨rfl,rfl,ih⟩

private theorem finite_rank (rs : List Run) : rank (finiteFragments rs)=0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      change mark (some n)+rank (finiteFragments rs)=0
      have hm : mark (some n)=0 := rfl
      simpa only [hm,Nat.zero_add] using ih

private theorem block_expand (a n l b delay growth : Nat) :
    expand (blockFragments a n l b delay growth)=runBlock a n l b delay growth := by
  by_cases hn : n=0
  · simp only [blockFragments,runBlock,if_pos hn,expand]
  · by_cases hg : growth=0
    · by_cases hOne : n=1
      · simp only [blockFragments,runBlock,if_neg hn,if_pos hg,if_pos hOne,
          expand,List.replicate_one,List.append_nil]
      · simp only [blockFragments,runBlock,if_neg hn,if_pos hg,if_neg hOne,
          expand,List.replicate_one,List.singleton_append,List.append_nil]
    · simp only [blockFragments,runBlock,if_neg hn,if_neg hg,
        expand,List.replicate_one,List.singleton_append,List.append_nil]

private theorem block_fits (K : Nat) (hK : 0<K)
    (a : Nat) (o : Option Nat) (n l b delay growth : Nat)
    (h : coordinateMatch o (K+2) n) :
    Fits K (profileBlock a o l b delay growth)
      (blockFragments a n l b delay growth) := by
  cases o with
  | some m =>
      change n=m at h
      subst n
      exact finite_fits K (blockFragments a m l b delay growth)
  | none =>
      change K+2≤n at h
      have hn : n≠0 := by omega
      have hOne : n≠1 := by omega
      by_cases hg : growth=0
      · simp only [profileBlock,if_pos hg,blockFragments,if_neg hn,if_neg hOne]
        exact ⟨rfl,rfl,rfl,by change K≤n-2; omega,rfl,rfl,True.intro⟩
      · simp only [profileBlock,if_neg hg,blockFragments,if_neg hn]
        exact ⟨rfl,rfl,rfl,by change K≤n-1; omega,True.intro⟩

private theorem block_rank (a : Nat) (o : Option Nat) (l b delay growth : Nat) :
    rank (profileBlock a o l b delay growth)=mark o := by
  cases o with
  | some n =>
      exact finite_rank (blockFragments a n l b delay growth)
  | none =>
      unfold profileBlock
      split <;> rfl

theorem run_fragments_expand (rs : List Run) (l h delay growth : Nat) :
    expand (runFragments rs l h delay growth)=runOutput rs l h delay growth := by
  induction rs generalizing l delay with
  | nil => rfl
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      let b := labelExit (rs.map Prod.fst).reverse h
      change expand (blockFragments a n l b delay growth ++
          runFragments rs (blockCarry a l) h ((a+b)%10) growth) =
        runBlock a n l b delay growth ++
          runOutput rs (blockCarry a l) h ((a+b)%10) growth
      rw [expand_append,block_expand,ih]

theorem profile_fragments_fit (K : Nat) (hK : 0<K)
    (ps : List MarkedRun) (rs : List Run) (l h delay growth : Nat)
    (hFit : Fits (K+2) ps rs) :
    Fits K (profileFragments ps l h delay growth)
      (runFragments rs l h delay growth) := by
  induction ps generalizing rs l delay with
  | nil =>
      cases rs with
      | nil => exact True.intro
      | cons r rs => exact False.elim hFit
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      cases rs with
      | nil => exact False.elim hFit
      | cons r rs =>
          rcases r with ⟨b,n⟩
          change a=b ∧ coordinateMatch o (K+2) n ∧ Fits (K+2) ps rs at hFit
          rcases hFit with ⟨hab,hN,hTail⟩
          subst b
          have hLabels := fits_labels (K+2) ps rs hTail
          let c := labelExit (ps.map Prod.fst).reverse h
          rw [profileFragments,runFragments,← hLabels]
          exact fits_append K _ _ _ _
            (block_fits K hK a o n l c delay growth hN)
            (ih rs (blockCarry a l) ((a+c)%10) hTail)

theorem profile_fragments_rank (ps : List MarkedRun) (l h delay growth : Nat) :
    rank (profileFragments ps l h delay growth)=rank ps := by
  induction ps generalizing l delay with
  | nil => rfl
  | cons p ps ih =>
      rcases p with ⟨a,o⟩
      change rank (profileBlock a o l
        (labelExit (ps.map Prod.fst).reverse h) delay growth ++
          profileFragments ps (blockCarry a l) h
            ((a+labelExit (ps.map Prod.fst).reverse h)%10) growth) =
        mark o+rank ps
      rw [rank_append,block_rank,ih]

private theorem terminal_fragments_expand (o : Option Nat) :
    expand (terminalFragments o)=o.toList := by
  cases o with
  | none => rfl
  | some a => rfl

theorem complete_fragments_expand (rs : List Run) (center : Option Nat) :
    expand (completeFragments rs center)=(completeOutput rs center).pairs := by
  unfold completeFragments completeOutput
  rw [expand_append,run_fragments_expand,terminal_fragments_expand]

theorem complete_profile_fit (K : Nat) (hK : 0<K)
    (ps : List MarkedRun) (rs : List Run) (center : Option Nat)
    (hFit : Fits (K+2) ps rs) :
    Fits K (completeProfileFragments ps center) (completeFragments rs center) := by
  have hLabels := fits_labels (K+2) ps rs hFit
  rw [completeProfileFragments,completeFragments,← hLabels]
  exact fits_append K _ _ _ _
    (profile_fragments_fit K hK ps rs 0
      (centerInlet (ps.map Prod.fst) center)
      (finalCarry (ps.map Prod.fst) center)
      (finalCarry (ps.map Prod.fst) center) hFit)
    (finite_fits K _)

theorem complete_profile_rank (ps : List MarkedRun) (center : Option Nat) :
    rank (completeProfileFragments ps center)=rank ps := by
  unfold completeProfileFragments
  rw [rank_append,profile_fragments_rank,finite_rank,Nat.add_zero]

/-- The canonical physical successor never gains an infinite coordinate. -/
theorem successor_rank_le (ps : List MarkedRun) (center : Option Nat) :
    infiniteRank (successor ps center).length (profileVector (successor ps center)) ≤
      infiniteRank ps.length (profileVector ps) := by
  rw [← rank_eq_infiniteRank,← rank_eq_infiniteRank]
  have h := normalize_rank_le (completeProfileFragments ps center)
  rw [complete_profile_rank] at h
  exact h

private theorem center_toList (q : Nat → Nat) (L : Nat) :
    (inputCenter L q).toList=centerWord q L := by
  unfold inputCenter centerWord
  by_cases h : L%2=0 <;> simp only [h,if_true,if_false,Option.toList]

/-- Every sufficiently deep literal realization has the SAME canonical
successor profile, including the actual next center. The output reduced word
is unique. This is the original physical map, with no independent target
profile or rank-retention premise. -/
theorem original_profile_successor
    (q : Nat → Nat) (L : Nat) (ha : FoldedDecimal.Admissible L q)
    (ps : List MarkedRun) (rs : List Run) (K : Nat) (hK : 0<K)
    (hr : Reduced rs) (hExpand : expand rs=halfWord q L)
    (hFit : Fits (K+2) ps rs) :
    ∃ ss : List Run,
      Reduced ss ∧
      expand ss=halfWord (FoldedDecimal.nextColumns q L) (FoldedDecimal.nextWidth q L) ∧
      Fits K (successor ps (inputCenter L q)) ss ∧
      centerWord (FoldedDecimal.nextColumns q L) (FoldedDecimal.nextWidth q L) =
        (successorCenter ps (inputCenter L q)).toList ∧
      infiniteRank (successor ps (inputCenter L q)).length
        (profileVector (successor ps (inputCenter L q))) ≤
          infiniteRank ps.length (profileVector ps) ∧
      ∀ tt : List Run, Reduced tt →
        expand tt=halfWord (FoldedDecimal.nextColumns q L) (FoldedDecimal.nextWidth q L) →
        tt=ss := by
  let c := inputCenter L q
  let fs := completeFragments rs c
  let ss := normalizeRuns fs
  have hNorm := normalize_runs_spec fs
  have hPhysical := original_complete_control_expansion q L ha rs
    (reduced_positive rs hr) hExpand
  have hPairs := congrArg Word.pairs hPhysical
  change halfWord (FoldedDecimal.nextColumns q L) (FoldedDecimal.nextWidth q L) =
    (completeOutput rs c).pairs at hPairs
  have hExpanded : expand ss=
      halfWord (FoldedDecimal.nextColumns q L) (FoldedDecimal.nextWidth q L) :=
    hNorm.2.trans ((complete_fragments_expand rs c).trans hPairs.symm)
  have hMatched : Fits K (successor ps c) ss :=
    normalize_fits K hK (completeProfileFragments ps c) fs
      (complete_profile_fit K hK ps rs c hFit)
  have hLabels := fits_labels (K+2) ps rs hFit
  have hCenter : inputCenter (FoldedDecimal.nextWidth q L)
      (FoldedDecimal.nextColumns q L) = successorCenter ps c := by
    have h := congrArg Word.center hPhysical
    change inputCenter (FoldedDecimal.nextWidth q L)
      (FoldedDecimal.nextColumns q L) =
        terminalCenter (terminalState (rs.map Prod.fst) c) c at h
    rw [← hLabels] at h
    exact h
  have hCenterList : centerWord (FoldedDecimal.nextColumns q L)
      (FoldedDecimal.nextWidth q L) = (successorCenter ps c).toList := by
    calc
      _ = (inputCenter (FoldedDecimal.nextWidth q L)
          (FoldedDecimal.nextColumns q L)).toList :=
        (center_toList (FoldedDecimal.nextColumns q L)
          (FoldedDecimal.nextWidth q L)).symm
      _ = (successorCenter ps c).toList := congrArg Option.toList hCenter
  refine ⟨ss,hNorm.1,hExpanded,hMatched,hCenterList,successor_rank_le ps c,?_⟩
  intro tt hReduced hWord
  exact reduced_unique tt ss hReduced hNorm.1 (hWord.trans hExpanded.symm)

#print axioms run_fragments_expand
#print axioms profile_fragments_fit
#print axioms successor_rank_le
#print axioms original_profile_successor
end N152CarrySeparation.CarrySwitchPhysicalProfileSuccessor
