import P196.RunLengthDynamics.ThreeRun.Count

/-! Exact normalization of positive coefficient runs using the existing
Agent109 normalizer. Zero-length emitted tails are retained in the
concatenation; no reduced output pattern or dynamical cycle is assumed. -/
namespace N152CarrySeparation.CarrySwitchRunNormalize
open Agent109 PaperThreeRun
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def blockCarry (a e : Nat) : Nat := (a+e)/10

def blockDigit (a e : Nat) : Nat := (a+blockCarry a e)%10

/-- Unified positive-run formula. The nine case reuses norm_nine;
all other labels reuse norm_band without changing either normalizer. -/
theorem norm_run (a m e : Nat) (ha : a≤18) (he : e≤1) :
    norm (List.replicate (m+1) a) e =
      ((a+e)%10 :: List.replicate m (blockDigit a e),blockCarry a e) := by
  by_cases hNine : a=9
  · subst a
    have hc : blockCarry 9 e=e := by unfold blockCarry; omega
    simpa only [blockDigit,hc,List.replicate_succ] using norm_nine (m+1) e he
  · have hc : blockCarry a e=kOf a := by
      unfold blockCarry kOf
      split <;> omega
    have hd : (a+e)%10=a+e-10*kOf a := by
      unfold kOf
      split <;> omega
    have hs : blockDigit a e=tOf a := by
      unfold blockDigit
      rw [hc]
      unfold tOf kOf
      split <;> omega
    simpa only [hd,hs,hc] using norm_band a m e ha hNine he

def labelExit : List Nat → Nat → Nat
  | [], e => e
  | a::as, e => labelExit as (blockCarry a e)

def emittedRuns : List Run → Nat → List Run
  | [], _ => []
  | (a,n)::rs, e =>
      ((a+e)%10,1)::(blockDigit a e,n-1)::emittedRuns rs (blockCarry a e)

def emittedLabels : List Nat → Nat → List Nat
  | [], _ => []
  | a::as, e => (a+e)%10 :: blockDigit a e :: emittedLabels as (blockCarry a e)

/-- The exact same-length digits and final carry for any positive run list.
Adjacent equal output fragments and empty tails are deliberately retained. -/
theorem norm_runs (rs : List Run) (e : Nat)
    (hp : Positive rs) (hLetters : ∀ r ∈ rs, r.1≤18) (he : e≤1) :
    norm (expand rs) e =
      (expand (emittedRuns rs e),labelExit (rs.map Prod.fst) e) := by
  induction rs generalizing e with
  | nil => rfl
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      have ha : a≤18 := hLetters (a,n) List.mem_cons_self
      cases n with
      | zero =>
          have hz : 0<0 := hp (a,0) List.mem_cons_self
          omega
      | succ m =>
          have hpTail : Positive rs :=
            fun r hr => hp r (List.mem_cons_of_mem (a,m+1) hr)
          have hLettersTail : ∀ r ∈ rs, r.1≤18 :=
            fun r hr => hLetters r (List.mem_cons_of_mem (a,m+1) hr)
          have hc : blockCarry a e≤1 := by unfold blockCarry; omega
          have hTail := ih (blockCarry a e) hpTail hLettersTail hc
          rw [expand,norm_append]
          simp only [norm_run a m e ha he,hTail] <;>
            simp only [emittedRuns,expand,List.map_cons,labelExit,
              Nat.add_sub_cancel,List.replicate_succ,List.replicate_zero,
              List.nil_append,List.cons_append]

/-- The original complete normalized word includes its exact final carry.
No terminal digit is silently discarded. -/
theorem normalize_runs (rs : List Run) (e : Nat)
    (hp : Positive rs) (hLetters : ∀ r ∈ rs, r.1≤18) (he : e≤1) :
    normalize (expand rs) e =
      expand (emittedRuns rs e) ++ carryWord (labelExit (rs.map Prod.fst) e) := by
  rw [normalize_eq_norm,norm_runs rs e hp hLetters he]

/-- All emitted fragment labels depend only on the input labels and inlet.
Input lengths affect the displayed tail lengths, including possible zeros. -/
theorem emittedRuns_labels (rs : List Run) (e : Nat) :
    (emittedRuns rs e).map Prod.fst = emittedLabels (rs.map Prod.fst) e := by
  induction rs generalizing e with
  | nil => rfl
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      simp only [emittedRuns,List.map_cons,emittedLabels,ih]

/-- Each input run contributes exactly two displayed fragments. -/
theorem emittedRuns_length (rs : List Run) (e : Nat) :
    (emittedRuns rs e).length=2*rs.length := by
  induction rs generalizing e with
  | nil => rfl
  | cons r rs ih =>
      rcases r with ⟨a,n⟩
      simp only [emittedRuns,List.length_cons,ih]
      omega

/-- Varying positive run lengths changes no final carry when the complete
label sequence and actual incoming carry are retained. -/
theorem norm_same_labels (rs ss : List Run) (e : Nat)
    (hr : Positive rs) (hs : Positive ss)
    (hR : ∀ r ∈ rs, r.1≤18) (hS : ∀ r ∈ ss, r.1≤18)
    (he : e≤1) (hLabels : rs.map Prod.fst=ss.map Prod.fst) :
    (norm (expand rs) e).2=(norm (expand ss) e).2 := by
  calc
    (norm (expand rs) e).2=labelExit (rs.map Prod.fst) e :=
      congrArg Prod.snd (norm_runs rs e hr hR he)
    _=labelExit (ss.map Prod.fst) e :=
      congrArg (fun labels : List Nat => labelExit labels e) hLabels
    _=(norm (expand ss) e).2 :=
      (congrArg Prod.snd (norm_runs ss e hs hS he)).symm

#print axioms norm_run
#print axioms norm_runs
#print axioms normalize_runs
#print axioms emittedRuns_labels
#print axioms emittedRuns_length
#print axioms norm_same_labels
end N152CarrySeparation.CarrySwitchRunNormalize
