import OriginalProtectiveGapReject
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2500
set_option maxHeartbeats 5000000

/-- Exact flat-mode four-state carry phase:
    (0,0)→0, (0,1)→1, (1,1)→2, (1,0)→3. -/
def flatNinePhase (s : State) : Nat :=
  if s.low=0 then s.high else if s.high=1 then 2 else 3

def flatNineLetter (phase : Nat) : Nat :=
  if phase=0 ∨ phase=3 then 4 else 14

def nineCountCharge (q : Nat) : Int :=
  if q=14 then 1 else if q=4 then -1 else 0

def flatNinePotential (s : State) : Int := (s.low : Int)-(s.high : Int)

theorem originalTransition_low_bit {s t : State} {q : Nat}
    (he : Transition s q t) (hs : s.low≤1) : t.low≤1 := by
  rw [he.2.2.2.2]
  change (q+s.low)/10≤1
  have hq := he.1
  omega

theorem originalTransition_overflow_eq {s t : State} {q : Nat}
    (he : Transition s q t) : t.overflow=s.overflow := by
  rw [he.2.2.2.2]
  rfl

/-- Direct exact six-arc classification of original flat 9 emission.
    Nine itself is a self-loop exclusively in opposite-carry
    phases 1 and 3. Every non9 letter advances one phase modulo
    four and is the prescribed 4,14,14,4 cycle letter. The signed
    14-vs-4 count telescopes exactly, not only modulo an integer. -/
theorem original_flat_nine_arc {s t : State} {q : Nat}
    (he : Transition s q t) (hflat : s.overflow=0)
    (hl : s.low≤1) (hh : s.high≤1) (ho : emit s q t.high=9) :
    ((q=9 ∧ (flatNinePhase s=1∨flatNinePhase s=3) ∧ flatNinePhase t=flatNinePhase s) ∨
      (q=flatNineLetter (flatNinePhase s) ∧ q≠9 ∧
        flatNinePhase t=(flatNinePhase s+1)%4)) ∧
      nineCountCharge q=flatNinePotential t-flatNinePotential s := by
  have hq := he.1
  have hb := he.2.2.1
  have hback := he.2.2.2.1
  have hforward : t.low=(q+s.low)/10 := by rw [he.2.2.2.2]; rfl
  have hl' : s.low=0∨s.low=1 := by omega
  have hh' : s.high=0∨s.high=1 := by omega
  have hb' : t.high=0∨t.high=1 := by omega
  rcases hl' with hL|hL <;> rcases hh' with hH|hH <;> rcases hb' with hB|hB
  all_goals
    simp [emit,hflat,hL,hB] at ho
    rw [hB,hH] at hback
    rw [hL] at hforward
    simp [flatNinePhase,flatNineLetter,nineCountCharge,flatNinePotential,hL,hH,hB,hforward] <;> omega

/-- Exact non9 subsequence for a neutral flat output segment. The
    9 loops may be arbitrarily long at phases 1/3; deleting 9s
    leaves this fixed repeated four-letter phase cycle. -/
def flatNineNonNeutral (xs : List Nat) : List Nat := xs.filter (fun q => q != 9)
def flatNineCycleFrom (phase : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => flatNineLetter phase::flatNineCycleFrom ((phase+1)%4) n

def flatNineCharge (xs : List Nat) : Int := (xs.map nineCountCharge).sum

theorem flatNineCharge_counts (xs : List Nat) :
    flatNineCharge xs=(xs.count 14 : Int)-(xs.count 4 : Int) := by
  induction xs with
  | nil => simp [flatNineCharge]
  | cons q xs ih =>
    change nineCountCharge q+flatNineCharge xs=(((q::xs).count 14 : Nat) : Int)-
      (((q::xs).count 4 : Nat) : Int)
    rw [ih]
    by_cases h14 : q=14
    · subst q
      simp [nineCountCharge]
      omega
    · by_cases h4 : q=4
      · subst q
        simp [nineCountCharge]
        omega
      · simp [nineCountCharge,h14,h4]

/-- Arbitrary-length exact flat neutral-window source classification
    including both literal sequence of non9 coefficients and
    signed count conservation from the true starting/end carry
    ports. No bounded run length, numeric experiment or artificial
    independent boundary carry appears. -/
theorem original_flat_nine_segment {s e : State} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e xs ys) (hflat : s.overflow=0)
    (hl : s.low≤1) (hh : s.high≤1) (hys : ∀ y∈ys,y=9) :
    e.overflow=0 ∧ e.low≤1 ∧ e.high≤1 ∧
    flatNineNonNeutral xs=flatNineCycleFrom (flatNinePhase s) (flatNineNonNeutral xs).length ∧
    (xs.count 14 : Int)-(xs.count 4 : Int)=flatNinePotential e-flatNinePotential s := by
  induction h with
  | stop s =>
    exact ⟨hflat,hl,hh,rfl,by simp⟩
  | @more s t e q xs ys he ht ih =>
    have hfl := (originalTransition_overflow_eq he).trans hflat
    have htl := originalTransition_low_bit he hl
    have hth := he.2.2.1
    have ho := hys (emit s q t.high) (by simp)
    have htail : ∀ y∈ys, y=9 := fun y hy => hys y (by simp [hy])
    obtain ⟨hef,hel,heh,hcy,hcharge⟩ := ih hfl htl hth htail
    obtain ⟨harc,hqcharge⟩ := original_flat_nine_arc he hflat hl hh ho
    refine ⟨hef,hel,heh,?_,?_⟩
    · rcases harc with ⟨hq,_,hphase⟩|⟨hq,hne,hphase⟩
      · subst q
        have hf : flatNineNonNeutral (9::xs)=flatNineNonNeutral xs := by simp [flatNineNonNeutral]
        rw [hf]
        simpa only [hphase] using hcy
      · have hf : flatNineNonNeutral (q::xs)=q::flatNineNonNeutral xs := by
          simp [flatNineNonNeutral,hne]
        rw [hf,List.length_cons,flatNineCycleFrom,←hphase,←hq]
        exact congrArg (List.cons q) hcy
    · rw [←flatNineCharge_counts,show flatNineCharge (q::xs)=nineCountCharge q+flatNineCharge xs from rfl,
        flatNineCharge_counts,hqcharge,hcharge]
      omega

/-- Every arbitrary-width flat neutral output segment balances
    the exact 4 and 14 input occurrences up to a two-unit carry
    boundary discrepancy, uniformly over every possible length. -/
theorem original_flat_nine_count_bound {s e : State} {xs ys : List Nat}
    (h : LiteralCarryPrefix s e xs ys) (hflat : s.overflow=0)
    (hl : s.low≤1) (hh : s.high≤1) (hys : ∀ y∈ys,y=9) :
    -2≤(xs.count 14 : Int)-(xs.count 4 : Int) ∧
    (xs.count 14 : Int)-(xs.count 4 : Int)≤2 := by
  obtain ⟨_,hel,heh,_,hcharge⟩ := original_flat_nine_segment h hflat hl hh hys
  rw [hcharge]
  unfold flatNinePotential
  omega

#print axioms flatNinePhase
#print axioms flatNineLetter
#print axioms nineCountCharge
#print axioms flatNinePotential
#print axioms originalTransition_low_bit
#print axioms originalTransition_overflow_eq
#print axioms original_flat_nine_arc
#print axioms flatNineNonNeutral
#print axioms flatNineCycleFrom
#print axioms flatNineCharge
#print axioms flatNineCharge_counts
#print axioms original_flat_nine_segment
#print axioms original_flat_nine_count_bound
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
