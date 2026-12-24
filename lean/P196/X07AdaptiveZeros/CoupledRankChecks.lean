import P196.X07AdaptiveZeros.CoupledRankData
import P196.X07AdaptiveZeros.FrontFourModel
import P196.X07AdaptiveZeros.FrontTriplePotentialData
import P196.X07AdaptiveZeros.OuterTwoPotential

/-! Complete finite predicates for the retained coupled rank candidate.
No supplied graph edge list or SCC decomposition is trusted. The base checks
enumerate every old triple edge; local checks enumerate both independent
actual inlets and every retained outer-second/fourth-front coefficient. -/
namespace X07AdaptiveZeros.CoupledRank
open FrontFourCycle

def tripleNext (a p f t d u : Nat) : Nat × Nat × Nat × Nat :=
  let g := frontPairOuterCarry a d
  let w := frontTripleStep g p f t u
  (frontPairOuterNext a d,w.1,w.2.1,w.2.2)

def OldTight (a p f t d u : Nat) : Prop :=
  let g := frontPairOuterCarry a d
  let w := tripleNext a p f t d u
  3*frontPairErosion g p f ((t+u)/10)+
    frontTripleWidthPotential w.1 w.2.1 w.2.2.1 w.2.2.2=
      frontTripleWidthPotential a p f t+7*g

def BaseAt (a p f t : Nat) : Prop :=
  let i := rankIndex a p f t
  rankBase a p f t+rankCap i≤121 ∧
  (i=0 ∨ (i≤1761 ∧ memberState (i-1)=(a,p,f,t))) ∧
  ∀ d ∈ [0,1], ∀ u ∈ [0,1], OldTight a p f t d u →
    let w := tripleNext a p f t d u
    let j := rankIndex w.1 w.2.1 w.2.2.1 w.2.2.2
    (0<i ∧ rankGroup i=rankGroup j ∧
      rankBase w.1 w.2.1 w.2.2.1 w.2.2.2=rankBase a p f t) ∨
    rankBase w.1 w.2.1 w.2.2.1 w.2.2.2+rankCap j<rankBase a p f t

instance (a p f t : Nat) : Decidable (BaseAt a p f t) := by
  unfold BaseAt OldTight
  dsimp only
  infer_instance

def baseLineCheck (a p : Nat) : Bool :=
  (List.range 19).all (fun f =>
    (List.range 19).all (fun t => decide (BaseAt a p f t)))

theorem base_line_sound (a p : Nat) (h : baseLineCheck a p=true)
    (f t : Nat) (hf : f<19) (ht : t<19) : BaseAt a p f t := by
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h f (List.mem_range.mpr hf))
      t (List.mem_range.mpr ht))

def LocalAt (i b v : Nat) : Prop :=
  localRank (i+1) b v≤rankCap (i+1) ∧
  ∀ d ∈ [0,1], ∀ u ∈ [0,1],
    let s := memberState i
    let g := outerTwoCarry s.1 b d
    let z := outerTwoNext s.1 b d
    let w := frontFourStep g s.2.1 s.2.2.1 s.2.2.2 v u
    let j := rankIndex z.1 w.1 w.2.1 w.2.2.1
    OldTight s.1 s.2.1 s.2.2.1 s.2.2.2 ((b+d)/10) ((v+u)/10) →
    rankGroup (i+1)=rankGroup j →
    localRank j z.2 w.2.2.2<localRank (i+1) b v

instance (i b v : Nat) : Decidable (LocalAt i b v) := by
  unfold LocalAt OldTight
  dsimp only
  infer_instance

def localLineCheck (i : Nat) : Bool :=
  (List.range 19).all (fun b =>
    (List.range 19).all (fun v => decide (LocalAt i b v)))

theorem local_line_sound (i : Nat) (h : localLineCheck i=true)
    (b v : Nat) (hb : b<19) (hv : v<19) : LocalAt i b v := by
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp h b (List.mem_range.mpr hb))
      v (List.mem_range.mpr hv))

#print axioms base_line_sound
#print axioms local_line_sound
end X07AdaptiveZeros.CoupledRank
