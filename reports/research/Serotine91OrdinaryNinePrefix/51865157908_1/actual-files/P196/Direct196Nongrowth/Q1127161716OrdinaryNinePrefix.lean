import P196.Direct196Nongrowth.Q1127161716NineTailStep

/-! Transport the accepted ordinary ports across a supplied finite SAME-row nine interval. -/
namespace P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def OrdinaryNinePorts (q : Nat → Nat) (L i : Nat) : Prop :=
  let s := nextColumns q L
  let z := nextColumns s (L+1)
  q (i-1)=9 ∧ carry q i=1 ∧
  carry q (L-(i-1))=0 ∧ carry q (L-i)=0 ∧
  carry s i=0 ∧ carry s (L+1-i)=1 ∧
  carry z i=1 ∧ carry z (L+1-i)=0

def OrdinaryNineStepProfile (q : Nat → Nat) (L i : Nat) : Prop :=
  let s := nextColumns q L
  let z := nextColumns s (L+1)
  let w := nextColumns z (L+1)
  (q i=0 ∨ q i=1 ∨ q i=2 ∨ q i=4 ∨ q i=9) ∧
  (q i=2 → carry s (L+1-(i+1))=0 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=4 → carry s (L+1-(i+1))=1 ∧ carry z (L+1-(i+1))=0) ∧
  (q i=9 → carry q (L-(i+1))=0 ∧ carry s (L+1-(i+1))=1 ∧
    carry z (L+1-(i+1))=0 ∧ s i=9 ∧ z i=9 ∧ w i=9 ∧
    carry q (i+1)=1 ∧ carry s (i+1)=0 ∧ carry z (i+1)=1)

private theorem step_from_ports
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1≤i) (hi : i<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hports : OrdinaryNinePorts q L i)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) i≤9) :
    OrdinaryNineStepProfile q L i := by
  obtain ⟨hprev,hQL,hQBprev,hQB,hSL,hSB,hZL,hZB⟩ := hports
  exact Q1127161716NineTailStep.growth_two_nongrowths_nine_tail_step
    q L i hq hi0 hi hg hs0 hz0 hprev hQL hQBprev hQB hSL hSB hZL hZB hsmall

theorem ordinary_nine_prefix_boundary
    (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi0 : 1≤i)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : ∀ j, j<L+1 →
      nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) j≤9)
    (hstart : OrdinaryNinePorts q L i) :
    ∀ n, i+n<L → (∀ j, i≤j → j<i+n → q j=9) →
      OrdinaryNinePorts q L (i+n) ∧ OrdinaryNineStepProfile q L (i+n) := by
  intro n
  induction n with
  | zero =>
      intro hroom _hnine
      have hi : i<L := by simpa only [Nat.add_zero] using hroom
      have hStep := step_from_ports q L i hq hi0 hi hg hs0 hz0
        hstart (hsmall i (by omega))
      simpa only [Nat.add_zero] using And.intro hstart hStep
  | succ n ih =>
      intro hroom hnine
      have hprior := ih (by omega) (by
        intro j hji hj
        exact hnine j hji (by omega))
      have hHere : q (i+n)=9 := hnine (i+n) (by omega) (by omega)
      have hTail := hprior.2.2.2.2 hHere
      obtain ⟨hQBnext,hSBnext,hZBnext,_hSnine,_hZnine,_hWnine,
        hQLnext,hSLnext,hZLnext⟩ := hTail
      obtain ⟨_hprev,_hQL,_hQBprev,hQB,_hSL,_hSB,_hZL,_hZB⟩ := hprior.1
      have hPrevious : ((i+n)+1)-1=i+n := by omega
      have hNext : OrdinaryNinePorts q L ((i+n)+1) := by
        unfold OrdinaryNinePorts
        refine ⟨?_,hQLnext,?_,hQBnext,hSLnext,hSBnext,hZLnext,hZBnext⟩
        · simpa only [hPrevious] using hHere
        · simpa only [hPrevious] using hQB
      have hRoomNext : (i+n)+1<L := by omega
      have hStep := step_from_ports q L ((i+n)+1) hq (by omega) hRoomNext
        hg hs0 hz0 hNext (hsmall ((i+n)+1) (by omega))
      simpa only [Nat.add_succ] using And.intro hNext hStep

end P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix

#print axioms P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix.ordinary_nine_prefix_boundary
