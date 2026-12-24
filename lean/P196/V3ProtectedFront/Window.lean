import P196.MultiCounterJunction.NoGoRAA
import P196.P8UniversalPump.Iteration

/-! Physical rec0 windows with the actual full-source high carry.
Residues are measured from the 39-coefficient cap. No perpetual
protected regime or post-contact statement is asserted. -/
namespace V3ProtectedFront.Window
open Agent120.Neutral LatticeBand
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def outerPrefix (p : Fin 8) (q : Nat) (r : Fin 20) : List Nat :=
  P8UniversalPump.cap p ++
    (rp (P8UniversalPump.tile p) q ++ (P8UniversalPump.tile p).take r.val)

def lower (p : Fin 8) (r : Fin 20) : Nat :=
  (norm 10 ((P8UniversalPump.tile p).take r.val)
    (P8UniversalPump.lowCarry p)).2

def previous (p : Fin 8) (r : Fin 20) : Nat :=
  (P8UniversalPump.tile p).getD ((r.val+19)%20) 0

def sourceWord (N : Nat) : List Nat := pairs (digits 10 N)
def slice (P : List Nat) (pos len : Nat) : List Nat := (P.drop pos).take len

def actualHigh (N pos len : Nat) : Nat :=
  let S := sourceWord N
  let c := (norm 10 (S.take pos) 0).2
  let e := (norm 10 (slice S pos len) c).2
  (norm 10 ((S.drop (pos+len)).take (S.length-2*(pos+len))) e).2

theorem prefix_length (p : Fin 8) (q : Nat) (r : Fin 20) :
    (outerPrefix p q r).length=39+20*q+r.val := by
  have hb := (P8UniversalPump.phase_bounds p).1
  have hu := (P8UniversalPump.phase_bounds p).2.1
  simp only [outerPrefix,List.length_append,length_rp,List.length_take,hb,hu,
    Nat.min_eq_left (Nat.le_of_lt r.isLt)] <;> omega

theorem prefix_lower (p : Fin 8) (q : Nat) (r : Fin 20) :
    (norm 10 (outerPrefix p q r) 0).2=lower p r := by
  have hf := (P8UniversalPump.finite_phase_identities p).2.2.2.1
  have hcap : (norm 10 (P8UniversalPump.cap p) 0).2=
      P8UniversalPump.lowCarry p := rfl
  have hr : (norm 10 (rp (P8UniversalPump.tile p) q)
      (P8UniversalPump.lowCarry p)).2=P8UniversalPump.lowCarry p := by
    rw [norm_rp_fix hf]
  simp only [outerPrefix,lower,norm_append,hcap,hr]

private theorem previous_checked :
    (∀ p : Fin 8,
      (P8UniversalPump.cap p).getLast?=
        some ((P8UniversalPump.tile p).getD 19 0) ∧
      (P8UniversalPump.tile p).getLast?=
        some ((P8UniversalPump.tile p).getD 19 0)) ∧
    (∀ p : Fin 8,∀ r : Fin 20,
      (P8UniversalPump.cap p++(P8UniversalPump.tile p).take r.val).getLastD 0=
        previous p r) := by
  decide +kernel

theorem prefix_previous (p : Fin 8) (q : Nat) (r : Fin 20) :
    (outerPrefix p q r).getLastD 0=previous p r := by
  cases q with
  | zero =>
    simpa only [outerPrefix,rp,List.nil_append] using previous_checked.2 p r
  | succ q =>
    obtain ⟨hb,hu⟩ := previous_checked.1 p
    have hrep : (rp (P8UniversalPump.tile p) (q+1)).getLast?=
        some ((P8UniversalPump.tile p).getD 19 0) := by
      simp only [rp_succ',List.getLast?_append,hu,Option.some_or]
    have he : (outerPrefix p (q+1) r).getLast?=
        (P8UniversalPump.cap p++(P8UniversalPump.tile p).take r.val).getLast? := by
      simp only [outerPrefix,List.getLast?_append,hrep,hb]
      cases ((P8UniversalPump.tile p).take r.val).getLast? <;> rfl
    have he' := congrArg (fun x : Option Nat => x.getD 0) he
    have heD : (outerPrefix p (q+1) r).getLastD 0=
        (P8UniversalPump.cap p++(P8UniversalPump.tile p).take r.val).getLastD 0 := by
      simpa only [List.getLastD_eq_getLast?] using he'
    exact heD.trans (previous_checked.2 p r)

private theorem previous_of_take (S P : List Nat)
    (hp : 0<P.length) (htake : S.take P.length=P) :
    S.getD (P.length-1) 0=P.getLastD 0 := by
  have hi : P.length-1<P.length := by omega
  have h := congrArg (fun W : List Nat => W.getD (P.length-1) 0) htake
  have hh : S.getD (P.length-1) 0=P.getD (P.length-1) 0 := by
    simpa only [List.getD,List.getElem?_take,if_pos hi] using h
  rw [hh,List.getLastD_eq_getLast?,List.getLast?_eq_getElem?] <;> rfl

theorem actualHigh_le (N pos len : Nat) (hN : 0<N) :
    actualHigh N pos len≤1 := by
  let S := sourceWord N
  have hS : ∀ z ∈ S,z≤18 := by
    simpa only [Nat.reduceSub,Nat.reduceMul] using
      MultiCounterJunction.NoGo.pairs_bound 10 (digits 10 N)
        (MultiCounterJunction.NoGo.digits_canonical 10 N (by decide) hN).1
  have hp : ∀ z ∈ S.take pos,z≤18 := by
    intro z hz
    exact hS z (List.mem_of_mem_take hz)
  have hw : ∀ z ∈ slice S pos len,z≤18 := by
    intro z hz
    exact hS z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  have hm : ∀ z ∈ (S.drop (pos+len)).take (S.length-2*(pos+len)),z≤18 := by
    intro z hz
    exact hS z (List.mem_of_mem_drop (List.mem_of_mem_take hz))
  have hc := norm_carry_le_one 10 (by decide) (S.take pos) 0 hp (by decide)
  have he := norm_carry_le_one 10 (by decide) (slice S pos len) _ hw hc
  exact norm_carry_le_one 10 (by decide) _ _ hm he

/-- The protected prefix and fitting window are actual source hypotheses.
No invariant preserving them after exterior contact is assumed or supplied. -/
theorem ordinary_rooted_window (N : Nat) (p : Fin 8) (q : Nat) (r : Fin 20)
    (W : List Nat) (hN : 0<N)
    (hpre : (sourceWord N).take (outerPrefix p q r).length=outerPrefix p q r)
    (hwin : slice (sourceWord N) (outerPrefix p q r).length W.length=W)
    (hfit : (outerPrefix p q r).length+W.length≤(digits 10 N).length/2)
    (hclock : (norm 10 (sourceWord N) 0).2=1-p.val%2) :
    slice (sourceWord (step 10 N)) (outerPrefix p q r).length W.length=
      MultiCounterJunction.NoGo.combineWindow (decide (1-p.val%2=1))
        ((previous p r+
          (norm 10 W.reverse (actualHigh N (outerPrefix p q r).length W.length)).2)%10)
        (norm 10 W (lower p r)).1
        (norm 10 W.reverse (actualHigh N (outerPrefix p q r).length W.length)).1.reverse := by
  let pos := (outerPrefix p q r).length
  have hpos : 1≤pos := by dsimp only [pos]; rw [prefix_length]; omega
  have hlen : (sourceWord N).length=(digits 10 N).length :=
    MultiCounterJunction.NoGo.pairs_length _
  have hi : pos-1<(sourceWord N).length := by omega
  have hp : (sourceWord N)[pos-1]'hi=previous p r := by
    calc
      (sourceWord N)[pos-1]'hi=(sourceWord N).getD (pos-1) 0 :=
        (MultiCounterJunction.NoGo.getD_eq_getElem _ _ hi).symm
      _=(outerPrefix p q r).getLastD 0 :=
        previous_of_take _ _ (by omega) hpre
      _=previous p r := prefix_previous p q r
  have hl : (norm 10 ((sourceWord N).take pos) 0).2=lower p r := by
    rw [hpre]
    exact prefix_lower p q r
  have h := MultiCounterJunction.NoGo.local_window_step 10 N pos W.length
    (by decide) hN hpos hfit
  dsimp only at h
  change slice (sourceWord (step 10 N)) pos W.length=
    MultiCounterJunction.NoGo.combineWindow
      (decide ((norm 10 (sourceWord N) 0).2=1))
      (((sourceWord N)[pos-1]'hi+
        (norm 10 (slice (sourceWord N) pos W.length).reverse
          (actualHigh N pos W.length)).2)%10)
      (norm 10 (slice (sourceWord N) pos W.length)
        (norm 10 ((sourceWord N).take pos) 0).2).1
      (norm 10 (slice (sourceWord N) pos W.length).reverse
        (actualHigh N pos W.length)).1.reverse at h
  rw [hclock,hwin,hl,hp] at h
  exact h

/-- Positive raw iteration is an actual pairword. The one-step alignment
is explicit when applying the physical bridge to a V3 raw trajectory. -/
theorem raw_word_is_actual (P : List Nat) (n : Nat) :
    P8UniversalPump.wordIter (n+1) P=
      sourceWord (orbit 10 (val 10 P) n) := by
  rw [P8UniversalPump.orbit_wordIter] <;> rfl

#print axioms prefix_length
#print axioms prefix_lower
#print axioms prefix_previous
#print axioms actualHigh_le
#print axioms ordinary_rooted_window
#print axioms raw_word_is_actual
end V3ProtectedFront.Window
