import P196.PaperAffineDynamics.Finite
import P196.PaperInterfaceDictionary.Enumeration
import P196.PeriodicCapReturn.Width
import P196.PeriodicCapReturn.Full684RetainedClock
import P196.PeriodicCapReturn.Full684QuadCertificate.AllPeriodCheckedCaps

/-! A complete infinite physical right-cap trajectory at a fixed spatial
cut has a genuine finite return between two equal complete cap words.
Only the prescribed bulk/frame clock is reduced modulo228.
The return is extracted from actual times228*a and228*b; no cap-row
periodicity, determinism, seed196 entry, or independently supplied carry
is assumed. The finite cover and pigeonhole theorem are imported unchanged.
This source is uncompiled. Its certificate corollaries retain all three
original full checkB equations and prove no numerical certificate equation. -/
namespace PeriodicCapReturn.RightInfiniteTrajectory
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
open Full684QuadCertificate
open Full684QuadCertificate.Cut2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Every original physical edge is required, with independently indexed
complete cap words and the actual reset-port frame at the fixed cut. -/
def InfiniteRightCaps (s : Nat) (R : Nat → List Nat) : Prop :=
  ∀ t : Nat, Accept (rightFrameAt t s)
    (word t s++R t) (word (t+1) s++R (t+1))

private theorem right_edge_width (s t : Nat) (R : Nat → List Nat)
    (h : InfiniteRightCaps s R) :
    (R t).length=(R (t+1)).length := by
  have hw := N76UniformCapAccounting.accepted_shape_width
    (rightFrameAt t s) (word t s++R t) (word (t+1) s++R (t+1))
    (Dynamics.right_shape (fun u=>tile u s) t) (h t)
  have h0 : (word t s).length=3 := rfl
  have h1 : (word (t+1) s).length=3 := rfl
  simp only [List.length_append,h0,h1] at hw
  exact Nat.add_left_cancel hw

/-- Fixed finite width is a consequence of the original acceptance laws. -/
theorem infinite_right_constant_width (s : Nat) (R : Nat → List Nat)
    (h : InfiniteRightCaps s R) (t : Nat) :
    (R t).length=(R 0).length := by
  induction t with
  | zero => rfl
  | succ t ih => exact (right_edge_width s t R h).symm.trans ih

/-- The original source-word bound applies to every actual cap row. -/
theorem infinite_right_bounded (s : Nat) (R : Nat → List Nat)
    (h : InfiniteRightCaps s R) (t : Nat) : bounded (R t) := by
  intro x hx
  exact (h t).1 x (List.mem_append_right (word t s) hx)

/-- Sample complete cap words at the actual228-step clock. The imported
bounded-word cover and finite_repeat give two ordered equal samples.
No successor-function or permutation premise is used. -/
theorem infinite_right_repeats_laps (s : Nat) (R : Nat → List Nat)
    (h : InfiniteRightCaps s R) :
    ∃ a b : Nat, a<b ∧
      b≤PaperInterfaceDictionary.coreCount (R 0).length ∧
      R (228*a)=R (228*b) := by
  classical
  let words := PaperInterfaceDictionary.boundedWords (R 0).length
  have hm (k : Nat) : R (228*k)∈words := by
    apply (PaperInterfaceDictionary.mem_boundedWords_iff _ _).mpr
    exact ⟨Nat.le_of_eq (infinite_right_constant_width s R h (228*k)),
      infinite_right_bounded s R h (228*k)⟩
  have hex (k : Nat) :
      ∃ i : Fin words.length, words.get i=R (228*k) :=
    List.mem_iff_get.mp (hm k)
  let index : Nat → Fin words.length := fun k=>Classical.choose (hex k)
  have hi (k : Nat) : words.get (index k)=R (228*k) :=
    Classical.choose_spec (hex k)
  obtain ⟨a,b,hab,hb,he⟩ := PaperAffineDynamics.finite_repeat words.length index
  refine ⟨a,b,hab,?_,?_⟩
  · simpa only [words,PaperInterfaceDictionary.boundedWords_length] using hb
  · exact (hi a).symm.trans
      ((congrArg (fun i : Fin words.length=>words.get i) he).trans (hi b))

private theorem word_lap_shift (a t s : Nat) :
    word (228*a+t) s=word t s := by
  have hm : (228*a+t)%228=t%228 := by omega
  calc
    word (228*a+t) s=word ((228*a+t)%228) s := (word_mod228 _ _).symm
    _=word (t%228) s := by rw [hm]
    _=word t s := word_mod228 _ _

private theorem right_frame_lap_shift (a t s : Nat) :
    rightFrameAt (228*a+t) s=rightFrameAt t s := by
  have hm : (228*a+t)%228=t%228 := by omega
  calc
    rightFrameAt (228*a+t) s=rightFrameAt ((228*a+t)%228) s :=
      (Full684RetainedClock.right_frame_mod228 _ _).symm
    _=rightFrameAt (t%228) s := by rw [hm]
    _=rightFrameAt t s := Full684RetainedClock.right_frame_mod228 _ _

/-- An equal pair of complete sampled words closes the actual segment.
The final edge is the original edge at time228*b-1, whose target is
identified with the original segment start using heq. -/
theorem right_caps_between_equal_laps (s : Nat) (R : Nat → List Nat)
    (h : InfiniteRightCaps s R) (a b : Nat) (hab : a<b)
    (heq : R (228*a)=R (228*b)) :
    RightCaps (228*(b-a)) (fun t=>tile t s) (fun t=>R (228*a+t)) := by
  intro t ht
  change Accept (rightFrameAt t s)
    (word t s++R (228*a+t))
    (word (t+1) s++R (228*a+((t+1)%(228*(b-a)))))
  have hedge : Accept (rightFrameAt t s)
      (word t s++R (228*a+t))
      (word (t+1) s++R (228*a+(t+1))) := by
    simpa only [Nat.add_assoc,word_lap_shift,right_frame_lap_shift]
      using h (228*a+t)
  by_cases hlast : t+1=228*(b-a)
  · have hend : 228*a+(t+1)=228*b := by omega
    have hrow :
        R (228*a+(t+1))=R (228*a+((t+1)%(228*(b-a)))) := by
      rw [hend,hlast,Nat.mod_self,Nat.add_zero]
      exact heq.symm
    rw [hrow] at hedge
    exact hedge
  · have hnext : t+1<228*(b-a) := by omega
    simpa only [Nat.mod_eq_of_lt hnext] using hedge

/-- The complete positive228-compatible return comes from an actual
segment of the supplied infinite trajectory, not an abstract graph path. -/
theorem return_of_infinite_right (s : Nat) (R : Nat → List Nat)
    (h : InfiniteRightCaps s R) :
    ∃ a b : Nat, a<b ∧
      b≤PaperInterfaceDictionary.coreCount (R 0).length ∧
      RightCaps (228*(b-a)) (fun t=>tile t s) (fun t=>R (228*a+t)) := by
  obtain ⟨a,b,hab,hb,he⟩ := infinite_right_repeats_laps s R h
  exact ⟨a,b,hab,hb,right_caps_between_equal_laps s R h a b hab he⟩

/-- Conditional all-period exclusion now rules out an infinite physical
trajectory at any fixed cut. The three complete checks and zero colors
remain explicit; no statement about the actual196 orbit is obtained. -/
theorem no_infinite_right_of_checked_zero_certificates
    (C : Fin 3 → Certificate)
    (hcheck : ∀ s : Fin 3, checkB (C s) s.val
      (rootsFromPairs (RightRootSixteen.rootPairs s.val))=true)
    (hzero : ∀ (s : Fin 3) t A l, (C s).label t A=some l → l.color=0) :
    ∀ (s : Fin 3) (R : Nat → List Nat), ¬InfiniteRightCaps s.val R := by
  intro s R h
  obtain ⟨a,b,hab,_,hcaps⟩ := return_of_infinite_right s.val R h
  exact AllPeriodCheckedCaps.no_right_caps_of_checked_zero_certificates
    C hcheck hzero (228*(b-a)) (by omega) (by omega) s
    (fun t=>R (228*a+t)) hcaps

/-- Sparse zero colors are supplied by the unchanged all-period consumer.
All three original full checkB equations are still required. -/
theorem no_infinite_right_of_checked_sparse_certificates
    (rows : Fin 3 → Nat → Array SparseEntry)
    (periods : Fin 3 → Array PeriodEntry)
    (hcheck : ∀ s : Fin 3, checkB (sparseCertificate (rows s) (periods s)) s.val
      (rootsFromPairs (RightRootSixteen.rootPairs s.val))=true) :
    ∀ (s : Fin 3) (R : Nat → List Nat), ¬InfiniteRightCaps s.val R := by
  intro s R h
  obtain ⟨a,b,hab,_,hcaps⟩ := return_of_infinite_right s.val R h
  exact AllPeriodCheckedCaps.no_right_caps_of_checked_sparse_certificates
    rows periods hcheck (228*(b-a)) (by omega) (by omega) s
    (fun t=>R (228*a+t)) hcaps

#print axioms infinite_right_constant_width
#print axioms infinite_right_bounded
#print axioms infinite_right_repeats_laps
#print axioms right_caps_between_equal_laps
#print axioms return_of_infinite_right
#print axioms no_infinite_right_of_checked_zero_certificates
#print axioms no_infinite_right_of_checked_sparse_certificates
end PeriodicCapReturn.RightInfiniteTrajectory
