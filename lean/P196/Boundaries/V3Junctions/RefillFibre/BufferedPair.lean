import P196.Boundaries.V3Junctions.ComplementBuffer.Boundary

/-! A genuine trailing V-tile in the computed RIGHT cap replenishes the
complementary LEFT buffer. The following odd step preserves a full buffer
for every bounded outside prefix, without prescribing that prefix's carry.
The actual original odd LEFT port remains an explicit hypothesis. -/
namespace V3RefillFibre.BufferedPair
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Even V3ComplementBuffer.Boundary
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def secondPrefix (t : Nat) (P : List Nat) : List Nat :=
  (middle t P++buffer (t+1))++buffer (t+1)

def returnedPrefix (t : Nat) (P : List Nat) : List Nat :=
  leftOdd (t+1) (middle t P++buffer (t+1)) 1

private theorem append_bound (X Y : List Nat)
    (hX : ∀ v ∈ X, v≤18) (hY : ∀ v ∈ Y, v≤18) :
    ∀ v ∈ X++Y, v≤18 := by
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact hX v hv
  · exact hY v hv

private theorem buffer_bound (t : Nat) : ∀ v ∈ buffer t, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem middle_bound (t : Nat) (P : List Nat) :
    ∀ v ∈ middle t P, v≤18 :=
  V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _

private theorem second_bound (t : Nat) (P : List Nat) :
    ∀ v ∈ secondPrefix t P, v≤18 :=
  append_bound _ _ (append_bound _ _ (middle_bound _ _) (buffer_bound _)) (buffer_bound _)

private theorem odd_right_zero (t : Nat) (ht : t%2=1) : rightCarry t=0 := by
  have hm : t%6=1 ∨ t%6=3 ∨ t%6=5 := by omega
  rcases hm with hm | hm | hm
  all_goals simp [rightCarry,hm]

/-- Exact regrouping of the newly produced RIGHT tile into one additional
LEFT buffer. The tile comes from a literal cap equation. -/
theorem even_refill_buffers (t x : Nat) (P S R : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ S++[x], v≤18)
    (hport : capPort t (S++[x])=V (t+1))
    (hrefill : capNext t (S++[x])=R++V (t+1)) :
    evenPrefix t (P++buffer t) S x++dual (capNext t (S++[x])) =
      secondPrefix t P++dual R := by
  rw [even_buffer_transport t x P S ht hP hR hport,hrefill]
  simp only [dual,V3ComplementBuffer.Transport.flip,List.reverse_append,List.map_append,secondPrefix,middle,
    buffer,List.append_assoc]

/-- The replenished buffer forces the required actual intermediate carry.
No additional carry condition is imposed on the earlier finite prefix. -/
theorem odd_refill_buffer (t : Nat) (P R : List Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort (t+1) R=V (t+2)) :
    oddPrefix (t+1) (secondPrefix t P) R =
      returnedPrefix t P++buffer (t+2) := by
  have ho : (t+1)%2=1 := by omega
  have hb := append_bound _ _ (middle_bound t P) (buffer_bound (t+1))
  have hc : lowCarry (t+1) (middle t P++buffer (t+1))=1 := by
    rw [buffer_forces_exit (t+1) (middle t P) (middle_bound t P),odd_right_zero _ ho]
  have he := (odd_buffer_exact_iff (t+1) (middle t P++buffer (t+1)) R
    ho hb hR (by simpa only [Nat.add_assoc] using hport)).mpr hc
  simpa only [secondPrefix,returnedPrefix,Nat.add_assoc] using he

/-- Complete original even raw splice with trim two at the RIGHT side.
The produced tile is retained explicitly as a second V in the output. -/
theorem even_refill_splice (t q x : Nat) (P S R : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ S++[x], v≤18)
    (hport : capPort t (S++[x])=V (t+1))
    (hrefill : capNext t (S++[x])=R++V (t+1)) :
    mwNextJ 10 (B t) (U t)
        (word ((P++buffer t)++dual (S++[x])) (q+1) (S++[x])) (V t) (C t) =
      U (t+1) ++
        (word (secondPrefix t P++dual R) q R ++ (V (t+1)++V (t+1))) := by
  have hPB := append_bound P (buffer t) hP (buffer_bound t)
  have h := even_raw_correlated t q (P++buffer t) S x ht hPB hR
    (buffer_forces_exit t P hP)
  rw [even_refill_buffers t x P S R ht hP hR hport hrefill,hrefill,hport] at h
  simpa only [word,List.append_assoc] using h

/-- Complete following odd original splice. The arbitrary outside prefix
has no assumed low carry; its actual original LEFT-port equation is still
required, as are the actual RIGHT port 和 the cap bounds. -/
theorem odd_refill_splice (t q : Nat) (P R : List Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort (t+1) R=V (t+2))
    (hleft : leftPort (t+1)
      (norm 10 (secondPrefix t P).reverse (1-exitLow (t+1) R)).2=U (t+2)) :
    mwNextJ 10 (B (t+1)) (U (t+1))
        (word (secondPrefix t P++dual R) q R) (V (t+1)) (C (t+1)) =
      U (t+2) ++
        (word ((returnedPrefix t P++buffer (t+2))++dual (capNext (t+1) R))
          q (capNext (t+1) R) ++ V (t+2)) := by
  have ho : (t+1)%2=1 := by omega
  have hb := append_bound _ _ (middle_bound t P) (buffer_bound (t+1))
  have hc : lowCarry (t+1) (secondPrefix t P)=1-rightCarry (t+1) :=
    buffer_forces_exit (t+1) _ hb
  have h := odd_raw_correlated (t+1) q (secondPrefix t P) R ho
    (second_bound t P) hR hc
  rw [hleft,hport,odd_refill_buffer t P R ht hR hport] at h
  exact h

#print axioms even_refill_buffers
#print axioms odd_refill_buffer
#print axioms even_refill_splice
#print axioms odd_refill_splice
end V3RefillFibre.BufferedPair
