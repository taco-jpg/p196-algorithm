import P196.Boundaries.V3Junctions.RefillFibre.BufferedPair

/-! Sufficient repair of a damaged complementary-buffer prefix. One final
source coefficient fixes the actual inlet. A literal RIGHT V refill
then restores a complete buffer through the next odd original splice. -/
namespace V3SourceConnection.WeakRefill
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3ComplementBuffer.Even V3ComplementBuffer.Boundary V3RefillFibre.BufferedPair
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def weak (t : Nat) : List Nat := (buffer t).drop 2
def weakMiddle (t : Nat) (P : List Nat) : List Nat :=
  V3NeutralChannel.Recharge.leftPrefix t P ((weak t).headD 0)++weak (t+1)
def repairedPrefix (t : Nat) (P : List Nat) : List Nat :=
  leftOdd (t+1) (weakMiddle t P) 1++buffer (t+2)
def balancedPrefix (t : Nat) (P : List Nat) : List Nat :=
  advance t P++(defect (t+1) (lowCarry (t+1) (middle t P))).take 2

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

private theorem weak_bound (t : Nat) : ∀ v ∈ weak t, v≤18 := by
  intro v hv
  exact buffer_bound t v (List.mem_of_mem_drop hv)

private theorem weak_middle_bound (t : Nat) (P : List Nat) :
    ∀ v ∈ weakMiddle t P, v≤18 :=
  append_bound _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _) (weak_bound _)

private theorem weak_exit_finite : ∀ t : Fin 6, ∀ c : Fin 2,
    (norm 10 (weak t.val) c.val).2=1-rightCarry t.val := by decide +kernel

theorem weak_forces_exit (t : Nat) (P : List Nat) (hP : ∀ v ∈ P, v≤18) :
    lowCarry t (P++weak t)=1-rightCarry t := by
  have hc := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  have hw : weak (t%6)=weak t := by simp [weak,buffer,V]
  have hr : rightCarry (t%6)=rightCarry t := by simp [rightCarry]
  have h := weak_exit_finite ⟨t%6,Nat.mod_lt _ (by decide)⟩
    ⟨(norm 10 P (mwcU 10 (B t) (U t))).2,Nat.lt_succ_of_le hc⟩
  simpa only [lowCarry,norm_append,hw,hr] using h

private theorem finite_data : ∀ t : Fin 6, ∀ c : Fin 2, ∀ x : Fin 19, ∀ d : Fin 2,
    t.val%2=0 → tailAllowed t.val x.val d.val →
    x.val≠9 ∧
    (norm 10 (weak t.val) c.val).1 =
      [((weak t.val).headD 0+c.val)%10] ++ (norm 10 (weak t.val) c.val).1.tail ∧
    (norm 10 (weak t.val).reverse (1-x.val/10)).2=(weak t.val).headD 0/10 ∧
    List.zipWith (· + ·)
      ((norm 10 (weak t.val) c.val).1.tail ++
        [(18-x.val+(norm 10 (weak t.val) c.val).2)%10])
      (norm 10 (weak t.val).reverse (1-x.val/10)).1.reverse=weak (t.val+1) := by
  decide +kernel

private theorem actual_data (t c x d : Nat) (ht : t%2=0)
    (hc : c≤1) (hx : x≤18) (hd : d≤1) (ha : tailAllowed t x d) :
    x≠9 ∧
    (norm 10 (weak t) c).1 =
      [((weak t).headD 0+c)%10] ++ (norm 10 (weak t) c).1.tail ∧
    (norm 10 (weak t).reverse (1-x/10)).2=(weak t).headD 0/10 ∧
    List.zipWith (· + ·)
      ((norm 10 (weak t) c).1.tail ++ [(18-x+(norm 10 (weak t) c).2)%10])
      (norm 10 (weak t).reverse (1-x/10)).1.reverse=weak (t+1) := by
  have hm : (t%6+1)%6=(t+1)%6 := by omega
  have hw0 : weak (t%6)=weak t := by simp [weak,buffer,V]
  have hw1 : weak (t%6+1)=weak (t+1) := by simp only [weak,buffer,V,hm]
  have ha0 : tailAllowed (t%6) x d := by simpa only [tailAllowed,Nat.mod_mod] using ha
  have ht0 : (t%6)%2=0 := by omega
  have h := finite_data ⟨t%6,Nat.mod_lt _ (by decide)⟩ ⟨c,Nat.lt_succ_of_le hc⟩
    ⟨x,Nat.lt_succ_of_le hx⟩ ⟨d,Nat.lt_succ_of_le hd⟩ ht0 ha0
  simpa only [hw0,hw1] using h

/-- One source coefficient suffices to preserve the one-coefficient guard
at the even step. The entire earlier word is retained by `weakMiddle`. -/
theorem even_weak_transport (t x : Nat) (P S : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ S++[x], v≤18)
    (hport : capPort t (S++[x])=V (t+1)) :
    evenPrefix t (P++weak t) S x=weakMiddle t P := by
  have ho : ¬t%2=1 := by omega
  have hx := hR x (by simp)
  have hS : ∀ v ∈ S, v≤18 := by intro v hv; exact hR v (by simp [hv])
  have he : capIn t (S++[x])≤1 := by unfold capIn; omega
  have hcS := norm_carry_le_one 10 (by decide) S (capIn t (S++[x])) hS he
  have hp : evenRightPort t x (norm 10 S (capIn t (S++[x]))).2=V (t+1) := by
    simpa only [capPort,ho,if_false,List.reverse_append,List.reverse_cons,
      List.reverse_nil,List.nil_append,List.singleton_append,List.reverse_reverse] using hport
  have ha := (even_right_port t x (norm 10 S (capIn t (S++[x]))).2 ht hx hcS).mp hp
  have hc := norm_carry_le_one 10 (by decide) P _ hP (background_hyp t P hP).cU_le
  change lowCarry t P≤1 at hc
  have hD := actual_data t (lowCarry t P) x _ ht hc hx hcS ha
  have hdiv : (x+(norm 10 S (capIn t (S++[x]))).2)/10=x/10 := by omega
  have hf : exitLow t (S++[x])=x/10 := by
    simp only [exitLow,norm_append,norm_cons,norm_nil,hdiv]
  have hcarry : lowCarry t (P++weak t)=(norm 10 (weak t) (lowCarry t P)).2 := by
    simp only [lowCarry,norm_append]
  have hl :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        (norm 10 (weak t) (lowCarry t P)).1) ++
          [(18-x+(norm 10 (weak t) (lowCarry t P)).2)%10] =
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [((weak t).headD 0+lowCarry t P)%10]) ++
      ((norm 10 (weak t) (lowCarry t P)).1.tail ++
        [(18-x+(norm 10 (weak t) (lowCarry t P)).2)%10]) := by
    rw [hD.2.1]
    simp only [List.append_assoc,List.singleton_append,List.tail_cons,List.cons_append,List.nil_append]
  have hlen :
      ((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        [((weak t).headD 0+lowCarry t P)%10]).length =
      ((norm 10 (U t).reverse (norm 10 P.reverse ((weak t).headD 0/10)).2).1.headD 0 ::
        (norm 10 P.reverse ((weak t).headD 0/10)).1.reverse).length := by
    simp [norm_length,Nat.add_comm]
  unfold evenPrefix
  rw [hf,hcarry]
  simp only [List.reverse_append,norm_append,hD.2.2.1]
  change List.zipWith (· + ·)
      (((norm 10 P (mwcU 10 (B t) (U t))).1 ++
        (norm 10 (weak t) (lowCarry t P)).1) ++
          [(18-x+(norm 10 (weak t) (lowCarry t P)).2)%10])
      (((norm 10 (U t).reverse (norm 10 P.reverse ((weak t).headD 0/10)).2).1.headD 0 ::
        (norm 10 P.reverse ((weak t).headD 0/10)).1.reverse) ++
          (norm 10 (weak t).reverse (1-x/10)).1.reverse) = _
  rw [hl,List.zipWith_append hlen,hD.2.2.2]
  rfl

/-- A genuine RIGHT refill repairs the full buffer after the subsequent
odd step, even if every coefficient before the one-cell guard is arbitrary. -/
theorem odd_refill_repairs (t : Nat) (P R : List Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort (t+1) R=V (t+2)) :
    oddPrefix (t+1) (weakMiddle t P++buffer (t+1)) R=repairedPrefix t P := by
  have ho : (t+1)%2=1 := by omega
  have hr : rightCarry (t+1)=0 := by
    have hm : (t+1)%6=1 ∨ (t+1)%6=3 ∨ (t+1)%6=5 := by omega
    rcases hm with hm | hm | hm
    all_goals simp [rightCarry,hm]
  have hc : lowCarry (t+1) (weakMiddle t P)=1 := by
    unfold weakMiddle
    rw [weak_forces_exit _ _ (V3NeutralChannel.Recharge.leftPrefix_bounded _ _ _),hr]
  have h := (odd_buffer_exact_iff (t+1) (weakMiddle t P) R ho
    (weak_middle_bound t P) hR (by simpa only [Nat.add_assoc] using hport)).mpr hc
  simpa only [repairedPrefix,Nat.add_assoc] using h

/-- When the following odd zero trim absorbs the remaining full buffer
into the RIGHT cap, the outside prefix still has the one-cell weak guard.
Its changed coefficient is the actual computed middle-prefix carry. -/
theorem balanced_return_weak (t : Nat) (P R : List Nat)
    (ht : t%2=0) (hR : ∀ v ∈ R, v≤18)
    (hport : capPort (t+1) R=V (t+2)) :
    returnedPrefix t P=balancedPrefix t P++weak (t+2) := by
  have ho : (t+1)%2=1 := by omega
  have he : capIn (t+1) R≤1 := by unfold capIn; omega
  have hc := norm_carry_le_one 10 (by decide) R (capIn (t+1) R) hR he
  have hp : rightPort (t+1) (exitLow (t+1) R)=V ((t+1)+1) := by
    simpa only [capPort,ho,if_true,exitLow,Nat.add_assoc] using hport
  have hf := (odd_port_arithmetic (t+1) (exitLow (t+1) R) 0 ho hc (by decide)).2.mp hp
  have hm := V3NeutralChannel.Recharge.leftPrefix_bounded t P ((buffer t).headD 0)
  have h := odd_buffer_transport (t+1) (middle t P) R ho hm hR
    (by simpa only [Nat.add_assoc] using hport)
  simp only [oddPrefix,hf,Nat.sub_zero] at h
  change returnedPrefix t P=advance t P++defect (t+1) (lowCarry (t+1) (middle t P)) at h
  rw [h]
  have hd : (defect (t+1) (lowCarry (t+1) (middle t P))).drop 2=weak (t+2) := by
    simp only [defect,weak,List.drop_succ_cons,List.drop_tail,Nat.add_assoc]
  rw [balancedPrefix,← hd,List.append_assoc,List.take_append_drop]

/-- The two complete original raw splices. The extra V is physically in
the even computed cap; the odd LEFT port is the actual finite-prefix port.
This supplies a repair component, not a returning RIGHT source or orbit. -/
theorem weak_refill_pair (t q x : Nat) (P S R : List Nat)
    (ht : t%2=0) (hP : ∀ v ∈ P, v≤18) (hS : ∀ v ∈ S++[x], v≤18)
    (hR : ∀ v ∈ R, v≤18)
    (hport : capPort t (S++[x])=V (t+1))
    (hrefill : capNext t (S++[x])=R++V (t+1))
    (hportNext : capPort (t+1) R=V (t+2))
    (hleft : leftPort (t+1)
      (norm 10 (weakMiddle t P++buffer (t+1)).reverse (1-exitLow (t+1) R)).2=U (t+2)) :
    mwNextJ 10 (B t) (U t)
        (word ((P++weak t)++dual (S++[x])) (q+1) (S++[x])) (V t) (C t) =
      U (t+1) ++
        (word ((weakMiddle t P++buffer (t+1))++dual R) q R ++
          (V (t+1)++V (t+1))) ∧
    mwNextJ 10 (B (t+1)) (U (t+1))
        (word ((weakMiddle t P++buffer (t+1))++dual R) q R)
        (V (t+1)) (C (t+1)) =
      U (t+2) ++ (word (repairedPrefix t P++dual (capNext (t+1) R))
        q (capNext (t+1) R) ++ V (t+2)) := by
  have hPW := append_bound P (weak t) hP (weak_bound t)
  have he := even_raw_correlated t q (P++weak t) S x ht hPW hS
    (weak_forces_exit t P hP)
  rw [even_weak_transport t x P S ht hP hS hport,hrefill,hport] at he
  constructor
  · simpa only [word,dual,V3ComplementBuffer.Transport.flip,List.reverse_append,
      List.map_append,buffer,List.append_assoc] using he
  · have ho : (t+1)%2=1 := by omega
    have hp := append_bound _ _ (weak_middle_bound t P) (buffer_bound (t+1))
    have hc := buffer_forces_exit (t+1) (weakMiddle t P) (weak_middle_bound t P)
    have h := odd_raw_correlated (t+1) q (weakMiddle t P++buffer (t+1)) R
      ho hp hR hc
    rw [hleft,hportNext,odd_refill_repairs t P R ht hR hportNext] at h
    exact h

#print axioms weak_forces_exit
#print axioms even_weak_transport
#print axioms odd_refill_repairs
#print axioms balanced_return_weak
#print axioms weak_refill_pair
end V3SourceConnection.WeakRefill
