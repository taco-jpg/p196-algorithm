import GrowthGenericQuotient
namespace Fusion196.GrowthSymbolTwelve
open DecimalDigits FoldedDecimal NormalizationBridge
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- The twelve signed growth-port symbols. The two off-diagonal symbols
are exactly the two genuinely opposite raw-nine outgoing carry pairs. -/
def lo (q : Nat → Nat) (i : Nat) : Nat := carry q (i+1)
def hi (q : Nat → Nat) (L i : Nat) : Nat := carry q (L-i)
def u (q : Nat → Nat) (L i : Nat) : Int :=
  (q i : Int) - 10 * (lo q i : Int) + (hi q L i : Int)
def v (q : Nat → Nat) (L i : Nat) : Int :=
  (q i : Int) - 10 * (hi q L i : Int) + (lo q i : Int)

theorem alphabet (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hI : i<L) :
    (u q L i=v q L i ∧ 0≤u q L i ∧ u q L i≤9) ∨
    (q i=9 ∧ u q L i= -1 ∧ v q L i=10) ∨
    (q i=9 ∧ u q L i=10 ∧ v q L i= -1) := by
  let j:=L-1-i
  have hj:j<L:=by dsimp [j];omega
  have hs:=ha.2.2.2.1 i hI
  change q i=q j at hs
  have hq:=ha.2.2.1 i hI
  have h0:=carry_bounded q L ha.2.2.1 i (by omega)
  have h1:=carry_bounded q L ha.2.2.1 j (by omega)
  have h2:=carry_bounded q L ha.2.2.1 (i+1) (by omega)
  have h3:=carry_bounded q L ha.2.2.1 (j+1) (by omega)
  have hc0:carry q (i+1)=(q i+carry q i)/10:=rfl
  have hc1:carry q (j+1)=(q j+carry q j)/10:=rfl
  have he:L-i=j+1:=by dsimp [j];omega
  unfold u v lo hi
  rw [he]
  omega

theorem growth_interior (q : Nat → Nat) (L i : Nat)
    (ha : Admissible L q) (hg : carry q L=1)
    (h0 : 0<i) (hI : i<L) :
    (nextColumns q L i : Int)=u q L i+v q L (i-1) := by
  have he:=folded_emission_overflow q L i hI hg
  have hj:L-i<L:=by omega
  rw [extended,if_pos hj,output] at he
  have hs:=ha.2.2.2.1 (i-1) (by omega)
  rw [show L-1-(i-1)=L-i by omega] at hs
  rw [←hs] at he
  have a:=Nat.mod_add_div (q i+carry q i) 10
  have b:=Nat.mod_add_div (q (i-1)+carry q (L-i)) 10
  have hC0:carry q (i+1)=(q i+carry q i)/10:=rfl
  have hC1:carry q (L-i+1)=(q (L-i)+carry q (L-i))/10:=rfl
  rw [←hs] at hC1
  unfold u v lo hi
  rw [show i-1+1=i by omega,show L-(i-1)=L-i+1 by omega]
  omega

theorem growth_head (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L=1) :
    (nextColumns q L 0 : Int)=u q L 0 := by
  have he:=folded_emission_overflow q L 0 ha.1 hg
  rw [Nat.sub_zero,extended,if_neg (Nat.lt_irrefl L),hg] at he
  simp only [carry,Nat.add_zero] at he
  unfold u lo hi
  simp only [Nat.zero_add, Nat.sub_zero,carry, Nat.add_zero,hg]
  omega

/-- Even old width: the real newborn odd center is twice the last
symbol's right component. There is no virtual center padding. -/
theorem growth_even_center (q : Nat → Nat) (m : Nat) (hm : 0<m)
    (ha : Admissible (2*m) q) (hg : carry q (2*m)=1) :
    (nextColumns q (2*m) m : Int)=2*v q (2*m) (m-1) := by
  have he:=growth_interior q (2*m) m ha hg hm (by omega)
  have hs:=ha.2.2.2.1 m (by omega)
  rw [show 2*m-1-m=m-1 by omega] at hs
  have hsym:u q (2*m) m=v q (2*m) (m-1):=by
    unfold u v lo hi
    rw [show 2*m-m=m by omega,show 2*m-(m-1)=m+1 by omega,
      show m-1+1=m by omega,hs]
  rw [hsym] at he
  omega

/-- Odd old width: the old real center is diagonal, and the newborn
ordinary pair is its reduced digit plus the last symbol's right part. -/
theorem growth_odd_center (q : Nat → Nat) (m : Nat) (hm : 0<m)
    (ha : Admissible (2*m+1) q) (hg : carry q (2*m+1)=1) :
    u q (2*m+1) m=v q (2*m+1) m ∧
    (nextColumns q (2*m+1) m : Int)=u q (2*m+1) m+v q (2*m+1) (m-1) := by
  refine ⟨?_,growth_interior q (2*m+1) m ha hg hm (by omega)⟩
  unfold u v lo hi
  rw [show 2*m+1-m=m+1 by omega]

/-- Reconstruct a symmetric raw growth-image row from an arbitrary
symbol tape. It can seed genuine arithmetic without reconstructing
the earlier raw carry aliases. -/
def reconstruct (m : Nat) (odd : Bool) (U V : Nat→Int) (rc : Int) : Nat→Nat :=
  fun i =>
    let j:=min i (2*m+(if odd then 1 else 0)-i)
    if j=0 then (U 0).toNat
    else if j<m then (U j+V (j-1)).toNat
    else (if odd then rc+V (m-1) else 2*V (m-1)).toNat

def reconstructedWidth (m : Nat) (odd : Bool) : Nat :=
  2*m+1+(if odd then 1 else 0)

theorem reconstructed_admissible (m : Nat) (odd : Bool)
    (U V : Nat→Int) (rc : Int) (hm : 0<m)
    (hh : 0<U 0 ∧ U 0≤18)
    (hI : ∀ j, 0<j → j<m → 0≤U j+V (j-1) ∧ U j+V (j-1)≤18)
    (hT : if odd then 0≤rc+V (m-1) ∧ rc+V (m-1)≤18
          else 0≤V (m-1) ∧ V (m-1)≤9) :
    Admissible (reconstructedWidth m odd) (reconstruct m odd U V rc) := by
  cases odd with
  | false =>
    have ht:0≤V (m-1) ∧ V (m-1)≤9:=by simpa using hT
    change Admissible (2*m+1) (reconstruct m false U V rc)
    refine ⟨by omega,?_,?_,?_,?_⟩
    · simp [reconstruct]
      omega
    · intro i hi
      let j:=min i (2*m-i)
      have hj:j≤m:=by dsimp [j];omega
      change (if j=0 then (U 0).toNat else if j<m then (U j+V (j-1)).toNat
        else (2*V (m-1)).toNat)≤18
      by_cases h0:j=0
      · simp [h0];omega
      · by_cases hJ:j<m
        · have h:=hI j (by omega) hJ
          simp [h0,hJ];omega
        · simp [h0,hJ];omega
    · intro i hi
      have h:2*m+1-1-i=2*m-i:=by omega
      rw [h]
      unfold reconstruct
      simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [show 2*m-(2*m-i)=i by omega,Nat.min_comm i (2*m-i)]
    · intro i hi he
      have h:i=m:=by omega
      subst i
      have h0:m≠0:=by omega
      change (if min m (2*m-m)=0 then (U 0).toNat
        else if min m (2*m-m)<m then (U (min m (2*m-m))+V (min m (2*m-m)-1)).toNat
        else (2*V (m-1)).toNat)%2=0
      rw [show 2*m-m=m by omega,Nat.min_self]
      simp [h0]
      omega
  | true =>
    have ht:0≤rc+V (m-1) ∧ rc+V (m-1)≤18:=by simpa using hT
    change Admissible (2*m+2) (reconstruct m true U V rc)
    refine ⟨by omega,?_,?_,?_,?_⟩
    · simp [reconstruct]
      omega
    · intro i hi
      let j:=min i (2*m+1-i)
      have hj:j≤m:=by dsimp [j];omega
      change (if j=0 then (U 0).toNat else if j<m then (U j+V (j-1)).toNat
        else (rc+V (m-1)).toNat)≤18
      by_cases h0:j=0
      · simp [h0];omega
      · by_cases hJ:j<m
        · have h:=hI j (by omega) hJ
          simp [h0,hJ];omega
        · simp [h0,hJ];omega
    · intro i hi
      have h:2*m+2-1-i=2*m+1-i:=by omega
      rw [h]
      unfold reconstruct
      simp only [if_true]
      rw [show 2*m+1-(2*m+1-i)=i by omega,Nat.min_comm i (2*m+1-i)]
    · intro i hi he
      omega

/-- Reconstructed full row agrees with every real output column, not only
with the halfword's formal interior. -/
theorem reconstruct_growth_even (q : Nat→Nat) (m : Nat) (hm : 0<m)
    (ha : Admissible (2*m) q) (hg : carry q (2*m)=1) :
    ∀ i, i<2*m+1 →
    reconstruct m false (u q (2*m)) (v q (2*m)) 0 i =
      nextColumns q (2*m) i := by
  intro i hI
  let j:=min i (2*m-i)
  have hj:j≤m:=by dsimp [j];omega
  have hn:=admissible_next q (2*m) ha
  simp only [nextWidth,hg,Nat.one_ne_zero,if_false] at hn
  have he:nextColumns q (2*m) i=nextColumns q (2*m) j:=by
    by_cases h:i≤2*m-i
    · dsimp [j]
      rw [Nat.min_eq_left h]
    · dsimp [j]
      rw [Nat.min_eq_right (by omega)]
      have hs:=hn.2.2.2.1 i hI
      rwa [show 2*m+1-1-i=2*m-i by omega] at hs
  rw [he]
  change (if j=0 then (u q (2*m) 0).toNat
    else if j<m then (u q (2*m) j+v q (2*m) (j-1)).toNat
    else (2*v q (2*m) (m-1)).toNat) = nextColumns q (2*m) j
  by_cases h0:j=0
  · rw [h0]
    simp only [if_pos rfl]
    have h:=congrArg Int.toNat (growth_head q (2*m) ha hg)
    simpa using h.symm
  · by_cases hJ:j<m
    · simp only [if_neg h0,if_pos hJ]
      have h:=congrArg Int.toNat (growth_interior q (2*m) j ha hg (by omega) (by omega))
      simpa using h.symm
    · have h:j=m:=by omega
      simp only [if_neg h0,if_neg hJ,h,if_neg (by omega : m≠0),Nat.lt_irrefl]
      have hC:=congrArg Int.toNat (growth_even_center q m hm ha hg)
      simpa using hC.symm

theorem reconstruct_growth_odd (q : Nat→Nat) (m : Nat) (hm : 0<m)
    (ha : Admissible (2*m+1) q) (hg : carry q (2*m+1)=1) :
    ∀ i, i<2*m+2 →
    reconstruct m true (u q (2*m+1)) (v q (2*m+1)) (u q (2*m+1) m) i =
      nextColumns q (2*m+1) i := by
  intro i hI
  let j:=min i (2*m+1-i)
  have hj:j≤m:=by dsimp [j];omega
  have hn:=admissible_next q (2*m+1) ha
  simp only [nextWidth,hg,Nat.one_ne_zero,if_false] at hn
  have he:nextColumns q (2*m+1) i=nextColumns q (2*m+1) j:=by
    by_cases h:i≤2*m+1-i
    · dsimp [j]
      rw [Nat.min_eq_left h]
    · dsimp [j]
      rw [Nat.min_eq_right (by omega)]
      have hs:=hn.2.2.2.1 i hI
      rwa [show 2*m+1+1-1-i=2*m+1-i by omega] at hs
  rw [he]
  change (if j=0 then (u q (2*m+1) 0).toNat
    else if j<m then (u q (2*m+1) j+v q (2*m+1) (j-1)).toNat
    else (u q (2*m+1) m+v q (2*m+1) (m-1)).toNat) = nextColumns q (2*m+1) j
  by_cases h0:j=0
  · rw [h0]
    simp only [if_pos rfl]
    have h:=congrArg Int.toNat (growth_head q (2*m+1) ha hg)
    simpa using h.symm
  · by_cases hJ:j<m
    · simp only [if_neg h0,if_pos hJ]
      have h:=congrArg Int.toNat (growth_interior q (2*m+1) j ha hg (by omega) (by omega))
      simpa using h.symm
    · have h:j=m:=by omega
      simp only [if_neg h0,if_neg hJ,h,if_neg (by omega : m≠0),Nat.lt_irrefl]
      have hC:=congrArg Int.toNat (growth_odd_center q m hm ha hg).2
      simpa using hC.symm

theorem head_eight_flat_safe (q : Nat→Nat) (L : Nat)
    (ha : Admissible L q) (hL : 1<L) (h0:q 0=8) (h1:10≤q 1) :
    carry q L=0 ∧ ¬ BadWord L q := by
  have hs:=ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero,h0] at hs
  have hb:=carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hc:carry q L=(q (L-1)+carry q (L-1))/10:=by
    rw [← show L-1+1=L by omega]
    rfl
  constructor
  · omega
  · rintro (h | h)
    · have :=h 1 hL
      omega
    · omega

theorem head_seventeen_growth_safe (q : Nat→Nat) (L : Nat)
    (ha : Admissible L q) (h0:q 0=17) :
    carry q L=1 ∧ ¬ BadWord L q := by
  have hs:=ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero,h0] at hs
  have hb:=carry_bounded q L ha.2.2.1 (L-1) (by omega)
  have hL := ha.1
  have hc:carry q L=(q (L-1)+carry q (L-1))/10:=by
    rw [← show L-1+1=L by omega]
    rfl
  constructor
  · omega
  · rintro (h | h)
    · have :=h 0 ha.1
      omega
    · omega

#print axioms alphabet
#print axioms growth_interior
#print axioms growth_head
#print axioms growth_even_center
#print axioms growth_odd_center
#print axioms reconstructed_admissible
#print axioms reconstruct_growth_even
#print axioms reconstruct_growth_odd
#print axioms head_eight_flat_safe
#print axioms head_seventeen_growth_safe
end Fusion196.GrowthSymbolTwelve
