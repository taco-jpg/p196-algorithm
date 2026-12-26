import P196.Boundaries.V3Junctions.RefillSources.Terminal13

/-! An exact preceding-phase compatibility check for the nine-refill source.
All cap transforms use the actual opposed inlet. The statements do not
assert that an arbitrary full junction preserves this channel format. -/
namespace V3RefillSources
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem even_cap_whole (t : Nat) (R : List Nat) (ht : t%2=0) :
    capNext t R=List.zipWith (· + ·) (norm 10 R (capIn t R)).1
      (9*(1-highCarry t R)::(norm 10 R.reverse (rightCarry t)).1.reverse) := by
  have ho : ¬t%2=1 := by omega
  cases hrev : R.reverse with
  | nil =>
    have hR : R=[] := by simpa using congrArg List.reverse hrev
    subst R
    simp [capNext,ho]
  | cons x S =>
    have hR : R=S.reverse++[x] := by simpa using congrArg List.reverse hrev
    rw [hR]
    have hlen : (norm 10 (S.reverse++[x]) (capIn t (S.reverse++[x]))).1.length=
        (9*(1-highCarry t (S.reverse++[x]))::
          (norm 10 S ((x+rightCarry t)/10)).1.reverse).length := by
      simp [norm_length,Nat.add_comm]
    have hz := List.zipWith_append (f := fun a b : Nat => a+b)
      (l₁' := []) (l₂' := [(x+rightCarry t)%10]) hlen
    simpa [capNext,ho,capEven,norm_cons,List.append_assoc] using hz.symm

private theorem second_zero (y p : Nat) (hy : y≤18) (hp : p≤1)
    (h : (y+1)%10+(10+p)%10=0) : y=9 ∧ p=0 := by omega

private theorem carry9zero (q : Nat) (h : (9+q)/10=0) : q=0 := by omega

private theorem third_four (z c : Nat) (hc : c≤1)
    (hq : (z+c)/10=0) (h : (z+1)%10+9=14) : z=4 := by omega

private theorem fourth_conflict (l c : Nat) (hc : c≤1)
    (h : l+(4+c)%10=1) : False := by omega

private theorem prefix_arithmetic (x y z c d e l r : Nat)
    (hx : x≤18) (hy : y≤18) (hz : z≤18) (hc : c≤1) (hd : d≤1)
    (hactual : d=(x+(y+(z+c)/10)/10)/10) (he : e=1-d) (hr : r≤3)
    (h0 : (x+e)%10+9*(1-d)=r)
    (h1 : (y+(x+e)/10)%10+(x+(y+(z+c)/10)/10)%10=0)
    (h2 : (z+(y+(x+e)/10)/10)%10+(y+(z+c)/10)%10=14)
    (h3 : l+(z+c)%10=1) : False := by
  have hd1 : d=1 := by omega
  have he0 : e=0 := by omega
  subst d
  subst e
  have hcZ : (z+c)/10≤1 := by omega
  have hcY : (y+(z+c)/10)/10≤1 := by omega
  have hx10 : x=10 := by omega
  subst x
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero] at h1 h2
  have hs := second_zero y ((y+(z+c)/10)/10) hy hcY h1
  have hy9 : y=9 := hs.1
  have hzero : (9+(z+c)/10)/10=0 := by simpa only [hy9] using hs.2
  have hq : (z+c)/10=0 := carry9zero _ hzero
  subst y
  simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.add_zero,hq,Nat.reduceMod] at h2
  have hz4 : z=4 := third_four z c hc hq h2
  subst z
  exact fourth_conflict l c hc h3

/-- An even opposed-cap successor of any bounded finite source cannot begin
with this exact four-coefficient prefix. Both actual exit carries are kept. -/
theorem even_cap_no_refill_prefix (t r : Nat) (R T : List Nat)
    (ht : t%2=0) (hr : r≤3) (hR : ∀ v ∈ R, v≤18) :
    capNext t R≠r::0::14::1::T := by
  intro hnext
  have hlen : 4≤R.length := by
    have h := congrArg List.length hnext
    rw [even_cap_whole t R ht] at h
    simp only [List.length_zipWith,norm_length,List.length_cons,List.length_reverse] at h
    have hmin : min R.length (R.length+1)=R.length := Nat.min_eq_left (by omega)
    rw [hmin] at h
    omega
  rcases R with _ | ⟨x,R⟩
  · simp at hlen
  rcases R with _ | ⟨y,R⟩
  · simp at hlen
  rcases R with _ | ⟨z,R⟩
  · simp at hlen
  rcases R with _ | ⟨w,R⟩
  · simp at hlen
  have hx := hR x (by simp)
  have hy := hR y (by simp)
  have hz := hR z (by simp)
  have htail : ∀ v ∈ w::R, v≤18 := by
    intro v hv
    exact hR v (by simp [hv])
  let c := (norm 10 (w::R).reverse (rightCarry t)).2
  let d := highCarry t (x::y::z::w::R)
  let e := capIn t (x::y::z::w::R)
  have hc : c≤1 := norm_carry_le_one 10 (by decide) (w::R).reverse (rightCarry t)
    (by intro v hv; exact htail v (List.mem_reverse.mp hv)) (rightCarry_le t)
  have hd : d≤1 := (actual_opposed_inlet t _ hR).1
  have hactual : d=(x+(y+(z+c)/10)/10)/10 := by
    simp [d,highCarry,c,norm_append,norm_cons]
  have he : e=1-d := rfl
  rw [even_cap_whole t (x::y::z::w::R) ht] at hnext
  have h0 : (x+e)%10+9*(1-d)=r := by
    simpa [norm_cons] using congrArg (fun L : List Nat => L.getD 0 0) hnext
  have h1 : (y+(x+e)/10)%10+(x+(y+(z+c)/10)/10)%10=0 := by
    simpa [norm_append,norm_cons,c] using congrArg (fun L : List Nat => L.getD 1 0) hnext
  have h2 : (z+(y+(x+e)/10)/10)%10+(y+(z+c)/10)%10=14 := by
    simpa [norm_append,norm_cons,c] using congrArg (fun L : List Nat => L.getD 2 0) hnext
  have h3 : (w+(z+(y+(x+e)/10)/10)/10)%10+(z+c)%10=1 := by
    simpa [norm_append,norm_cons,c] using congrArg (fun L : List Nat => L.getD 3 0) hnext
  exact prefix_arithmetic x y z c d e
    ((w+(z+(y+(x+e)/10)/10)/10)%10) r hx hy hz hc hd hactual he hr h0 h1 h2 h3

private theorem cap_next_bounded (t : Nat) (R : List Nat) :
    ∀ v ∈ capNext t R, v≤18 := by
  by_cases ho : t%2=1
  · simp only [capNext,if_pos ho,capOdd]
    apply Agent2Exterior.zip_digit_bound
    · intro v hv
      have h := norm_digit_lt 10 (by decide) R (capIn t R) v hv
      omega
    · intro v hv
      have h := norm_digit_lt 10 (by decide) R.reverse (rightCarry t) v
        (List.mem_reverse.mp hv)
      omega
  · rw [even_cap_whole t R (by omega)]
    apply Agent2Exterior.zip_digit_bound
    · intro v hv
      have h := norm_digit_lt 10 (by decide) R (capIn t R) v hv
      omega
    · intro v hv
      simp only [List.mem_cons,List.mem_reverse] at hv
      rcases hv with rfl | hv
      · omega
      · have h := norm_digit_lt 10 (by decide) R.reverse (rightCarry t) v hv
        omega

private theorem cap_next_length_even (t : Nat) (R : List Nat) (ht : t%2=0) :
    (capNext t R).length=R.length := by
  rw [even_cap_whole t R ht]
  simp only [List.length_zipWith,norm_length,List.length_cons,List.length_reverse]
  exact Nat.min_eq_left (by omega)

/-- Within this exact opposed-cap format, no bounded nine-coefficient source
at phase4 reaches the refill source through the next two ordinary cap maps
while retaining the phase5 right port. This is not a global junction or
variable-trim exclusion. -/
theorem no_two_cap_refill (t a : Nat) (R : List Nat)
    (ht : t%6=4) (ha : a≤7) (hR : ∀ v ∈ R, v≤18) (hlen : R.length=9)
    (hn : capNext (t+1) (capNext t R)=nineRefillSource a)
    (hp : capPort (t+1) (capNext t R)=V (t+1+1)) : False := by
  have he : t%2=0 := by omega
  have hlen' : (capNext t R).length=9 := by rw [cap_next_length_even t R he,hlen]
  obtain ⟨r,hr,ha',hsource⟩ := refill_predecessor_classification (t+1) a (capNext t R)
    (by omega) ha (cap_next_bounded t R) hlen' hn hp
  exact even_cap_no_refill_prefix t r R [0,12,4,15,6] he hr hR hsource

#print axioms even_cap_no_refill_prefix
#print axioms no_two_cap_refill
end V3RefillSources
