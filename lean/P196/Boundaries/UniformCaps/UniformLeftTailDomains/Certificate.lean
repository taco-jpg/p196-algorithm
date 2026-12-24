import P196.Boundaries.UniformCaps.UniformLeftTailTemporal.Countermodel

/-! Five consecutive genuine LEFT temporal geometries constrain the final
two cap coefficients at phase zero. The proof retains every needed source
coefficient and carry from TwoTailStep. The finite certificate ranges only
over the projected decimal digit and binary carries of those five edges;
it neither searches complete cap words nor asserts their existence. -/
namespace N76UniformLeftTailDomains
open N76UniformCapGluing N76UniformLeftTailTemporal
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Necessary penultimate coefficients at each scalar rotation. -/
def rootColumns (r : Nat) : List Nat :=
  match r%6 with
  | 0 => [2,6,11]
  | 1 => [4,13]
  | 2 => [4,8,13,17]
  | 3 => [7,12,16]
  | 4 => [5,14]
  | _ => [1,5,10,14]

/-- Necessary phase-zero pairs, ordered penultimate then last coefficient. -/
def RootDomain (r z x : Nat) : Prop :=
  x=sixValue r 0 ∧ z∈rootColumns r

private theorem carry_one (x a : Nat) (hx : x≤18) (ha : a≤1) :
    (x+a)/10≤1 := by omega

/- The guards are the original collar equalities at phases 226,0,1,2.
The moving edge at227 computes both root coefficients exactly. -/
private theorem five_edge_checked :
    ∀ r : Fin 6, ∀ x0 : Fin 19, ∀ b0 : Fin 2,
    let u0 := sixValue r.val 226
    let u1 := sixValue r.val 227
    let u2 := sixValue r.val 0
    let u3 := sixValue r.val 1
    let u4 := sixValue r.val 2
    let d0 := (u0+u0/10)%10
    let d2 := (u2+u2/10)%10
    let d3 := (u3+u3/10)%10
    let d4 := (u4+u4/10)%10
    d0+d0=(u0+(x0.val+b0.val)/10)%10+(x0.val+u0/10)%10 →
    ∀ q0 : Fin 10, ∀ b1 : Fin 2, ∀ a2 : Fin 2,
    let x1 := (x0.val+b0.val)%10+q0.val
    let x2 := (u1+(x1+b1.val)/10)%10+(u1+u1/10)%10
    let z2 := (x1+b1.val)%10+(x1+u1/10)%10
    let b2 := (z2+a2.val)/10
    d2+d2=(u2+(x2+b2)/10)%10+(x2+u2/10)%10 →
    ∀ b3 : Fin 2,
    let x3 := (x2+b2)%10+(z2+(x2+u2/10)/10)%10
    d3+d3=(u3+(x3+b3.val)/10)%10+d3 →
    ∀ b4 : Fin 2,
    let x4 := (x3+b3.val)%10+(x3+u3/10)%10
    d4+d4=(u4+(x4+b4.val)/10)%10+(x4+u4/10)%10 →
    RootDomain r.val z2 x2 := by
  unfold RootDomain
  decide +kernel

/-- The actual phase227-to-zero edge is the second hypothesis. Prefix
witnesses are retained separately at all five times; no shared freely
chosen carry is substituted for them. -/
theorem five_edge_root_domain (r : Fin 6)
    (z0 x0 z1 x1 z2 x2 z3 x3 z4 x4 z5 x5
      w0 k0 w1 k1 w2 k2 w3 k3 w4 k4 : Nat)
    (h0 : TwoTailStep true false (sixValue r.val 226) z0 x0 w0 k0 z1 x1)
    (h1 : TwoTailStep false true (sixValue r.val 227) z1 x1 w1 k1 z2 x2)
    (h2 : TwoTailStep true false (sixValue r.val 0) z2 x2 w2 k2 z3 x3)
    (h3 : TwoTailStep false false (sixValue r.val 1) z3 x3 w3 k3 z4 x4)
    (h4 : TwoTailStep true false (sixValue r.val 2) z4 x4 w4 k4 z5 x5) :
    RootDomain r.val z2 x2 := by
  rcases h0 with ⟨_,hz0,hx0,hw0,hk0,_,_,hb0,hf0,_⟩
  rcases h1 with ⟨_,hz1,_,hw1,hk1,_,_,hb1,_,hs1⟩
  rcases h2 with ⟨_,_,_,hw2,hk2,_,_,hb2,hf2,_⟩
  rcases h3 with ⟨_,hz3,_,hw3,hk3,_,_,hb3,hf3,_⟩
  rcases h4 with ⟨_,hz4,_,hw4,hk4,_,_,hb4,_,_⟩
  have hfirst0 := hf0 rfl
  have hfirst2 := hf2 rfl
  have hfirst3 := hf3 rfl
  simp only [Bool.false_eq_true,↓reduceIte] at hb0 hb1 hs1 hb2 hb3 hb4 hfirst0 hfirst2 hfirst3
  have hcb0 := carry_one z0 _ hz0 (carry_one w0 k0 hw0 hk0)
  have hcb1 := carry_one z1 _ hz1 (carry_one w1 k1 hw1 hk1)
  have hca2 := carry_one w2 k2 hw2 hk2
  have hcb3 := carry_one z3 _ hz3 (carry_one w3 k3 hw3 hk3)
  have hcb4 := carry_one z4 _ hz4 (carry_one w4 k4 hw4 hk4)
  have hc := five_edge_checked r ⟨x0,Nat.lt_succ_of_le hx0⟩
    ⟨_,Nat.lt_succ_of_le hcb0⟩ hb0
    ⟨(z0+(x0+sixValue r.val 226/10)/10)%10,Nat.mod_lt _ (by decide)⟩
    ⟨_,Nat.lt_succ_of_le hcb1⟩ ⟨_,Nat.lt_succ_of_le hca2⟩
  dsimp only at hc
  rw [←hfirst0,←hb1,←hs1] at hc
  have hc := hc hb2 ⟨_,Nat.lt_succ_of_le hcb3⟩
  dsimp only at hc
  rw [←hfirst2] at hc
  have hc := hc hb3 ⟨_,Nat.lt_succ_of_le hcb4⟩
  dsimp only at hc
  rw [←hfirst3] at hc
  exact hc hb4

#print axioms five_edge_root_domain
end N76UniformLeftTailDomains
