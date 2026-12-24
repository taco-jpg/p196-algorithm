import Init

/-! Necessary scalar restrictions for the actual root-eight opening.
Every carry in a physical application is supplied by the same retained
row. The two finite checks range over scalar digits and binary carries;
they do not enumerate caps or assert physical realization. -/
namespace UniformCapLeftTailDynamics.RootEightOpeningArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

abbrev FourthPair (v b : Nat) : Prop :=
  (v,b) ∈ ([(1,1),(2,0),(2,1),(4,0),(6,0),(6,1),(7,0),(8,1),(9,0)] :
    List (Nat × Nat))

private theorem fourth_pair_finite :
    ∀ v : Fin 10, ∀ b c k l a : Fin 2,
      v.val+b.val<10 →
      let v2 := 2*v.val+b.val
      let w3 := 7+(v2+c.val)/10+(v2+1)%10
      let w4 := (w3+k.val)%10+(w3+1)%10
      let z5 := 4+(w4+l.val)/10+(w4+1)%10
      (w3+k.val)/10=1 →
      (z5+a.val)/10=1 →
      FourthPair v.val b.val := by
  decide +kernel

/-- The phase-one fourth coefficient and its actual preceding inlet
remain paired. The two downstream outlets are taken from the same rows. -/
theorem opening_fourth_pair
    (v b c k l a v2 w3 w4 z5 : Nat)
    (hb : b≤1) (hc : c≤1)
    (hk : k≤1) (hl : l≤1) (ha : a≤1)
    (hin : (v+b)/10=0)
    (h2 : v2=2*v+b)
    (h3 : w3=7+(v2+c)/10+(v2+1)%10)
    (h3out : (w3+k)/10=1)
    (h4 : w4=(w3+k)%10+(w3+1)%10)
    (h5 : z5=4+(w4+l)/10+(w4+1)%10)
    (h5out : (z5+a)/10=1) :
    FourthPair v b := by
  have hv10 : v<10 := by omega
  subst v2
  subst w3
  subst w4
  subst z5
  exact fourth_pair_finite ⟨v,hv10⟩ ⟨b,by omega⟩ ⟨c,by omega⟩
    ⟨k,by omega⟩ ⟨l,by omega⟩ ⟨a,by omega⟩ (by change v+b<10; omega) h3out h5out

private theorem fifth_finite :
    ∀ n : Fin 19, ∀ delta b : Fin 2,
      FourthPair ((n.val+delta.val)/10+n.val%10) b.val →
      n.val ∈ [1,2,4,6,7,8,9,10,11,13,15,16,17,18] ∧
      (n.val=9 → delta.val=0) := by
  decide +kernel

/-- The source fifth coefficient is constrained through the actual
phase-zero fourth output, retaining its own true preceding inlet. -/
theorem opening_fifth_domain (n delta v b : Nat)
    (hn : n≤18) (hd : delta≤1) (hb : b≤1)
    (hout : v=(n+delta)/10+n%10) (hp : FourthPair v b) :
    n ∈ [1,2,4,6,7,8,9,10,11,13,15,16,17,18] ∧
      (n=9 → delta=0) := by
  subst v
  exact fifth_finite ⟨n,by omega⟩ ⟨delta,by omega⟩ ⟨b,by omega⟩ hp

#print axioms opening_fourth_pair
#print axioms opening_fifth_domain
end UniformCapLeftTailDynamics.RootEightOpeningArithmetic
