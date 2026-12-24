import P196.UniformSixRelaxationProbe.SharedPredecessorSix

namespace UniformSixRelaxationProbe.PredecessorPortCoverage
open UniformSixRelaxationProbe.SharedPredecessorSix
set_option autoImplicit false

def evenValue (a b l h : Nat) : Nat :=
  let d := b-(a+l)%10
  let s := (d+10-h)%10
  if s=9 then 9 else s+10*l

def oddPair (y l h b : Nat) : Nat × Nat :=
  if b=0 then ((y-h)/2+10*l,(y-h)%2) else (9,l)

/-- The subtraction is exact on the original observed equation. The
exceptional coefficient also forces its inlet bit to equal the quotient. -/
theorem even_coverage (a b l h v k : Nat)
    (hv : v<19) (hk : k<2) (hh : h<2)
    (hl : l=(v+k)/10) (he : b=(a+l)%10+(v+h)%10) :
    v=evenValue a b l h ∧ (v=9 → k=l) := by
  have hd : b-(a+l)%10=(v+h)%10 := by omega
  have hs : ((v+h)%10+10-h)%10=v%10 := by omega
  unfold evenValue
  dsimp only
  rw [hd,hs]
  constructor
  · by_cases h9 : v%10=9
    · simp only [h9,if_pos]
      omega
    · simp only [if_neg h9]
      have hr : v%10≤8 := by omega
      have hq : (v+k)/10=v/10 := by omega
      omega
  · intro h9
    subst v
    omega

/-- One ordinary choice and one exceptional choice cover every odd pair.
No converse is assumed: the exact original checks below reject bad decodes. -/
theorem odd_coverage (y l h v k : Nat)
    (hv : v<19) (hk : k<2) (hh : h<2)
    (hl : l=(v+k)/10) (hy : y=(v+k)%10+(v+h)%10) :
    ∃ b : Nat, b<2 ∧ oddPair y l h b=(v,k) := by
  by_cases h9 : v=9
  · have hkl : k=l := by omega
    exact ⟨1,by decide,by simp [oddPair,h9,hkl]⟩
  · have hs : v%10≤8 := by omega
    have hq : (v+k)/10=v/10 := by omega
    have hm0 : (v+k)%10=v%10+k := by omega
    have hm1 : (v+h)%10=v%10+h := by omega
    have hy' : y=2*(v%10)+k+h := by omega
    have hdiv : (y-h)/2+10*l=v := by omega
    have hmod : (y-h)%2=k := by omega
    exact ⟨0,by decide,by simp [oddPair,hdiv,hmod]⟩

/-- This is the literal witness conjunction of accepted Supported,
including all ten bounds, five quotients, three even observations,
two even intervals, two odd equations, and both imported odd guards. -/
def Witness
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 : Nat) : Prop :=
    v0<19 ∧ k0<2 ∧ v1<19 ∧ k1<2 ∧ v2<19 ∧ k2<2 ∧
    v3<19 ∧ k3<2 ∧ v4<19 ∧ k4<2 ∧
    l0=(v0+k0)/10 ∧ l1=(v1+k1)/10 ∧
    l2=(v2+k2)/10 ∧ l3=(v3+k3)/10 ∧ l4=(v4+k4)/10 ∧
    a1=(a0+l0)%10+(v0+h0)%10 ∧
    a3=(a2+l2)%10+(v2+h2)%10 ∧
    a5=(a4+l4)%10+(v4+h4)%10 ∧
    (v0+k0)%10≤v1 ∧ v1≤(v0+k0)%10+9 ∧
    v2=(v1+k1)%10+(v1+h1)%10 ∧
    (v2+k2)%10≤v3 ∧ v3≤(v2+k2)%10+9 ∧
    v4=(v3+k3)%10+(v3+h3)%10 ∧
    (10≤v1 → v1≤14 → v2=2*(v1-10) → 2*(v1-10)+1≤v3) ∧
    (4≤v1 → v1≤8 → v2=2*v1+2 → v3≤2*v1+1)

def Supported32
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat) : Prop :=
  ∃ k0 : Nat, k0<2 ∧ ∃ b1 : Nat, b1<2 ∧
  ∃ k2 : Nat, k2<2 ∧ ∃ b3 : Nat, b3<2 ∧ ∃ k4 : Nat, k4<2 ∧
  let v0 := evenValue a0 a1 l0 h0
  let v2 := evenValue a2 a3 l2 h2
  let v4 := evenValue a4 a5 l4 h4
  let p1 := oddPair v2 l1 h1 b1
  let p3 := oddPair v4 l3 h3 b3
  Witness a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
    v0 k0 p1.1 p1.2 v2 k2 p3.1 p3.2 v4 k4

theorem supported_iff_supported32
    (a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 : Nat)
    (hh0 : h0<2) (hh1 : h1<2) (hh2 : h2<2)
    (hh3 : h3<2) (hh4 : h4<2) :
    Supported a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 ↔
    Supported32 a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4 := by
  constructor
  · intro hs
    rcases hs with ⟨v0,hv0,k0,hk0,v1,hv1,k1,hk1,v2,hv2,k2,hk2,
      v3,hv3,k3,hk3,v4,hv4,k4,hk4,hl0,hl1,hl2,hl3,hl4,he0,he2,he4,
      hi0,hi1,ho1,hi2,hi3,ho3,hg0,hg1⟩
    have e0 := (even_coverage a0 a1 l0 h0 v0 k0 hv0 hk0 hh0 hl0 he0).1
    have e2 := (even_coverage a2 a3 l2 h2 v2 k2 hv2 hk2 hh2 hl2 he2).1
    have e4 := (even_coverage a4 a5 l4 h4 v4 k4 hv4 hk4 hh4 hl4 he4).1
    obtain ⟨b1,hb1,p1⟩ := odd_coverage v2 l1 h1 v1 k1 hv1 hk1 hh1 hl1 ho1
    obtain ⟨b3,hb3,p3⟩ := odd_coverage v4 l3 h3 v3 k3 hv3 hk3 hh3 hl3 ho3
    have hw : Witness a0 a1 a2 a3 a4 a5 l0 l1 l2 l3 l4 h0 h1 h2 h3 h4
      v0 k0 v1 k1 v2 k2 v3 k3 v4 k4 :=
      ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4,
       hl0,hl1,hl2,hl3,hl4,he0,he2,he4,hi0,hi1,ho1,hi2,hi3,ho3,hg0,hg1⟩
    refine ⟨k0,hk0,b1,hb1,k2,hk2,b3,hb3,k4,hk4,?_⟩
    dsimp only
    simpa only [← e0,← e2,← e4,p1,p3] using hw
  · intro hs
    rcases hs with ⟨k0,_hk0,b1,_hb1,k2,_hk2,b3,_hb3,k4,_hk4,hw⟩
    dsimp only at hw
    rcases hw with ⟨hv0,hk0,hv1,hk1,hv2,hk2,hv3,hk3,hv4,hk4,hrest⟩
    exact ⟨_,hv0,_,hk0,_,hv1,_,hk1,_,hv2,_,hk2,_,hv3,_,hk3,_,hv4,_,hk4,hrest⟩

#print axioms even_coverage
#print axioms odd_coverage
#print axioms supported_iff_supported32
end UniformSixRelaxationProbe.PredecessorPortCoverage
