import P196.BoundaryProfiles.TwoEndedBoundary.Finite

namespace PaperTwoEndedBoundary

open DecimalDigits Lychrel196 PaperSaturatedReturn

/-- Literal source approximation: specified low and high prefixes, with
one central digit 0 or9 selecting the unresolved high carry. -/
def approxDigits (s : State) (m tau i : Nat) : Nat :=
  if i<m then s.low i else if i=m then 9*tau else s.high (2*m-i)

theorem approx_canonical (s : State) (m tau : Nat) (hm : 0<m) (ht : tau≤1) :
    Canonical (value (approxDigits s m tau) (2*m+1)) (approxDigits s m tau) (2*m+1) := by
  refine ⟨by omega,?_,?_,rfl⟩
  · intro i _
    unfold approxDigits
    split
    · exact s.low_digit i
    · split
      · omega
      · exact s.high_digit _
  · have h1 : ¬2*m+1-1<m := by omega
    have h2 : ¬2*m+1-1=m := by omega
    simpa only [approxDigits,if_neg h1,if_neg h2,
      show 2*m-(2*m+1-1)=0 by omega] using s.leading

theorem approx_positive (s : State) (m tau : Nat) (hm : 0<m) (ht : tau≤1) :
    0<value (approxDigits s m tau) (2*m+1) := by
  have hc:=approx_canonical s m tau hm ht
  exact value_positive _ _ hc.1 hc.2.2.1

theorem approx_prefix (s : State) (m tau : Nat) (hm : 0<m) (ht : tau≤1) :
    Prefix s (embedWord _ _ _ (approx_canonical s m tau hm ht)) m := by
  intro i hi
  have hiL : i<2*m+1 := by omega
  have hr : 2*m+1-1-i=2*m-i := by omega
  have hm1 : ¬2*m-i<m := by omega
  have hm2 : ¬2*m-i=m := by omega
  constructor
  · simp only [embedWord,if_pos hiL,approxDigits,if_pos hi]
  · simp only [embedWord,if_pos hiL,hr,approxDigits,if_neg hm1,if_neg hm2,
      show 2*m-(2*m-i)=i by omega]

theorem approx_center (s : State) (m tau : Nat) :
    columnSum (approxDigits s m tau) (2*m+1) m=18*tau := by
  simp only [columnSum,reflected,show 2*m+1-1-m=m by omega,
    approxDigits,show ¬m<m by omega,if_false,if_true]
  omega

theorem approx_port (s : State) (m tau : Nat) (hm : 0<m) (ht : tau≤1) :
    finiteHigh (approxDigits s m tau) (2*m+1) m=tau := by
  have hc:=approx_canonical s m tau hm ht
  have hb:=carry_bounded (columnSum (approxDigits s m tau) (2*m+1)) (2*m+1)
    (columnSum_bounded _ _ hc.2.1) m (by omega)
  simp only [finiteHigh,show 2*m+1-m=m+1 by omega,carry,approx_center]
  omega

/-- Every coherent pair of endpoint carry streams is approximated by
actual canonical integers and their actual ordinary successors. -/
theorem finite_approximation (s : State) (r : Nat → Nat) (hr : High (columns s) r) (K : Nat) :
    ∃ p q,FiniteStep p q ∧ Prefix s p K ∧ Prefix (emit s r hr) q K := by
  let m:=K+1
  let tau:=r m
  have hm : 0<m := by dsimp [m]; omega
  have ht : tau≤1 := hr.1 m
  let d:=approxDigits s m tau
  let L:=2*m+1
  let n:=value d L
  have hc : Canonical n d L := approx_canonical s m tau hm ht
  let p:=embedWord n d L hc
  let u:=finiteHigh d L
  have hu : High (columns p) u := finiteHigh_valid n d L hc
  let q:=emit p u hu
  have hp : Prefix s p m := approx_prefix s m tau hm ht
  have hport : r m=u m := (approx_port s m tau hm ht).symm
  have hcarry := backward_agree (columns s) (columns p) r u m hr hu
    (prefix_columns s p m hp) hport
  have hK : K≤m := by dsimp [m]; omega
  have hpK := prefix_shrink s p K m hp hK
  refine ⟨p,q,⟨n,approx_positive s m tau hm ht,⟨d,L,hc,rfl⟩,
    finite_emit_embedded n d L hc⟩,hpK,?_⟩
  exact emit_prefix s p r u K hr hu hpK (fun i hi=>hcarry i (by omega))

/-- Cylinder neighborhoods of every endpoint state contain embedded
positive integers. This is density in the product of the discrete digits. -/
theorem finite_density (s : State) (K : Nat) :
    ∃ n,∃ hn : 0<n,Prefix s (embed n hn) K := by
  let m:=K+1
  have hm : 0<m := by dsimp [m]; omega
  have ht : (0:Nat)≤1 := by decide
  let n:=value (approxDigits s m 0) (2*m+1)
  have hn : 0<n := approx_positive s m 0 hm ht
  have hp:=approx_prefix s m 0 hm ht
  rw [embedWord_eq n hn] at hp
  exact ⟨n,hn,prefix_shrink _ _ K m hp (by dsimp [m]; omega)⟩

end PaperTwoEndedBoundary
