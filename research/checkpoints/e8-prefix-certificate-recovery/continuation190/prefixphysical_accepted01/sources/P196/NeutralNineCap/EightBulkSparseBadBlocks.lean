import P196.NeutralNineCap.EightBulkPrefixEventual

/-! Finite obstruction for sparse bad aligned blocks.
The selected blocks may be arbitrarily far apart. Their exact original
prefixes are sampled without asserting that the sampled rows themselves
form a physical trajectory. Original edges are used on the interval
between the repeated sampled prefixes. Pending native verification. -/
namespace NeutralNineCap.EightBulkSparseBadBlocks

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixWindow
open NeutralNineCap.EightBulkActualWindowPrefix
open NeutralNineCap.EightBulkPrefixEventual

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Any 19^depth+1 selected aligned prefixes in the finite trace
contain a repeated prefix. Sampling asserts no sampled Step edges. -/
theorem selected_aligned_prefix_repeat (depth N : Nat)
    (P : Nat → List Nat) (select : Nat → Nat)
    (hrow : ∀ t, t≤304*N →
      (P t).length=depth ∧ bounded (P t))
    (hselect : ∀ n, n≤19^depth → select n≤N) :
    ∃ i j, i<j ∧ j≤19^depth ∧
      P (304*select j)=P (304*select i) := by
  let Q : Nat → List Nat := fun t => P (304*select (t/304))
  have hQ : ∀ t, t≤304*(19^depth) →
      (Q t).length=depth ∧ bounded (Q t) := by
    intro t ht
    have hn : t/304≤19^depth := by omega
    have hs := hselect (t/304) hn
    exact hrow (304*select (t/304)) (by omega)
  obtain ⟨i,j,hij,hj,he⟩ := finite_aligned_prefix_repeat depth Q hQ
  have hdi : 304*i/304=i := by omega
  have hdj : 304*j/304=j := by omega
  refine ⟨i,j,hij,hj,?_⟩
  simpa only [Q,hdi,hdj] using he

/-- No finite exact trace has 19^depth selected bad aligned blocks
followed by one later selected boundary. The selected blocks need not
be consecutive and no fixed frequency is assumed. -/
theorem no_many_bad_prefix_blocks (depth N : Nat)
    (P : Nat → List Nat) (b select : Nat → Nat)
    (hrigid : HeadRigid depth)
    (hrow : ∀ t, t≤304*N →
      (P t).length=depth ∧ bounded (P t) ∧ b t≤1)
    (hstep : ∀ t, t<304*N →
      Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t))
    (hselect : ∀ n, n≤19^depth → select n≤N)
    (hstrict : ∀ i j, i<j → j≤19^depth → select i<select j)
    (hbad : ∀ i, i<19^depth → ∃ s, s<304 ∧
      (P (304*select i+s)).headD 0≠
        (word (304*select i+s)).headD 0) : False := by
  obtain ⟨i,j,hij,hj,hclose⟩ := selected_aligned_prefix_repeat depth N
    P select (fun t ht => ⟨(hrow t ht).1,(hrow t ht).2.1⟩) hselect
  have hsij := hstrict i j hij hj
  have hsj := hselect j hj
  obtain ⟨s,hs,hbadHead⟩ := hbad i (by omega)
  have hh := repeated_aligned_prefix_heads depth (select i) (select j)
    P b hrigid hsij
    (fun t ht => hrow t (by omega))
    (fun t ht => hstep t (by omega)) hclose s (by omega)
  exact hbadHead hh

/-- Physical finite-family form with the original source-tail carry
and target crop retained. Only one finite physical R is needed. -/
theorem no_many_bad_actual_blocks (N : Nat) (R : Nat → List Nat)
    (select : Nat → Nat) (hrigid : HeadRigid 7)
    (hwidth : ∀ t, t≤304*N → 7≤(R t).length)
    (hbound : ∀ t, t≤304*N → bounded (R t))
    (hwindow : ∀ t, t<304*N →
      (frameWindow (rightFrameAt t) (word t++R t)).take 15 =
        ((rightFrameAt t).targetLeft++word (t+1)++R (t+1)).take 15)
    (hselect : ∀ n, n≤19^7 → select n≤N)
    (hstrict : ∀ i j, i<j → j≤19^7 → select i<select j)
    (hbad : ∀ i, i<19^7 → ∃ s, s<304 ∧
      (R (304*select i+s)).headD 0≠
        (word (304*select i+s)).headD 0) : False := by
  have hdata := finite_actual_window_prefix_trace (304*N) R
    hwidth hbound hwindow
  have hrow : ∀ t, t≤304*N →
      ((R t).take 7).length=7 ∧ bounded ((R t).take 7) ∧
      exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn≤1 := by
    intro t ht
    have h := hdata.1 t ht
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  apply no_many_bad_prefix_blocks 7 N (fun t => (R t).take 7)
    (fun t => exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn)
    select hrigid hrow hdata.2 hselect hstrict
  intro i hi
  obtain ⟨s,hs,hbadHead⟩ := hbad i hi
  have hsi := hstrict i (i+1) (by omega) (by omega)
  have hsn := hselect (i+1) (by omega)
  have ht : 304*select i+s≤304*N := by omega
  refine ⟨s,hs,?_⟩
  intro hhead
  exact hbadHead (((hdata.1 (304*select i+s) ht).2.2.2).symm.trans hhead)

#print axioms selected_aligned_prefix_repeat
#print axioms no_many_bad_prefix_blocks
#print axioms no_many_bad_actual_blocks

end NeutralNineCap.EightBulkSparseBadBlocks
