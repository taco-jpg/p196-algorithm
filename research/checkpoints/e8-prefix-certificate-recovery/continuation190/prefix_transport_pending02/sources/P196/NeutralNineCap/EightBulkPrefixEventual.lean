import P196.NeutralNineCap.EightBulkActualWindowClosure

/-! Eventual E8 head agreement on one fixed infinite exact prefix trace.
Finite base19 coding supplies a cofinally returning aligned prefix. Each
finite interval between its returns is handled by the exact finite-window
transport. HeadRigid remains an explicit premise. No family-quantifier
exchange, actual196 entry, or physical-clock identification is assumed.
Pending native Lean 4.19.0 verification. -/
namespace NeutralNineCap.EightBulkPrefixEventual

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixWindow
open NeutralNineCap.EightBulkActualWindowPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

private def prefixCode : List Nat → Nat
  | [] => 0
  | a::W => a+19*prefixCode W

private theorem prefixCode_lt (W : List Nat) :
    bounded W → prefixCode W<19^W.length := by
  induction W with
  | nil => intro _; decide
  | cons a W ih =>
    intro hb
    have ha : a≤18 := hb a (by simp)
    have hW : bounded W := fun x hx => hb x (by simp [hx])
    have hi := ih hW
    simp only [prefixCode,List.length_cons,Nat.pow_succ]
    omega

private theorem prefixCode_injective (W : List Nat) :
    ∀ Z : List Nat, bounded W → bounded Z →
      W.length=Z.length → prefixCode W=prefixCode Z → W=Z := by
  induction W with
  | nil =>
    intro Z _ _ hl _
    have hz : Z=[] := List.length_eq_zero.mp hl.symm
    exact hz.symm
  | cons a W ih =>
    intro Z hW hZ hl hc
    cases Z with
    | nil => simp only [List.length_cons,List.length_nil] at hl; omega
    | cons z Z =>
      have ha : a≤18 := hW a (by simp)
      have hz : z≤18 := hZ z (by simp)
      have htailW : bounded W := fun x hx => hW x (by simp [hx])
      have htailZ : bounded Z := fun x hx => hZ x (by simp [hx])
      have he : a+19*prefixCode W=z+19*prefixCode Z := hc
      have haz : a=z := by omega
      have ht : prefixCode W=prefixCode Z := by omega
      have hlen : W.length=Z.length := by
        simp only [List.length_cons] at hl
        omega
      have htail := ih Z htailW htailZ hlen ht
      simp only [haz,htail]

private theorem bounded_nat_recurrence (M : Nat) :
    ∀ f : Nat → Nat, (∀ n, f n<M) →
      ∃ v, v<M ∧ ∀ H, ∃ n, H≤n ∧ f n=v := by
  classical
  induction M with
  | zero =>
    intro f hf
    have h := hf 0
    omega
  | succ M ih =>
    intro f hf
    by_cases htop : ∀ H, ∃ n, H≤n ∧ f n=M
    · exact ⟨M,by omega,htop⟩
    · obtain ⟨H,hH⟩ := Classical.not_forall.mp htop
      have hg : ∀ n, f (H+n)<M := by
        intro n
        have hb := hf (H+n)
        have hn : f (H+n)≠M := by
          intro he
          exact hH ⟨H+n,by omega,he⟩
        omega
      obtain ⟨v,hv,hrec⟩ := ih (fun n => f (H+n)) hg
      refine ⟨v,by omega,?_⟩
      intro K
      obtain ⟨n,hn,he⟩ := hrec K
      exact ⟨H+n,by omega,he⟩

/-- The same bounded prefix state recurs at arbitrarily late aligned
times. No inlet recurrence, whole-cap recurrence, or Step is required. -/
theorem cofinal_aligned_prefix (depth : Nat) (P : Nat → List Nat)
    (hrow : ∀ t, (P t).length=depth ∧ bounded (P t)) :
    ∃ i, ∀ H, ∃ j, H≤j ∧ P (304*j)=P (304*i) := by
  have hcode : ∀ n, prefixCode (P (304*n))<19^depth := by
    intro n
    have h := prefixCode_lt (P (304*n)) (hrow (304*n)).2
    simpa only [(hrow (304*n)).1] using h
  obtain ⟨v,_,hrec⟩ := bounded_nat_recurrence (19^depth)
    (fun n => prefixCode (P (304*n))) hcode
  obtain ⟨i,_,hi⟩ := hrec 0
  refine ⟨i,?_⟩
  intro H
  obtain ⟨j,hj,he⟩ := hrec H
  refine ⟨j,hj,?_⟩
  exact prefixCode_injective (P (304*j)) (P (304*i))
    (hrow (304*j)).2 (hrow (304*i)).2
    ((hrow (304*j)).1.trans (hrow (304*i)).1.symm) (he.trans hi.symm)

/-- HeadRigidity controls every sufficiently late row of one fixed
infinite exact bounded prefix trace. No periodicity premise remains. -/
theorem eventual_prefix_heads (depth : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hrigid : HeadRigid depth)
    (hrow : ∀ t, (P t).length=depth ∧ bounded (P t) ∧ b t≤1)
    (hstep : ∀ t,
      Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t)) :
    ∃ T, ∀ t, T≤t → (P t).headD 0=(word t).headD 0 := by
  obtain ⟨i,hrec⟩ := cofinal_aligned_prefix depth P
    (fun t => ⟨(hrow t).1,(hrow t).2.1⟩)
  refine ⟨304*i,?_⟩
  intro t ht
  obtain ⟨j,hj,hclose⟩ := hrec (t+1)
  have hij : i<j := by omega
  have hlocal : t-304*i<304*(j-i) := by omega
  have hh := repeated_aligned_prefix_heads depth i j P b hrigid hij
    (fun s _ => hrow s) (fun s _ => hstep s) hclose (t-304*i) hlocal
  have he : 304*i+(t-304*i)=t := by omega
  simpa only [he] using hh

/-- The eventual conclusion concerns the SAME actual right-cap function
R at every time. Its exact original cropped window and source-tail
carry are retained; no actual196 incidence or varying-family limit is
inferred. -/
theorem eventual_actual_window_heads (R : Nat → List Nat)
    (hrigid : HeadRigid 7)
    (hwidth : ∀ t, 7≤(R t).length)
    (hbound : ∀ t, bounded (R t))
    (hwindow : ∀ t,
      (frameWindow (rightFrameAt t) (word t++R t)).take 15 =
        ((rightFrameAt t).targetLeft++word (t+1)++R (t+1)).take 15) :
    ∃ T, ∀ t, T≤t → (R t).headD 0=(word t).headD 0 := by
  have hdata (n : Nat) := finite_actual_window_prefix_trace n R
    (fun t _ => hwidth t) (fun t _ => hbound t)
    (fun t _ => hwindow t)
  have hrow : ∀ t, ((R t).take 7).length=7 ∧
      bounded ((R t).take 7) ∧
      exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn≤1 := by
    intro t
    have h := (hdata t).1 t (by omega)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hstep : ∀ t,
      Step (EightBulkTwoColumnGraph.clock t) ((R t).take 7)
        ((R (t+1)).take 7)
        (exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn) := by
    intro t
    exact (hdata (t+1)).2 t (by omega)
  obtain ⟨T,hT⟩ := eventual_prefix_heads 7 (fun t => (R t).take 7)
    (fun t => exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn)
    hrigid hrow hstep
  refine ⟨T,?_⟩
  intro t ht
  exact ((hdata t).1 t (by omega)).2.2.2.symm.trans (hT t ht)

#print axioms cofinal_aligned_prefix
#print axioms eventual_prefix_heads
#print axioms eventual_actual_window_heads

end NeutralNineCap.EightBulkPrefixEventual
