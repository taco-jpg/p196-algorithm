import P196.Boundaries.UniformCaps.UniformCapGluing.RightSpatialFifthCoherence
import P196.Boundaries.UniformCaps.UniformCapGluing.RightInteriorCoherenceApplication
import P196.Boundaries.UniformCaps.UniformCapGluing.RightAlignedParity

/-! Complete two-cell low-frame projection. The second coefficient from
accepted_aligned_pair is projected using the two actual exterior carry
bounds. The source neighbour and middle coefficient are unrestricted;
the right tail may be empty. This is a necessary local relation, not a
realizability assertion for complete caps. -/
namespace N76RightLowPairProjection
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapGluing N76UniformCapPrefixGraph N76LiteralBridge
open N76RightInteriorCoherence N76RightSpatialFifthCoherence
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def lowPairValue (a q lo hi : Nat) : Nat :=
  (q+(a+lo)/10)%10+(q+hi)%10

def lowPairOutputs (a q : Nat) : List Nat :=
  [lowPairValue a q 0 0, lowPairValue a q 0 1,
   lowPairValue a q 1 0, lowPairValue a q 1 1]

def LowPairAllowed (a q y : Nat) : Prop := y∈lowPairOutputs a q

instance (a q y : Nat) : Decidable (LowPairAllowed a q y) := by
  unfold LowPairAllowed
  infer_instance

/-- There are two distinct outputs unless the preceding source is nine;
then the equal mixed-carry values leave three distinct outputs. -/
def lowPairCases (a q : Nat) : List Nat :=
  if a=9 then [lowPairValue a q 0 0,lowPairValue a q 0 1,lowPairValue a q 1 1]
  else [lowPairValue a q 0 0,lowPairValue a q 0 1]

private theorem low_pair_cases_membership (a q y : Nat) (ha : a≤18) :
    y∈lowPairCases a q ↔ LowPairAllowed a q y := by
  by_cases h : a=9
  · subst a
    have hm : lowPairValue 9 q 1 0=lowPairValue 9 q 0 1 := by
      simp only [lowPairValue]
      omega
    simp [lowPairCases,LowPairAllowed,lowPairOutputs,hm]
  · have hc := N76RightAlignedParity.non_nine_carry_reset a 1 ha h (by decide)
    have h0 : lowPairValue a q 1 0=lowPairValue a q 0 0 := by
      simp only [lowPairValue,hc,Nat.add_zero]
    have h1 : lowPairValue a q 1 1=lowPairValue a q 0 1 := by
      simp only [lowPairValue,hc,Nat.add_zero]
    simp only [lowPairCases,if_neg h,LowPairAllowed,lowPairOutputs,
      List.mem_cons,List.not_mem_nil,or_false,h0,h1]
    constructor
    · rintro (hy|hy)
      · exact Or.inl hy
      · exact Or.inr (Or.inl hy)
    · rintro (hy|hy|hy|hy)
      · exact Or.inl hy
      · exact Or.inr hy
      · exact Or.inl hy
      · exact Or.inr hy

private theorem low_pair_value_bound (a q lo hi : Nat) :
    lowPairValue a q lo hi<19 := by
  unfold lowPairValue
  omega

private theorem low_pair_output_bound (a q y : Nat) (h : LowPairAllowed a q y) :
    y<19 := by
  simp only [LowPairAllowed,lowPairOutputs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact low_pair_value_bound _ _ _ _

/-- The same support relation is enumerated without scanning impossible
output values. Its membership theorem binds this representation exactly. -/
def lowPairTriples : List (Nat × Nat × Nat) :=
  (List.range 19).flatMap fun a =>
    (List.range 19).flatMap fun q =>
      (lowPairCases a q).map fun y => (a,q,y)

theorem low_pair_table_size : lowPairTriples.length=741 := by
  decide +kernel

theorem low_pair_table_membership (a q y : Nat) :
    (a,q,y)∈lowPairTriples ↔ a<19 ∧ q<19 ∧ y<19 ∧ LowPairAllowed a q y := by
  simp only [lowPairTriples,List.mem_flatMap,List.mem_range,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨a',ha',q',hq',y',hy',rfl,rfl,rfl⟩
    have hr := (low_pair_cases_membership a' q' y' (by omega)).mp hy'
    exact ⟨ha',hq',low_pair_output_bound _ _ _ hr,hr⟩
  · rintro ⟨ha,hq,_,hr⟩
    exact ⟨a,ha,q,hq,y,(low_pair_cases_membership a q y (by omega)).mpr hr,rfl,rfl,rfl⟩

/-- The exact accepted middle coefficient belongs to the four-carry
projection. All actual source and target collars remain in Accept. -/
theorem physical_low_pair_projection
    (f : CapFrame) (P T Z : List Nat) (a q l d v n : Nat)
    (hl : l≤1) (hh : f.highIn≤1) (hH : f.highLeft0.length=0)
    (hn : P.length=f.targetLeft.length+n) (hz : n+1<Z.length)
    (hcap : Accept (rightFrame f l d v) (P++a::q::T) Z) :
    LowPairAllowed a q (coeff Z (n+1)) := by
  have hP : bounded P := fun x hx => hcap.1 x (List.mem_append_left _ hx)
  have hT : bounded T.reverse := by
    intro x hx
    exact hcap.1 x (List.mem_append_right _ (by
      simp only [List.mem_cons]
      exact Or.inr (Or.inr (List.mem_reverse.mp hx))))
  have hlo := exit_bound P l hl hP
  have hhi := exit_bound T.reverse f.highIn hh hT
  have he := (accepted_aligned_pair f P T Z a q l d v f.targetLeft.length n
    hH rfl hn hz hcap).2
  have hlo' : exitCarry P l=0 ∨ exitCarry P l=1 := by omega
  have hhi' : exitCarry T.reverse f.highIn=0 ∨
      exitCarry T.reverse f.highIn=1 := by omega
  rcases hlo' with hlo'|hlo' <;> rcases hhi' with hhi'|hhi' <;>
    simp only [hlo',hhi'] at he <;>
    simp [LowPairAllowed,lowPairOutputs,lowPairValue,←he]

private theorem split_two (W : List Nat) (j : Nat) (hw : j+2≤W.length) :
    ∃ P T, W=P++coeff W j::coeff W (j+1)::T ∧ P.length=j := by
  have hj : j<W.length := by omega
  have hj1 : j+1<W.length := by omega
  have hd0 := List.drop_eq_getElem_cons hj
  have hd1 := List.drop_eq_getElem_cons hj1
  have h0 : coeff W j=W[j] := by simp only [coeff,hd0,List.headD_cons]
  have h1 : coeff W (j+1)=W[j+1] := by simp only [coeff,hd1,List.headD_cons]
  refine ⟨W.take j,W.drop (j+2),?_,List.length_take_of_le (by omega)⟩
  calc
    W=W.take j++W.drop j := (List.take_append_drop j W).symm
    _=W.take j++coeff W j::coeff W (j+1)::W.drop (j+2) := by
      rw [hd0,hd1,h0,h1]

/-- Every original228 low frame at arbitrary rotation and variable
width. The true closing edge and both original normalizers are retained. -/
theorem right228_low_pair_projection
    (R : Nat → List Nat) (rotation : Nat) (h : Right228 R rotation)
    (t : Fin 228) (j : Nat) (hH : Six.high t=false)
    (hw : ∀ p : Fin 228, j+2≤(R p).length) :
    LowPairAllowed (coeff (R t) j) (coeff (R t) (j+1))
      (coeff (R (nextPhase t)) (if Six.moving t then j else j+1)) := by
  let tn := nextPhase t
  let f := tableFrame (t.val%76)
  let u := sixValue rotation t.val
  let v := sixValue rotation tn.val
  obtain ⟨P,T,hA,hP⟩ := split_two (R t) j (hw t)
  have hfhi : f.highIn≤1 := (table_shape _ (Nat.mod_lt _ (by decide))).highIn
  have hc0 : sixCarry rotation t.val≤1 := by
    have hs := six_bound rotation t.val
    unfold sixCarry
    omega
  have gh : f.highLeft0.length=0 := by
    simpa [f,hH] using (original_prefix_geometry t).1
  have gm := (original_prefix_geometry t).2
  have edge := h t.val t.isLt
  change Accept (rightFrame f (sixCarry rotation t.val) (sixDigit rotation t.val) v)
    ([u,u]++R t) ([v,v]++R tn) at edge
  rw [hA] at edge
  have hPc : ([u,u]++P).length=j+2 := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  cases hm : Six.moving t with
  | false =>
      have gm0 : f.targetLeft.length=0 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+2) := by omega
      have hz : j+2+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_pair_projection f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1)) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+2)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [hm,Bool.false_eq_true,if_false,coeff,List.cons_append,List.nil_append,
        List.drop_succ_cons] using he
  | true =>
      have gm1 : f.targetLeft.length=1 := by simpa [f,hm] using gm
      have hn : ([u,u]++P).length=f.targetLeft.length+(j+1) := by omega
      have hz : j+1+1<([v,v]++R tn).length := by
        have hh := hw tn
        simp only [List.length_append,List.length_cons,List.length_nil]
        omega
      have he := physical_low_pair_projection f ([u,u]++P) T ([v,v]++R tn)
        (coeff (R t) j) (coeff (R t) (j+1)) (sixCarry rotation t.val) (sixDigit rotation t.val) v (j+1)
        hc0 hfhi gh hn hz (by simpa only [List.append_assoc] using edge)
      simpa only [hm,if_true,coeff,List.cons_append,List.nil_append,List.drop_succ_cons] using he

#print axioms low_pair_table_size
#print axioms low_pair_table_membership
#print axioms physical_low_pair_projection
#print axioms right228_low_pair_projection
end N76RightLowPairProjection
