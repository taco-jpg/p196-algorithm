import P196.OriginalMotifScalarReturnedNormalForm
import P196.OriginalMotifEighteenObstruction
import P196.OriginalMotifCarryBudget

/-! A cofinal forbidden homogeneous coefficient excludes every supplied
late base-safe returned motif certificate, even with arbitrary original
caps, centers, periods, and gain. The scalar-normal-form parent is
source-only; this module is not a verified theorem until that parent
and this module have passed original native qualification. -/
namespace P196.OriginalMotifCofinalForbiddenColour
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifCycleBudget P196.OriginalMotifCarryBudget
open P196.OriginalMotifScalarFromProfile
open P196.OriginalMotifScalarReturnedNormalForm
open P196.OriginalMotifEighteenObstruction
open P196.OriginalMotifSpatialPeriod (iterPairs_restart)
open P196.OriginalArithmeticGuard.CurrentBadComplement (noBadDFA)
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- The exact original charge bounds imply the output of a scalar
edge is even or nine; eighteen, when present, is absorbing. -/
theorem scalar_edge_colour {a b : Frame} (e : MotifEdge a b)
    (x y : Nat) (hx : a.motif = [x]) (hy : b.motif = [y]) :
    (y % 2 = 0 ∨ y = 9) ∧ (x = 18 → y = 18) := by
  obtain ⟨c, hm, hl, hu⟩ := motif_edge_charge e
  simp only [hx, hy, List.sum_cons, List.sum_nil, Nat.add_zero] at hm
  simp only [hx, minCharge, Nat.add_zero] at hl
  simp only [hx, maxCharge, Nat.add_zero] at hu
  by_cases h10 : 10 ≤ x
  · rw [if_pos h10] at hl
    rw [if_pos (by omega : 9 ≤ x)] at hu
    omega
  · rw [if_neg h10] at hl
    by_cases h9 : 9 ≤ x
    · rw [if_pos h9] at hu
      omega
    · rw [if_neg h9] at hu
      omega

/-- All phases of a positive literal returned scalar path avoid eighteen
and every odd colour except nine. This includes the initial phase. -/
theorem returned_scalar_colour
    (p : Nat) (hp : 0 < p) (f : Nat → Frame)
    (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0)
    (hs : ∀ j, j ≤ p → ∃ x : Nat, (f j).motif = [x]) :
    ∀ j, j ≤ p → ∀ x : Nat, (f j).motif = [x] →
      x ≠ 18 ∧ (x % 2 = 0 ∨ x = 9) := by
  have hstart := returned_path_motif_ne_eighteen p hp f e hr
  have hend : (f p).motif ≠ [18] := by rw [hr]; exact hstart
  have hback : ∀ n, n ≤ p → (f (p-n)).motif ≠ [18] := by
    intro n
    induction n with
    | zero =>
      intro _
      simpa only [Nat.sub_zero] using hend
    | succ n ih =>
      intro hn h18
      have hj : p-(n+1) < p := by omega
      have heq : p-(n+1)+1 = p-n := by omega
      obtain ⟨y,hy⟩ := hs (p-(n+1)+1) (by omega)
      have hy18 := (scalar_edge_colour (e (p-(n+1)) hj)
        18 y h18 hy).2 rfl
      apply ih (by omega)
      rw [← heq,hy,hy18]
  intro j hj x hx
  have hnot : x ≠ 18 := by
    intro h
    have hz := hback (p-j) (by omega)
    rw [show p-(p-j)=j by omega,hx,h] at hz
    exact hz rfl
  refine ⟨hnot,?_⟩
  by_cases hzero : j = 0
  · have hlast : p-1+1=p := by omega
    obtain ⟨y,hy⟩ := hs (p-1) (by omega)
    have hout : (f (p-1+1)).motif = [x] := by
      rw [hlast,hr,← hzero]; exact hx
    exact (scalar_edge_colour (e (p-1) (by omega)) y x hy hout).1
  · have hlast : j-1+1=j := by omega
    obtain ⟨y,hy⟩ := hs (j-1) (by omega)
    have hout : (f (j-1+1)).motif = [x] := by rw [hlast]; exact hx
    exact (scalar_edge_colour (e (j-1) (by omega)) y x hy hout).1

-- Local visibility adapters copied from ScalarReturnedNormalForm and
-- ScalarFromProfile. No new carry or restart argument.
private def closedDynamics (p : Nat) (hp : 0 < p)
    (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0) : MotifDynamics p := by
  refine ⟨fun i => f i.val,
    fun i => if h : i.val+1 < p then ⟨i.val+1,h⟩ else ⟨0,hp⟩,?_⟩
  intro i
  dsimp only
  split
  · exact e i.val i.isLt
  · rename_i h
    have he : i.val+1 = p := by have hi := i.isLt; omega
    simpa only [he,hr] using e i.val i.isLt

private def capBound (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => capBound g n + g n

private theorem capBound_le (g : Nat → Nat) (n j : Nat) (hj : j < n) :
    g j ≤ capBound g n := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [capBound]
    by_cases h : j < n
    · have h' := ih h
      omega
    · have he : j = n := by omega
      subst j
      omega

/-- Cofinal forbidden blocks are a purely physical sufficient witness
against every late nonempty base-safe returned certificate. The block
label may vary between witnesses. No numeric attachment is substituted
for the literal original Word equality. -/
theorem no_returned_attachment_of_cofinal_forbidden_colour
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (hblocks : ∀ T H : Nat, ∃ t n a : Nat, ∃ xs ys : List Nat,
      T ≤ t ∧ H ≤ n ∧ (a = 18 ∨ (a % 2 ≠ 0 ∧ a ≠ 9)) ∧
      (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
        xs ++ (List.replicate n a ++ ys))
    (u p : Nat) (hp : 0 < p)
    (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0)
    (hs : ∀ j, j < p → noBadDFA.accepts ((f j).word 0))
    (hne : (f 0).motif ≠ []) (k : Nat)
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (f 0).word k) : False := by
  obtain ⟨g,k',d,hgr,hgs,hge,hcaps,hports,hscalar⟩ :=
    actual_profile_returned_scalar_normal_form
      q L threshold ha c hc u p hp f e hr hs hne k he
  let C := closedDynamics p hp g d hgr
  let v : Fin p := ⟨0,hp⟩
  have hentry : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (C.frame v).word k' := hge
  let size : Nat → Nat := fun j =>
    if j < p then (g j).left.length+(g j).right.length else 0
  let M := capBound size p
  obtain ⟨r,n,a,xs,ys,hur,hn,hbad,hw⟩ := hblocks u (M+1)
  let t := r-u
  let s := certificateState C v k' t
  let F := C.frame s.1
  have hF : F = g s.1.val := rfl
  obtain ⟨b,hb⟩ := hscalar s.1.val (Nat.le_of_lt s.1.isLt)
  have hmot : F.motif = [b] := by rw [hF]; exact hb
  have hcap : F.left.length+F.right.length ≤ M := by
    have hh := capBound_le size p s.1.val s.1.isLt
    simpa only [size,if_pos s.1.isLt,M,hF] using hh
  have hrow : iterPairs (iterPairs q L u).2 (iterPairs q L u).1 t =
      iterPairs q L r := by
    rw [iterPairs_restart,show u+t=r by dsimp [t]; omega]
  have hf := certificate_iterPairs_frame C v k'
    (iterPairs q L u).2 (iterPairs q L u).1
    (CarryHistory.iterPairs_admissible q L u ha) hentry t
  rw [hrow] at hf
  have hword : (F.word s.2).pairs = xs ++ (List.replicate n a ++ ys) :=
    (congrArg (fun w : Word => w.pairs) hf).symm.trans hw
  have hlen : F.motif.length = 1 := by simp [hmot]
  have hsize : F.left.length+F.right.length+F.motif.length ≤ n := by omega
  have hscalar' := frame_long_block_scalar F s.2 xs ys a n
    (by rw [hmot]; simp) hword hsize
  rw [hmot] at hscalar'
  have hab : b = a := by simpa [motifPower] using hscalar'
  have hc' := returned_scalar_colour p hp g d hgr hscalar s.1.val
    (Nat.le_of_lt s.1.isLt) b hb
  omega

private theorem runBlock (rs : List Run) (i : Nat) (hi : i < rs.length) :
    ∃ xs ys : List Nat, expand rs =
      xs ++ (List.replicate (rs.getD i (0,0)).2 (rs.getD i (0,0)).1 ++ ys) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    rcases r with ⟨a,n⟩
    cases i with
    | zero => exact ⟨[],expand rs,rfl⟩
    | succ i =>
      have hi' : i < rs.length := by simp only [List.length_cons] at hi; omega
      obtain ⟨xs,ys,h⟩ := ih i hi'
      refine ⟨List.replicate n a ++ xs,ys,?_⟩
      simp only [expand,List.getD_cons_succ,h,List.append_assoc]

private theorem run_label (rs : List Run) (j : Nat) :
    (rs.map Prod.fst).getD j 0 = (rs.getD j (0,0)).1 := by
  induction rs generalizing j with
  | nil => rfl
  | cons r rs ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih j

/-- The fixed infinite coordinate, not an unspecified stock chosen anew,
supplies arbitrarily late arbitrarily long blocks of its literal label. -/
theorem actual_infinite_colour_cofinal_blocks
    (q : Nat → Nat) (L threshold : Nat) (c : Candidate)
    (hc : ActualProfile q L threshold c)
    (i : Fin c.1.1.length) (hi : c.2 i = none) :
    ∀ T H : Nat, ∃ t n : Nat, ∃ xs ys : List Nat,
      T ≤ t ∧ H ≤ n ∧
      (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
        xs ++ (List.replicate n (c.1.1.getD i.val 0) ++ ys) := by
  intro T H
  let K := max T H
  obtain ⟨t,ht,hctrl,hfits⟩ := hc K
  change threshold+12 ≤ t ∧ (actualRuns q L t).map Prod.fst = c.1.1 ∧
    centerWord (rows q L t) (fullWidth q L t) = c.1.2 at hctrl
  let rs := actualRuns q L t
  have hlen : rs.length = c.1.1.length := by
    have h := congrArg List.length hctrl.2.1
    simpa only [List.length_map,rs] using h
  have hKi : K ≤ (rs.getD i.val (0,0)).2 := by
    have h := hfits i
    simpa only [hi,coordinateMatch,actualLengths,rs] using h
  have hil : i.val < rs.length := by rw [hlen]; exact i.isLt
  obtain ⟨xs,ys,hblock⟩ := runBlock rs i.val hil
  have hlabel : (rs.getD i.val (0,0)).1 = c.1.1.getD i.val 0 := by
    rw [← run_label rs i.val]
    exact congrArg (fun ws : List Nat => ws.getD i.val 0) hctrl.2.1
  rw [hlabel] at hblock
  have hs : Reduced rs ∧ expand rs =
      halfWord (rows q L t) (fullWidth q L t) := reducedRuns_spec _
  have hword : (foldPrefix (iterPairs q L t).1 (iterPairs q L t).2).pairs =
      halfWord (rows q L t) (fullWidth q L t) := rfl
  exact ⟨t,(rs.getD i.val (0,0)).2,xs,ys,
    Nat.le_trans (Nat.le_max_left T H) ht,
    Nat.le_trans (Nat.le_max_right T H) hKi,
    hword.trans (hs.2.symm.trans hblock)⟩

/-- A single forbidden infinite coordinate of one actual cofinal profile
excludes any late base-safe complete returned motif certificate. -/
theorem no_returned_attachment_of_forbidden_stock
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (i : Fin c.1.1.length) (hi : c.2 i = none)
    (hbad : c.1.1.getD i.val 0 = 18 ∨
      (c.1.1.getD i.val 0 % 2 ≠ 0 ∧ c.1.1.getD i.val 0 ≠ 9))
    (u p : Nat) (hp : 0 < p)
    (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j+1)))
    (hr : f p = f 0)
    (hs : ∀ j, j < p → noBadDFA.accepts ((f j).word 0))
    (hne : (f 0).motif ≠ []) (k : Nat)
    (he : foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 =
      (f 0).word k) : False := by
  apply no_returned_attachment_of_cofinal_forbidden_colour
    q L threshold ha c hc _ u p hp f e hr hs hne k he
  intro T H
  obtain ⟨t,n,xs,ys,ht,hn,hw⟩ :=
    actual_infinite_colour_cofinal_blocks q L threshold c hc i hi T H
  exact ⟨t,n,c.1.1.getD i.val 0,xs,ys,ht,hn,hbad,hw⟩

#print axioms scalar_edge_colour
#print axioms returned_scalar_colour
#print axioms no_returned_attachment_of_cofinal_forbidden_colour
#print axioms actual_infinite_colour_cofinal_blocks
#print axioms no_returned_attachment_of_forbidden_stock
end P196.OriginalMotifCofinalForbiddenColour
