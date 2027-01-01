import P196.CarrySwitchOriginalPeriodicFamily
import P196.OriginalMotifSpatialPeriod

/-! An actual cofinal profile with two infinite reduced-run coordinates
supplies an arbitrarily long deep homogeneous block and a different
deep coefficient at the SAME original row. It excludes every late
finite nonempty motif attachment via the spatial-period successor.
The spatial-period import is currently source-only, not admitted.
No claim that literal196 has such a profile. -/
namespace P196.OriginalMotifTwoStockObstruction
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open P196.OriginalMotifCertificate P196.OriginalMotifPrefixCycle
open P196.OriginalMotifSpatialPeriod
open PaperThreeRun
open N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.CarrySwitchPhysicalEvolution
open N152CarrySeparation.CarrySwitchCofinalProfile
open N152CarrySeparation.CarrySwitchMaximalRuns
open N152CarrySeparation.CarrySwitchOriginalPeriodicFamily
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

private theorem run_length_le_expand (rs : List Run) (i : Nat)
    (hi : i < rs.length) :
    (rs.getD i (0,0)).2 ≤ (expand rs).length := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    rcases r with ⟨a,n⟩
    cases i with
    | zero =>
      change n ≤ (List.replicate n a ++ expand rs).length
      simp only [List.length_append,List.length_replicate]
      omega
    | succ i =>
      have hi' : i < rs.length := by
        simp only [List.length_cons] at hi
        omega
      have h := ih i hi'
      simp only [List.getD_cons_succ,expand,List.length_append,List.length_replicate]
      omega

/-- Two arbitrarily long distinct runs need not have different labels.
The immediate successor of the earlier long run has a different label,
and the later long run supplies its complete right-side reserve. -/
theorem two_long_runs_boundary (rs : List Run) (i j H : Nat)
    (hr : Reduced rs) (hH : 0 < H) (hij : i < j) (hj : j < rs.length)
    (hiH : H ≤ (rs.getD i (0,0)).2)
    (hjH : H ≤ (rs.getD j (0,0)).2) :
    ∃ xs ys : List Nat, ∃ a b u : Nat,
      expand rs = xs ++ (List.replicate u a ++ (b::ys)) ∧
      H ≤ u ∧ H ≤ (b::ys).length ∧ a ≠ b := by
  induction rs generalizing i j with
  | nil => simp at hj
  | cons r rs ih =>
    rcases r with ⟨a,n⟩
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j =>
        have hj' : j < rs.length := by
          simp only [List.length_cons] at hj
          omega
        have hlen := run_length_le_expand rs j hj'
        have hjH' : H ≤ (rs.getD j (0,0)).2 := by
          simpa only [List.getD_cons_succ] using hjH
        have hrest : H ≤ (expand rs).length := Nat.le_trans hjH' hlen
        have hn : H ≤ n := hiH
        cases ht : expand rs with
        | nil =>
          simp only [ht,List.length_nil] at hrest
          omega
        | cons b ys =>
          have hne : a ≠ b := by
            intro he
            apply hr.2.1
            rw [ht,he]
            rfl
          refine ⟨[],ys,a,b,n,?_,hn,?_,hne⟩
          · simp only [expand,List.nil_append,ht]
          · simpa only [ht] using hrest
    | succ i =>
      cases j with
      | zero => omega
      | succ j =>
        have hij' : i < j := by omega
        have hj' : j < rs.length := by
          simp only [List.length_cons] at hj
          omega
        have hiH' : H ≤ (rs.getD i (0,0)).2 := by
          simpa only [List.getD_cons_succ] using hiH
        have hjH' : H ≤ (rs.getD j (0,0)).2 := by
          simpa only [List.getD_cons_succ] using hjH
        obtain ⟨xs,ys,c,b,u,he,hu,hy,hne⟩ :=
          ih i j hr.2.2 hij' hj' hiH' hjH'
        refine ⟨List.replicate n a ++ xs,ys,c,b,u,?_,hu,hy,hne⟩
        simp only [expand,he,List.append_assoc]

-- Literal private list adapters from the independent spatial-period packet.
private theorem left_getD (xs ys : List Nat) (j : Nat)
    (h : j < xs.length) :
    (xs ++ ys).getD j 0 = xs.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left h]

private theorem shift_getD (xs ys : List Nat) (j : Nat) :
    (xs ++ ys).getD (xs.length+j) 0 = ys.getD j 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (x :: (xs ++ ys)).getD ((xs.length+1)+j) 0 = ys.getD j 0
    rw [show (xs.length+1)+j = (xs.length+j)+1 by omega]
    exact ih

private theorem replicate_getD (a n j : Nat) (hj : j < n) :
    (List.replicate n a).getD j 0 = a := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [List.replicate_succ]
    | succ j =>
      simpa only [List.replicate_succ,List.getD_cons_succ] using
        ih j (by omega)

private theorem half_getD (q : Nat → Nat) (L j : Nat) (hj : j < L/2) :
    (halfWord q L).getD j 0 = q j := by
  simp only [halfWord,coefficientWord,List.getD_eq_getElem?_getD,
    List.getElem?_ofFn,dif_pos hj,Option.getD_some]

/-- The concrete cofinal stock reserve gives exactly the late-row witness
needed by spatial periodicity. The two infinite positions are on the
SAME actual profile; neither fixed physical location nor different
stock labels are necessary. -/
theorem actual_two_stock_cofinal_blocks
    (q : Nat → Nat) (L threshold : Nat) (c : Candidate)
    (hc : ActualProfile q L threshold c)
    (i j : Fin c.1.1.length) (hij : i.val < j.val)
    (hi : c.2 i = none) (hj : c.2 j = none) :
    ∀ T m A B : Nat, 0 < m →
      ∃ t x y a : Nat, T ≤ t ∧ A ≤ x ∧
        x+m+B ≤ (iterPairs q L t).1/2 ∧
        A ≤ y ∧ y+B < (iterPairs q L t).1/2 ∧
        (∀ z, x ≤ z → z < x+m → (iterPairs q L t).2 z = a) ∧
        (iterPairs q L t).2 y ≠ a := by
  intro T m A B hm
  let H := A+B+m+1
  let K := max T H
  obtain ⟨t,ht,hctrl,hfits⟩ := hc K
  change threshold+12 ≤ t ∧ (actualRuns q L t).map Prod.fst = c.1.1 ∧
    centerWord (rows q L t) (fullWidth q L t) = c.1.2 at hctrl
  let rs := actualRuns q L t
  have hlen : rs.length = c.1.1.length := by
    have h := congrArg List.length hctrl.2.1
    simpa only [List.length_map,rs] using h
  have hs : Reduced rs ∧ expand rs =
      halfWord (rows q L t) (fullWidth q L t) :=
    reducedRuns_spec _
  have hKi : K ≤ (rs.getD i.val (0,0)).2 := by
    have h := hfits i
    simpa only [hi,coordinateMatch,actualLengths,rs] using h
  have hKj : K ≤ (rs.getD j.val (0,0)).2 := by
    have h := hfits j
    simpa only [hj,coordinateMatch,actualLengths,rs] using h
  have hHK : H ≤ K := Nat.le_max_right T H
  have hTH : T ≤ t := Nat.le_trans (Nat.le_max_left T H) ht
  have hjlen : j.val < rs.length := by rw [hlen]; exact j.isLt
  obtain ⟨xs,ys,a,b,u,he,hu,hy,hab⟩ :=
    two_long_runs_boundary rs i.val j.val H hs.1
      (by dsimp [H]; omega) hij hjlen
      (Nat.le_trans hHK hKi) (Nat.le_trans hHK hKj)
  have hword : halfWord (rows q L t) (fullWidth q L t) =
      xs ++ (List.replicate u a ++ (b::ys)) := hs.2.symm.trans he
  have hN : (iterPairs q L t).1/2 = xs.length+u+(b::ys).length := by
    have h := congrArg List.length hword
    simp only [halfWord,coefficientWord,List.length_ofFn,fullWidth,
      List.length_append,List.length_replicate] at h
    omega
  let x := xs.length+A
  let y := xs.length+u
  have hx : A ≤ x := by dsimp [x]; omega
  have hxroom : x+m+B ≤ (iterPairs q L t).1/2 := by
    dsimp [x,H] at hu hy ⊢
    omega
  have hyA : A ≤ y := by dsimp [y,H] at hu ⊢; omega
  have hyroom : y+B < (iterPairs q L t).1/2 := by
    dsimp [y,H] at hy ⊢
    omega
  refine ⟨t,x,y,a,hTH,hx,hxroom,hyA,hyroom,?_,?_⟩
  · intro z hz hz'
    have hzN : z < (iterPairs q L t).1/2 := by omega
    have hzsplit : z = xs.length+(z-xs.length) := by dsimp [x] at hz; omega
    have hzu : z-xs.length < u := by dsimp [x,H] at hz' hu; omega
    calc
      (iterPairs q L t).2 z =
          (halfWord (rows q L t) (fullWidth q L t)).getD z 0 :=
        (half_getD (rows q L t) (fullWidth q L t) z hzN).symm
      _ = (List.replicate u a ++ (b::ys)).getD (z-xs.length) 0 := by
        rw [hword]
        calc
          (xs ++ (List.replicate u a ++ (b::ys))).getD z 0 =
              (xs ++ (List.replicate u a ++ (b::ys))).getD
                (xs.length+(z-xs.length)) 0 := congrArg
                  (fun n => (xs ++ (List.replicate u a ++ (b::ys))).getD n 0) hzsplit
          _ = _ := shift_getD xs _ (z-xs.length)
      _ = (List.replicate u a).getD (z-xs.length) 0 :=
        left_getD _ _ _ (by simpa only [List.length_replicate] using hzu)
      _ = a := replicate_getD a u _ hzu
  · have hyN : y < (iterPairs q L t).1/2 := by omega
    have hcell : (iterPairs q L t).2 y = b := by
      calc
        (iterPairs q L t).2 y =
            (halfWord (rows q L t) (fullWidth q L t)).getD y 0 :=
          (half_getD (rows q L t) (fullWidth q L t) y hyN).symm
        _ = (List.replicate u a ++ (b::ys)).getD u 0 := by
          rw [hword]
          exact shift_getD xs _ u
        _ = (b::ys).getD 0 0 := by
          have h := shift_getD (List.replicate u a) (b::ys) 0
          simpa only [List.length_replicate,Nat.add_zero] using h
        _ = b := rfl
    rw [hcell]
    exact Ne.symm hab

/-- No literal late nonempty finite motif attachment on ANY admissible
original trajectory that has two distinct infinite coordinates in one
actual cofinal profile. This does not establish a two-stock profile for
196 or infer a DFA-to-motif extraction. -/
theorem no_late_motif_of_two_actual_stocks
    (q : Nat → Nat) (L threshold : Nat) (ha : Admissible L q)
    (c : Candidate) (hc : ActualProfile q L threshold c)
    (i j : Fin c.1.1.length) (hij : i.val < j.val)
    (hi : c.2 i = none) (hj : c.2 j = none)
    (u : Nat) {p : Nat} (C : MotifDynamics p) (v : Fin p) (k : Nat)
    (hnonempty : (C.frame v).motif ≠ []) :
    foldPrefix (iterPairs q L u).1 (iterPairs q L u).2 ≠
      (C.frame v).word k :=
  no_late_motif_of_cofinal_blocks q L ha
    (actual_two_stock_cofinal_blocks q L threshold c hc i j hij hi hj)
    u C v k hnonempty

#print axioms two_long_runs_boundary
#print axioms actual_two_stock_cofinal_blocks
#print axioms no_late_motif_of_two_actual_stocks
end P196.OriginalMotifTwoStockObstruction
