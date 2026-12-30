import P196.NeutralNineCap.ActualLocalResetCap
import P196.NeutralNineCap.LocalResetAbsorptionFamily
import P196.NeutralNineCap.AlternatingOverflowJointRank

/-! A complete finite-row lift of two original cap steps.
The row is literally a cap, three central cells, and its reverse.
The separate cap theorem supplies only its exact step equalities.
All global carries, widths, central cells, and reflected coefficients
below use the original nextColumns operation. No long alternating clock
or stabilized four-cycle premise is asserted. -/
namespace NeutralNineCap.UnboundedTrimActualRows
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent3
open NeutralNineCap.ActualLocalResetCap
open NeutralNineCap.LocalResetAbsorptionFamily
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

def mirrorWord (B : List Nat) (c m : Nat) : List Nat :=
  B ++ (List.replicate m c ++ B.reverse)

def mirrorRow (B : List Nat) (c m : Nat) : Nat→Nat :=
  fun i => (mirrorWord B c m).getD i 0

private theorem getD_append_left (A B : List Nat) (i : Nat)
    (hi : i<A.length) : (A++B).getD i 0=A.getD i 0 := by
  simpa only [List.getD_eq_getElem?_getD] using
    congrArg (fun x : Option Nat => x.getD 0)
      (List.getElem?_append_left (l₁:=A) (l₂:=B) hi)

private theorem getD_append_right (A B : List Nat) (i : Nat)
    (hi : A.length≤i) : (A++B).getD i 0=B.getD (i-A.length) 0 := by
  simpa only [List.getD_eq_getElem?_getD] using
    congrArg (fun x : Option Nat => x.getD 0)
      (List.getElem?_append_right (l₁:=A) (l₂:=B) hi)

private theorem getD_replicate (m c i : Nat) (hi : i<m) :
    (List.replicate m c).getD i 0=c := by
  simpa only [List.getD_eq_getElem?_getD,List.getElem?_replicate_of_lt hi]

private theorem mirror_length (B : List Nat) (c m : Nat) :
    (mirrorWord B c m).length=2*B.length+m := by
  simp only [mirrorWord,List.length_append,List.length_replicate,List.length_reverse]
  omega

private theorem mirror_left (B : List Nat) (c m i : Nat)
    (hi : i<B.length) : mirrorRow B c m i=B.getD i 0 := by
  exact getD_append_left B (List.replicate m c++B.reverse) i hi

private theorem mirror_middle (B : List Nat) (c m i : Nat)
    (hlo : B.length≤i) (hhi : i<B.length+m) :
    mirrorRow B c m i=c := by
  change (B++(List.replicate m c++B.reverse)).getD i 0=c
  rw [getD_append_right B _ i hlo,
    getD_append_left (List.replicate m c) B.reverse (i-B.length)
      (by simp only [List.length_replicate]; omega),
    getD_replicate m c (i-B.length) (by omega)]

private theorem mirror_symmetric (B : List Nat) (c m i : Nat)
    (hi : i<2*B.length+m) :
    mirrorRow B c m i=mirrorRow B c m (2*B.length+m-1-i) := by
  have hr : (mirrorWord B c m).reverse=mirrorWord B c m := by
    simp [mirrorWord,List.reverse_append,List.append_assoc]
  have he:=List.getElem?_reverse (l:=mirrorWord B c m)
    (i:=i) (by rw [mirror_length]; exact hi)
  rw [hr] at he
  simpa only [mirrorRow,List.getD_eq_getElem?_getD,mirror_length] using
    congrArg (fun x : Option Nat => x.getD 0) he

private theorem mirror_admissible (B : List Nat) (c m : Nat)
    (hk : 0<B.length) (hhead : 0<B.getD 0 0)
    (hB : ∀ x,x∈B→x≤18) (hc : c≤18) (heven : c%2=0) :
    Admissible (2*B.length+m) (mirrorRow B c m) := by
  have hbound : ∀ x,x∈mirrorWord B c m→x≤18 := by
    intro x hx
    simp only [mirrorWord,List.mem_append,List.mem_replicate,List.mem_reverse] at hx
    rcases hx with hx | ⟨_,hx⟩ | hx
    · exact hB x hx
    · simpa only [hx] using hc
    · exact hB x hx
  refine ⟨by omega,?_,?_,mirror_symmetric B c m,?_⟩
  · rw [mirror_left B c m 0 hk]
    exact hhead
  · intro i hi
    have hi' : i<(mirrorWord B c m).length := by
      rw [mirror_length]; exact hi
    have hm:=(hbound _ (List.getElem_mem hi'))
    simpa only [mirrorRow,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi'] using hm
  · intro i hi he
    have hlo : B.length≤i := by omega
    have hhi : i<B.length+m := by omega
    rw [mirror_middle B c m i hlo hhi]
    exact heven

private theorem slice_length (q : Nat→Nat) (a n : Nat) :
    (rowSlice q a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [rowSlice,List.length_cons,ih]

private theorem slice_getD (q : Nat→Nat) (a n i : Nat) (hi : i<n) :
    (rowSlice q a n).getD i 0=q (a+i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp only [rowSlice,List.getD_cons_zero,Nat.add_zero]
    | succ i =>
      rw [rowSlice,List.getD_cons_succ,ih (a+1) i (by omega)]
      congr 1
      omega

private theorem slice_eq_of_getD (q : Nat→Nat) (a : Nat) (B : List Nat)
    (h : ∀ i,i<B.length→q (a+i)=B.getD i 0) :
    rowSlice q a B.length=B := by
  induction B generalizing a with
  | nil => rfl
  | cons x xs ih =>
    change q a :: rowSlice q (a+1) xs.length=x::xs
    apply congrArg2 List.cons
    · simpa only [List.getD_cons_zero,Nat.add_zero] using h 0 (by simp)
    · apply ih
      intro i hi
      have he:=h (i+1) (by simpa using Nat.succ_lt_succ hi)
      rw [List.getD_cons_succ] at he
      simpa only [show a+(i+1)=(a+1)+i by omega] using he

private theorem mirror_prefix (B : List Nat) (c m : Nat) :
    rowSlice (mirrorRow B c m) 0 B.length=B := by
  apply slice_eq_of_getD
  intro i hi
  simpa only [Nat.zero_add] using mirror_left B c m i hi

private theorem prefix_read (q : Nat→Nat) (n : Nat) (B : List Nat)
    (h : rowSlice q 0 n=B) (i : Nat) (hi : i<n) :
    q i=B.getD i 0 := by
  have he:=congrArg (fun w : List Nat => w.getD i 0) h
  rw [slice_getD q 0 n i hi] at he
  simpa only [Nat.zero_add] using he

/-- Original trim removes precisely a final string of bulk cells. -/
private theorem trim_suffix (c : Nat) (w : List Nat) :
    ∃ m,w=Charge.trim c w++List.replicate m c := by
  have hd (v : List Nat) :
      ∃ m,v=List.replicate m c++v.dropWhile (fun x=>x==c) := by
    induction v with
    | nil => exact ⟨0,rfl⟩
    | cons x xs ih =>
      by_cases hx : x=c
      · subst x
        obtain ⟨m,hm⟩:=ih
        refine ⟨m+1,?_⟩
        simpa [List.replicate_succ,List.cons_append,List.dropWhile_cons] using
          congrArg (List.cons c) hm
      · exact ⟨0,by simp [List.dropWhile_cons,hx]⟩
  obtain ⟨m,hm⟩:=hd w.reverse
  refine ⟨m,?_⟩
  simpa only [Charge.trim,List.reverse_reverse,List.reverse_append,
    List.reverse_replicate] using congrArg List.reverse hm

private theorem prefix_of_trim (q : Nat→Nat) (n c : Nat) (B : List Nat)
    (h : Charge.trim c (rowSlice q 0 n)=B) :
    rowSlice q 0 n=B++List.replicate (n-B.length) c := by
  obtain ⟨m,hm⟩:=trim_suffix c (rowSlice q 0 n)
  rw [h] at hm
  have hl:=congrArg List.length hm
  simp only [slice_length,List.length_append,List.length_replicate] at hl
  have he : m=n-B.length := by omega
  simpa only [he] using hm

private theorem symmetric_ext (W : Nat) (q r : Nat→Nat)
    (hq : ∀ i,i<W→q i=q (W-1-i))
    (hr : ∀ i,i<W→r i=r (W-1-i))
    (hh : ∀ i,i<W→2*i<W→q i=r i) :
    ∀ i,i<W→q i=r i := by
  intro i hi
  by_cases hc : 2*i<W
  · exact hh i hi hc
  · have hj : W-1-i<W := by omega
    have hjh : 2*(W-1-i)<W := by omega
    exact (hq i hi).trans ((hh (W-1-i) hj hjh).trans (hr i hi).symm)

private theorem slice_eq_mirror (q : Nat→Nat) (B : List Nat) (c m : Nat)
    (he : ∀ i,i<2*B.length+m→q i=mirrorRow B c m i) :
    rowSlice q 0 (2*B.length+m)=mirrorWord B c m := by
  rw [← mirror_length B c m]
  apply slice_eq_of_getD
  intro i hi
  simpa only [Nat.zero_add,mirrorRow] using
    he i (by rw [←mirror_length B c m]; exact hi)

def sourceWidth (n : Nat) : Nat := 8*n+17
def sourceRow (n : Nat) : Nat→Nat := mirrorRow (sourceCap n) 6 3
def middleRow (n : Nat) : Nat→Nat := mirrorRow (middleCap n) 12 3
def finalRow (n : Nat) : Nat→Nat := mirrorRow finalCap 6 (8*n+8)

/-- The complete original two-step coefficient orbit of the family.
The two list equalities include every central and reflected cell.
All three global clocks and both overflow-dependent widths are derived. -/
theorem actual_two_rows (n : Nat) :
    let W:=sourceWidth n
    let q:=sourceRow n
    let Q:=nextColumns q W
    let R:=nextColumns Q W
    Admissible W q ∧ carry q W=0 ∧ nextWidth q W=W ∧
    rowSlice Q 0 W=mirrorWord (middleCap n) 12 3 ∧
    (∀ i,i<W→Q i=middleRow n i) ∧
    Admissible W Q ∧ carry Q W=1 ∧ nextWidth Q W=W+1 ∧
    rowSlice R 0 (W+1)=mirrorWord finalCap 6 (8*n+8) ∧
    (∀ i,i<W+1→R i=finalRow n i) ∧
    Admissible (W+1) R ∧ carry R (W+1)=0 := by
  let k:=4*n+7
  let W:=sourceWidth n
  let q:=sourceRow n
  let Q:=nextColumns q W
  let R:=nextColumns Q W
  change Admissible W q ∧ carry q W=0 ∧ nextWidth q W=W ∧
    rowSlice Q 0 W=mirrorWord (middleCap n) 12 3 ∧
    (∀ i,i<W→Q i=middleRow n i) ∧
    Admissible W Q ∧ carry Q W=1 ∧ nextWidth Q W=W+1 ∧
    rowSlice R 0 (W+1)=mirrorWord finalCap 6 (8*n+8) ∧
    (∀ i,i<W+1→R i=finalRow n i) ∧
    Admissible (W+1) R ∧ carry R (W+1)=0
  obtain ⟨hstep6,hstep12,_,_,_,hBlen,hElen,hDlen⟩:=
    arbitrary_growing_absorption n
  have hBbound:=(family_bounds n).1
  have hk : 7≤k := by dsimp [k]; omega
  have hkv : k=4*n+7 := rfl
  have hW : W=2*k+3 := by dsimp [W,sourceWidth,k]; omega
  have hBk : (sourceCap n).length=k := hBlen
  have hEk : (middleCap n).length=k := hElen
  have hBW : 2*(sourceCap n).length+3=W := by omega
  have hEW : 2*(middleCap n).length+3=W := by omega
  have hRW : 2*finalCap.length+(8*n+8)=W+1 := by
    rw [hDlen]
    dsimp [W,sourceWidth]
    omega
  have hB0 : (sourceCap n).getD 0 0=8 := rfl
  have hE0 : (middleCap n).getD 0 0=17 := rfl
  have hAq : Admissible W q := by
    have h:=mirror_admissible (sourceCap n) 6 3
      (by omega) (by rw [hB0]; omega) hBbound (by omega) (by rfl)
    simpa only [hBW] using h
  have hpB : rowSlice q 0 k=sourceCap n := by
    simpa only [hBk] using mirror_prefix (sourceCap n) 6 3
  have hq0 : q 0=8 :=
    (mirror_left (sourceCap n) 6 3 0 (by omega)).trans hB0
  have hqk : q k=6 := mirror_middle (sourceCap n) 6 3 k (by omega) (by omega)
  have hqk1 : q (k+1)=6 :=
    mirror_middle (sourceCap n) 6 3 (k+1) (by omega) (by omega)
  have hflat : carry q W=0 :=
    NormalizationBridge.outer_small_no_overflow q W hAq (by rw [hq0])
  have hwidth : nextWidth q W=W := by simp only [nextWidth,hflat,ite_true]
  have hAQ : Admissible W Q := by
    simpa only [hwidth] using NormalizationBridge.admissible_next q W hAq
  have hcap:=actual_local_reset_cap_step W q hAq k 6 (by omega)
    (Or.inl rfl) hqk hqk1
  rw [hpB,hstep6] at hcap
  change (12,middleCap n)=(12,Charge.trim 12 (rowSlice Q 0 (k+1))) at hcap
  have htrim : Charge.trim 12 (rowSlice Q 0 (k+1))=middleCap n :=
    (congrArg Prod.snd hcap).symm
  have hpQ : rowSlice Q 0 (k+1)=middleCap n++[12] := by
    simpa [hEk] using prefix_of_trim Q (k+1) 12 (middleCap n) htrim
  have hQ0 : Q 0=17 := by
    rw [prefix_read Q (k+1) _ hpQ 0 (by omega),
      getD_append_left (middleCap n) [12] 0 (by omega),hE0]
  have hcq : carry q (k+1)=0 := by
    have hb:=carry_bounded q W hAq.2.2.1 k (by omega)
    change (q k+carry q k)/10=0
    rw [hqk]
    omega
  have hQmid : Q (k+1)=12 := by
    have he:=folded_emission_no_overflow q W (k+1) (by omega)
      hAq.2.2.2.1 hflat
    rw [show W-1-(k+1)=k+1 by omega,hqk1,hcq] at he
    exact he
  have hQeq : ∀ i,i<W→Q i=middleRow n i := by
    apply symmetric_ext W Q (middleRow n)
    · exact hAQ.2.2.2.1
    · intro i hi
      simpa only [hEW] using mirror_symmetric (middleCap n) 12 3 i (by omega)
    · intro i hi hhalf
      have hib : i≤k+1 := by omega
      by_cases hip : i<k+1
      · rw [prefix_read Q (k+1) _ hpQ i hip]
        by_cases hie : i<k
        · rw [getD_append_left (middleCap n) [12] i (by omega)]
          exact (mirror_left (middleCap n) 12 3 i (by omega)).symm
        · have hei : i=k := by omega
          subst i
          rw [getD_append_right (middleCap n) [12] k (by omega),
            show k-(middleCap n).length=0 by omega]
          exact (mirror_middle (middleCap n) 12 3 k (by omega) (by omega)).symm
      · have hei : i=k+1 := by omega
        subst i
        rw [hQmid]
        exact (mirror_middle (middleCap n) 12 3 (k+1) (by omega) (by omega)).symm
  have hQfull : rowSlice Q 0 W=mirrorWord (middleCap n) 12 3 := by
    simpa only [hEW] using slice_eq_mirror Q (middleCap n) 12 3
      (fun i hi=>hQeq i (by omega))
  have hpE : rowSlice Q 0 k=middleCap n := by
    rw [←hEk]
    apply slice_eq_of_getD
    intro i hi
    have he:=hQeq i (by omega)
    simpa only [Nat.zero_add] using
      he.trans (mirror_left (middleCap n) 12 3 i hi)
  have hQk : Q k=12 :=
    (hQeq k (by omega)).trans (mirror_middle (middleCap n) 12 3 k (by omega) (by omega))
  have hQk2 : Q (k+2)=12 :=
    (hQeq (k+2) (by omega)).trans
      (mirror_middle (middleCap n) 12 3 (k+2) (by omega) (by omega))
  have hgrow : carry Q W=1 := by
    have hb:=carry_bounded Q W hAQ.2.2.1 (W-1) (by omega)
    have he:=(folded_carry_transition Q W 0 hAQ.1 hAQ.2.2.2.1).2
    simp only [Nat.sub_zero,hQ0] at he
    omega
  have hwidthQ : nextWidth Q W=W+1 := by
    simp only [nextWidth,hgrow,Nat.one_ne_zero,ite_false]
  have hAR : Admissible (W+1) R := by
    simpa only [hwidthQ] using NormalizationBridge.admissible_next Q W hAQ
  have hcap2:=actual_local_reset_cap_step W Q hAQ k 12 (by omega)
    (Or.inr rfl) hQk hQmid
  rw [hpE,hstep12] at hcap2
  change (6,finalCap)=(6,Charge.trim 6 (rowSlice R 0 (k+1))) at hcap2
  have htrim2 : Charge.trim 6 (rowSlice R 0 (k+1))=finalCap :=
    (congrArg Prod.snd hcap2).symm
  have hpR : rowSlice R 0 (k+1)=finalCap++List.replicate (4*n+3) 6 := by
    have hn : k+1-finalCap.length=4*n+3 := by omega
    simpa only [hn] using prefix_of_trim R (k+1) 6 finalCap htrim2
  have hcQ1 : carry Q (k+1)=1 := by
    have hb:=carry_bounded Q W hAQ.2.2.1 k (by omega)
    change (Q k+carry Q k)/10=1
    rw [hQk]
    omega
  have hcQ2 : carry Q (k+2)=1 := by
    change (Q (k+1)+carry Q (k+1))/10=1
    rw [hQmid,hcQ1]
  have hRmid : R (k+1)=6 := by
    have he:=folded_emission_overflow Q W (k+1) (by omega) hgrow
    rw [show W-(k+1)=k+2 by omega] at he
    simpa only [extended,if_pos (show k+2<W by omega),output,
      hQmid,hQk2,hcQ1,hcQ2] using he
  have hReq : ∀ i,i<W+1→R i=finalRow n i := by
    apply symmetric_ext (W+1) R (finalRow n)
    · exact hAR.2.2.2.1
    · intro i hi
      simpa only [hRW] using mirror_symmetric finalCap 6 (8*n+8) i (by omega)
    · intro i hi hhalf
      have hib : i≤k+1 := by omega
      by_cases hip : i<k+1
      · rw [prefix_read R (k+1) _ hpR i hip]
        by_cases hid : i<finalCap.length
        · rw [getD_append_left finalCap _ i hid]
          exact (mirror_left finalCap 6 (8*n+8) i hid).symm
        · have hlo : finalCap.length≤i := by omega
          rw [getD_append_right finalCap _ i hlo,
            getD_replicate (4*n+3) 6 (i-finalCap.length) (by omega)]
          exact (mirror_middle finalCap 6 (8*n+8) i hlo (by omega)).symm
      · have hei : i=k+1 := by omega
        subst i
        rw [hRmid]
        exact (mirror_middle finalCap 6 (8*n+8) (k+1) (by omega) (by omega)).symm
  have hRfull : rowSlice R 0 (W+1)=mirrorWord finalCap 6 (8*n+8) := by
    simpa only [hRW] using slice_eq_mirror R finalCap 6 (8*n+8)
      (fun i hi=>hReq i (by omega))
  have hR0 : R 0=8 := by
    rw [hReq 0 (by omega),mirror_left finalCap 6 (8*n+8) 0 (by rw [hDlen]; omega)]
    rfl
  have hlast : carry R (W+1)=0 :=
    NormalizationBridge.outer_small_no_overflow R (W+1) hAR (by rw [hR0])
  exact ⟨hAq,hflat,hwidth,hQfull,hQeq,hAQ,hgrow,hwidthQ,hRfull,hReq,hAR,hlast⟩

/-- This is a genuine local flat/growing pair, with its actual reflected
ports. Its initial joint pair lies on the displayed four-cycle, but its
successor is (12,13), not the required (13,5). Thus the local 010 clock
does not provide the stabilized four-cycle successor premise. -/
theorem actual_pair_not_stabilized (n : Nat) :
    let W:=sourceWidth n
    let q:=sourceRow n
    let Q:=nextColumns q W
    let R:=nextColumns Q W
    (q 1,q 2)=(12,9) ∧
    carry q (W-1)=1 ∧ carry q (W-3)=0 ∧ carry Q (W-3)=0 ∧
    (R 1,R 2)=(12,13) ∧
    (R 1,R 2)=NeutralNineCap.AlternatingOverflowJointStep.jointStep
      (q 1) (q 2) (carry q (W-3)) (carry Q (W-3)) ∧
    (R 1,R 2)≠NeutralNineCap.AlternatingOverflowJointRank.cycleNext (q 1,q 2) := by
  let W:=sourceWidth n
  let q:=sourceRow n
  let Q:=nextColumns q W
  let R:=nextColumns Q W
  change (q 1,q 2)=(12,9) ∧
    carry q (W-1)=1 ∧ carry q (W-3)=0 ∧ carry Q (W-3)=0 ∧
    (R 1,R 2)=(12,13) ∧
    (R 1,R 2)=NeutralNineCap.AlternatingOverflowJointStep.jointStep
      (q 1) (q 2) (carry q (W-3)) (carry Q (W-3)) ∧
    (R 1,R 2)≠NeutralNineCap.AlternatingOverflowJointRank.cycleNext (q 1,q 2)
  obtain ⟨hAq,hflat,_,_,hQeq,hAQ,hgrow,_,_,hReq,_,_⟩:=actual_two_rows n
  have hW : 17≤W := by dsimp [W,sourceWidth]; omega
  have hBlen : (sourceCap n).length=4*n+7 :=
    (arbitrary_growing_absorption n).2.2.2.2.2.1
  have hElen : (middleCap n).length=4*n+7 :=
    (arbitrary_growing_absorption n).2.2.2.2.2.2.1
  have hq0 : q 0=8 := by
    rw [mirror_left (sourceCap n) 6 3 0 (by rw [hBlen]; omega)]
    rfl
  have hq1 : q 1=12 := by
    rw [mirror_left (sourceCap n) 6 3 1 (by rw [hBlen]; omega)]
    rfl
  have hq2 : q 2=9 := by
    rw [mirror_left (sourceCap n) 6 3 2 (by rw [hBlen]; omega)]
    rfl
  have hq3 : q 3=0 := by
    rw [mirror_left (sourceCap n) 6 3 3 (by rw [hBlen]; omega)]
    rfl
  have hQ3 : Q 3=2 := by
    rw [hQeq 3 (by omega),
      mirror_left (middleCap n) 12 3 3 (by rw [hElen]; omega)]
    rfl
  have hR1 : R 1=12 := by
    rw [hReq 1 (by omega),mirror_left finalCap 6 (8*n+8) 1 (by simp [finalCap])]
    rfl
  have hR2 : R 2=13 := by
    rw [hReq 2 (by omega),mirror_left finalCap 6 (8*n+8) 2 (by simp [finalCap])]
    rfl
  have hback : carry q (W-1)=1 := by
    have hb:=carry_bounded q W hAq.2.2.1 (W-1-1) (by omega)
    have he:=(folded_carry_transition q W 1 (by omega) hAq.2.2.2.1).2
    rw [hq1] at he
    omega
  have hu : carry q (W-3)=0 := by
    have hb:=carry_bounded q W hAq.2.2.1 (W-1-3) (by omega)
    have he:=(folded_carry_transition q W 3 (by omega) hAq.2.2.2.1).2
    rw [hq3] at he
    omega
  have hv : carry Q (W-3)=0 := by
    have hb:=carry_bounded Q W hAQ.2.2.1 (W-1-3) (by omega)
    have he:=(folded_carry_transition Q W 3 (by omega) hAQ.2.2.2.1).2
    rw [hQ3] at he
    omega
  have hjoint:=NeutralNineCap.AlternatingOverflowJointStep.actual_pair_joint_step
    W q hAq hq0 (by rw [hq1]; omega) hback hflat hgrow
  refine ⟨by rw [hq1,hq2],hback,hu,hv,by rw [hR1,hR2],hjoint,?_⟩
  rw [hq1,hq2,hR1,hR2]
  change (12,13)≠(13,5)
  intro he
  have hx:=congrArg Prod.fst he
  omega

#print axioms actual_two_rows
#print axioms actual_pair_not_stabilized
end NeutralNineCap.UnboundedTrimActualRows


/-! General one-stock transfer. The entire preceding family source is
preserved verbatim. The new result is one original step only; its stock
lower bound may be zero, so it does not assert repeated reset readiness. -/
namespace NeutralNineCap.UnboundedTrimActualRows
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Agent3
open NeutralNineCap.ActualLocalResetCap
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

private theorem one_stock_reset_carry
    (W : Nat) (q : Nat→Nat) (hAd : Admissible W q)
    (c j : Nat) (hj : j<W) (hc : c=6 ∨ c=12) (hcell : q j=c) :
    carry q (j+1)=c/10 := by
  have hb:=carry_bounded q W hAd.2.2.1 j (by omega)
  change (q j+carry q j)/10=c/10
  rw [hcell]
  rcases hc with rfl|rfl <;> omega

/-- The protected flat interval runs from k+1 to k+m-2. -/
private theorem one_stock_flat_middle
    (B : List Nat) (c m : Nat) (hc : c=6 ∨ c=12) (hm : 2≤m)
    (hAd : Admissible (2*B.length+m) (mirrorRow B c m))
    (hflat : carry (mirrorRow B c m) (2*B.length+m)=0)
    (i : Nat) (hlo : B.length+1≤i) (hhi : i<B.length+m-1) :
    nextColumns (mirrorRow B c m) (2*B.length+m) i=
      2*(c-9*(c/10)) := by
  let W:=2*B.length+m
  let q:=mirrorRow B c m
  have hW : W=2*B.length+m := rfl
  have hqi : q i=c:=mirror_middle B c m i (by omega) (by omega)
  have hprev : q (i-1)=c:=
    mirror_middle B c m (i-1) (by omega) (by omega)
  have hci : carry q i=c/10 := by
    have h:=one_stock_reset_carry W q hAd c (i-1) (by omega) hc hprev
    simpa only [show i-1+1=i by omega] using h
  have hother : q (W-2-i)=c:=
    mirror_middle B c m (W-2-i) (by omega) (by omega)
  have hcr : carry q (W-1-i)=c/10 := by
    have h:=one_stock_reset_carry W q hAd c (W-2-i) (by omega) hc hother
    simpa only [show W-2-i+1=W-1-i by omega] using h
  have he:=folded_emission_no_overflow q W i (by omega) hAd.2.2.2.1 hflat
  rw [hqi,hci,hcr] at he
  rcases hc with rfl|rfl <;> exact he

/-- The protected growing interval runs from k+1 to k+m-1. -/
private theorem one_stock_growing_middle
    (B : List Nat) (c m : Nat) (hc : c=6 ∨ c=12) (hm : 2≤m)
    (hAd : Admissible (2*B.length+m) (mirrorRow B c m))
    (hgrow : carry (mirrorRow B c m) (2*B.length+m)=1)
    (i : Nat) (hlo : B.length+1≤i) (hhi : i<B.length+m) :
    nextColumns (mirrorRow B c m) (2*B.length+m) i=
      2*(c-9*(c/10)) := by
  let W:=2*B.length+m
  let q:=mirrorRow B c m
  have hW : W=2*B.length+m := rfl
  have hqi : q i=c:=mirror_middle B c m i (by omega) (by omega)
  have hprev : q (i-1)=c:=
    mirror_middle B c m (i-1) (by omega) (by omega)
  have hci : carry q i=c/10 := by
    have h:=one_stock_reset_carry W q hAd c (i-1) (by omega) hc hprev
    simpa only [show i-1+1=i by omega] using h
  have hother : q (W-1-i)=c:=
    mirror_middle B c m (W-1-i) (by omega) (by omega)
  have hcr : carry q (W-i)=c/10 := by
    have h:=one_stock_reset_carry W q hAd c (W-1-i) (by omega) hc hother
    simpa only [show W-1-i+1=W-i by omega] using h
  have hreflect : q (W-i)=c:=
    mirror_middle B c m (W-i) (by omega) (by omega)
  have he:=folded_emission_overflow q W i (by omega) hgrow
  have he' : nextColumns q W i=
      (c+c/10)%10+(c+c/10)%10 := by
    simpa only [extended,if_pos (show W-i<W by omega),output,
      hqi,hci,hreflect,hcr] using he
  rcases hc with rfl|rfl <;> exact he'

/-- A trimmed prefix, protected center, and original symmetry determine
every in-width coefficient, including a possibly empty stock. -/
private theorem one_stock_reconstruct
    (N a : Nat) (q : Nat→Nat) (B : List Nat) (c : Nat)
    (hcap : B.length≤a) (hfit : 2*a≤N)
    (hs : ∀ i,i<N→q i=q (N-1-i))
    (hp : rowSlice q 0 a=B++List.replicate (a-B.length) c)
    (hstock : ∀ i,a≤i→i<N-a→q i=c) :
    ∀ i,i<N→q i=mirrorRow B c (N-2*B.length) i := by
  have htotal : 2*B.length+(N-2*B.length)=N := by omega
  apply symmetric_ext N q (mirrorRow B c (N-2*B.length))
  · exact hs
  · intro i hi
    simpa only [htotal] using
      mirror_symmetric B c (N-2*B.length) i (by omega)
  · intro i hi hhalf
    by_cases hia : i<a
    · rw [prefix_read q a _ hp i hia]
      by_cases hiB : i<B.length
      · rw [getD_append_left B _ i hiB]
        exact (mirror_left B c (N-2*B.length) i hiB).symm
      · have hlo : B.length≤i := by omega
        rw [getD_append_right B _ i hlo,
          getD_replicate (a-B.length) c (i-B.length) (by omega)]
        exact (mirror_middle B c (N-2*B.length) i hlo (by omega)).symm
    · rw [hstock i (by omega) (by omega)]
      exact (mirror_middle B c (N-2*B.length) i (by omega) (by omega)).symm

/-- Exact one-step balance for an arbitrary admissible symmetric row
with one stock of at least two 6 or 12 cells. No cap nonemptiness,
canonical trimming, future clock, or all-time stock premise is added.
The final pointwise equality is restricted to the actual new width. -/
theorem one_stock_transfer
    (B : List Nat) (c m : Nat) (hc : c=6 ∨ c=12) (hm : 2≤m)
    (hAd : Admissible (2*B.length+m) (mirrorRow B c m)) :
    let W:=2*B.length+m
    let q:=mirrorRow B c m
    let g:=carry q W
    let c':=(Charge.step c B).1
    let B':=(Charge.step c B).2
    let N:=W+g
    let m':=N-2*B'.length
    (g=0 ∨ g=1) ∧ (c'=6 ∨ c'=12) ∧
    nextWidth q W=N ∧ B'.length≤B.length+1 ∧
    m'=m-2+g+2*(B.length+1-B'.length) ∧ m-2+g≤m' ∧
    Admissible N (nextColumns q W) ∧
    rowSlice (nextColumns q W) 0 N=mirrorWord B' c' m' ∧
    (∀ i,i<N→nextColumns q W i=mirrorRow B' c' m' i) := by
  let k:=B.length
  let W:=2*B.length+m
  let q:=mirrorRow B c m
  let Q:=nextColumns q W
  let g:=carry q W
  let c':=(Charge.step c B).1
  let B':=(Charge.step c B).2
  let N:=W+g
  let m':=N-2*B'.length
  let a:=k+1
  let d:=2*(c-9*(c/10))
  change (g=0 ∨ g=1) ∧ (c'=6 ∨ c'=12) ∧
    nextWidth q W=N ∧ B'.length≤B.length+1 ∧
    m'=m-2+g+2*(B.length+1-B'.length) ∧ m-2+g≤m' ∧
    Admissible N Q ∧ rowSlice Q 0 N=mirrorWord B' c' m' ∧
    (∀ i,i<N→Q i=mirrorRow B' c' m' i)
  have hk : k=B.length := rfl
  have hW : W=2*k+m := rfl
  have ha : a=k+1 := rfl
  have hN : N=W+g := rfl
  have hgBound : g≤1:=carry_bounded q W hAd.2.2.1 W (Nat.le_refl W)
  have hgCases : g=0 ∨ g=1 := by omega
  have hwidth : nextWidth q W=N := by
    rcases hgCases with hz|ho
    · have hz' : carry q W=0:=hz
      simp only [nextWidth,hz',ite_true,N,hz,Nat.add_zero]
    · have ho' : carry q W=1:=ho
      simp only [nextWidth,ho',Nat.one_ne_zero,ite_false,N,ho]
  have hAQ : Admissible N Q := by
    simpa only [hwidth] using NormalizationBridge.admissible_next q W hAd
  have hqk : q k=c:=mirror_middle B c m k (by omega) (by omega)
  have hqk1 : q (k+1)=c:=
    mirror_middle B c m (k+1) (by omega) (by omega)
  have hpB : rowSlice q 0 k=B:=mirror_prefix B c m
  have hcap:=actual_local_reset_cap_step W q hAd k c (by omega) hc hqk hqk1
  rw [hpB] at hcap
  have hc' : c'=d:=congrArg Prod.fst hcap
  have hB' : B'=Charge.trim d (rowSlice Q 0 a):=congrArg Prod.snd hcap
  have htrim : Charge.trim c' (rowSlice Q 0 a)=B' := by
    rw [hc']
    exact hB'.symm
  have hp : rowSlice Q 0 a=B'++List.replicate (a-B'.length) c':=
    prefix_of_trim Q a c' B' htrim
  have hlen:=congrArg List.length hp
  simp only [slice_length,List.length_append,List.length_replicate] at hlen
  have hcaplen : B'.length≤a := by omega
  have hfit : 2*a≤N := by omega
  have htotal : 2*B'.length+m'=N := by
    dsimp only [m']
    omega
  have hbalance : m'=m-2+g+2*(B.length+1-B'.length) := by
    dsimp only [m']
    omega
  have hstocklen : m-2+g≤m' := by omega
  have hbulk : c'=6 ∨ c'=12 := by
    rw [hc']
    dsimp only [d]
    rcases hc with rfl|rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  have hstock : ∀ i,a≤i→i<N-a→Q i=c' := by
    intro i hlo hhi
    rw [hc']
    rcases hgCases with hz|ho
    · exact one_stock_flat_middle B c m hc hm hAd hz i (by omega) (by omega)
    · exact one_stock_growing_middle B c m hc hm hAd ho i (by omega) (by omega)
  have heq : ∀ i,i<N→Q i=mirrorRow B' c' m' i:=
    one_stock_reconstruct N a Q B' c' hcaplen hfit hAQ.2.2.2.1 hp hstock
  have hfull : rowSlice Q 0 N=mirrorWord B' c' m' := by
    simpa only [htotal] using
      slice_eq_mirror Q B' c' m' (fun i hi=>heq i (by omega))
  exact ⟨hgCases,hbulk,hwidth,by omega,hbalance,hstocklen,hAQ,hfull,heq⟩

#print axioms one_stock_transfer
end NeutralNineCap.UnboundedTrimActualRows
