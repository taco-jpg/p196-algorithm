import P196.Foundations.LychrelDigitSums

namespace P196.Research.Actual196OuterTenTemporalEntry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

/- Source293 is a local team scope, not execution authority.
   Every state is an exact iterated paired-column state of196.
   The seed and existing representation APIs receive zero new credit. -/

def SeedDigits : Nat → Nat :=
  fun i => ([6,9,1] : List Nat).getD i 0

def ActualWidth (t : Nat) : Nat :=
  (iterPairs (columnSum SeedDigits 3) 3 t).1

def ActualColumns (t i : Nat) : Nat :=
  (iterPairs (columnSum SeedDigits 3) 3 t).2 i

def ActualHead (t : Nat) : Nat := ActualColumns t 0

def ActualGrowth (t : Nat) : Nat :=
  carry (ActualColumns t) (ActualWidth t)

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem width_nongrowing (t : Nat) (hg : ActualGrowth t = 0) :
    ActualWidth (t+1) = ActualWidth t := by
  change nextWidth (ActualColumns t) (ActualWidth t) = ActualWidth t
  change carry (ActualColumns t) (ActualWidth t) = 0 at hg
  simp only [nextWidth, hg, if_true]

private theorem width_growing (t : Nat) (hg : ActualGrowth t = 1) :
    ActualWidth (t+1) = ActualWidth t + 1 := by
  change nextWidth (ActualColumns t) (ActualWidth t) = ActualWidth t + 1
  change carry (ActualColumns t) (ActualWidth t) = 1 at hg
  simp only [nextWidth, hg, Nat.one_ne_zero, if_false]

private theorem flat_head_preimages (a high low v : Nat)
    (_positive : 0 < a) (_high : high ≤ 1)
    (_last : (a+high)/10 = 0) (_first : low = a/10)
    (_row : v+10*low = 2*a+high) :
    (v=10 → a=5) ∧ (v=5 → a=2) ∧
    (v=2 → a=1) ∧ (v=1 → False) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro _value <;> omega

private theorem growing_head_preimages (a high low v : Nat)
    (_bound : a ≤ 18) (_high : high ≤ 1)
    (_last : (a+high)/10 = 1) (_first : low = a/10)
    (_row : v+10*low = a+1) :
    (v=10 → a=9) ∧ (v=5 → a=14) ∧
    (v=2 → a=11) ∧ (v=1 → a=10) := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro _value <;> omega

private theorem exact_head_preimages (t : Nat) :
    (ActualHead (t+1)=10 →
      ((ActualHead t=9 ∧ ActualGrowth t=1) ∨
       (ActualHead t=5 ∧ ActualGrowth t=0))) ∧
    (ActualHead (t+1)=5 →
      ((ActualHead t=14 ∧ ActualGrowth t=1) ∨
       (ActualHead t=2 ∧ ActualGrowth t=0))) ∧
    (ActualHead (t+1)=2 →
      ((ActualHead t=11 ∧ ActualGrowth t=1) ∨
       (ActualHead t=1 ∧ ActualGrowth t=0))) ∧
    (ActualHead (t+1)=1 → ActualHead t=10 ∧ ActualGrowth t=1) := by
  let q : Nat → Nat := ActualColumns t
  let N : Nat := ActualWidth t
  let a : Nat := ActualHead t
  let high : Nat := carry q (N-1)
  let low : Nat := carry q 1
  let g : Nat := ActualGrowth t
  let v : Nat := ActualHead (t+1)
  have hq : Admissible N q := actual_admissible t
  have positive : 0<a := hq.2.1
  have bounded : a≤18 := hq.2.2.1 0 hq.1
  have highBound : high≤1 := carry_bounded q N hq.2.2.1 (N-1) (Nat.sub_le _ _)
  have finalBound : g≤1 := carry_bounded q N hq.2.2.1 N (Nat.le_refl N)
  have first : low=a/10 := by
    change (a+0)/10=a/10
    rfl
  have last : (a+high)/10=g := by
    simpa only [Nat.sub_zero] using
      (folded_carry_transition q N 0 hq.1 hq.2.2.2.1).2.symm
  by_cases zero : g=0
  · have nongrowing : carry q N=0 := zero
    have raw := next_column_no_overflow q N 0 hq.1 hq.2.2.2.1 nongrowing
    have initial : carry q 0=0 := rfl
    have equation : v+10*low=2*a+high := by
      simpa only [Nat.zero_add,Nat.sub_zero,nongrowing,initial,Nat.add_zero] using raw
    have lastZero : (a+high)/10=0 := last.trans zero
    obtain ⟨ten,five,two,one⟩ :=
      flat_head_preimages a high low v positive highBound lastZero first equation
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      exact Or.inr ⟨ten h,zero⟩
    · intro h
      exact Or.inr ⟨five h,zero⟩
    · intro h
      exact Or.inr ⟨two h,zero⟩
    · intro h
      exact False.elim (one h)
  · have grow : g=1 := by omega
    have growing : carry q N=1 := grow
    have raw := next_column_overflow_outer q N hq.1 growing
    have equation : v+10*low=a+1 := raw
    have lastOne : (a+high)/10=1 := last.trans grow
    obtain ⟨ten,five,two,one⟩ :=
      growing_head_preimages a high low v bounded highBound lastOne first equation
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      exact Or.inl ⟨ten h,grow⟩
    · intro h
      exact Or.inl ⟨five h,grow⟩
    · intro h
      exact Or.inl ⟨two h,grow⟩
    · intro h
      exact ⟨one h,grow⟩

def OuterTenEntry (r : Nat) : Prop :=
  (∃ s : Nat,
    r=s+1 ∧ ActualHead s=9 ∧ ActualGrowth s=1 ∧
    ActualWidth r=ActualWidth s+1) ∨
  (∃ s : Nat,
    r=s+2 ∧ ActualHead s=14 ∧ ActualHead (s+1)=5 ∧
    ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
    ActualWidth r=ActualWidth s+1) ∨
  (∃ s : Nat,
    r=s+3 ∧ ActualHead s=11 ∧ ActualHead (s+1)=2 ∧ ActualHead (s+2)=5 ∧
    ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧ ActualGrowth (s+2)=0 ∧
    ActualWidth r=ActualWidth s+1)

def FourStepTenReturn (s : Nat) : Prop :=
  ActualHead s=10 ∧ ActualHead (s+1)=1 ∧ ActualHead (s+2)=2 ∧
  ActualHead (s+3)=5 ∧ ActualHead (s+4)=10 ∧
  ActualGrowth s=1 ∧ ActualGrowth (s+1)=0 ∧
  ActualGrowth (s+2)=0 ∧ ActualGrowth (s+3)=0 ∧
  ActualWidth (s+4)=ActualWidth s+1

private theorem width_two (s : Nat)
    (h0 : ActualGrowth s=1) (h1 : ActualGrowth (s+1)=0) :
    ActualWidth (s+2)=ActualWidth s+1 := by
  exact (width_nongrowing (s+1) h1).trans (width_growing s h0)

private theorem width_three (s : Nat)
    (h0 : ActualGrowth s=1) (h1 : ActualGrowth (s+1)=0)
    (h2 : ActualGrowth (s+2)=0) :
    ActualWidth (s+3)=ActualWidth s+1 := by
  exact (width_nongrowing (s+2) h2).trans (width_two s h0 h1)

private theorem width_four (s : Nat)
    (h0 : ActualGrowth s=1) (h1 : ActualGrowth (s+1)=0)
    (h2 : ActualGrowth (s+2)=0) (h3 : ActualGrowth (s+3)=0) :
    ActualWidth (s+4)=ActualWidth s+1 := by
  exact (width_nongrowing (s+3) h3).trans (width_three s h0 h1 h2)

private theorem first_route_or_return (t : Nat) (hten : ActualHead t=10) :
    OuterTenEntry t ∨ ∃ s : Nat, t=s+4 ∧ FourStepTenReturn s := by
  cases t with
  | zero =>
    exact False.elim ((by decide : ActualHead 0≠10) hten)
  | succ a =>
    rcases (exact_head_preimages a).1 hten with ⟨aNine,aGrow⟩ | ⟨aFive,aFlat⟩
    · exact Or.inl (Or.inl ⟨a,rfl,aNine,aGrow,width_growing a aGrow⟩)
    · cases a with
      | zero =>
        exact False.elim ((by decide : ActualHead 0≠5) aFive)
      | succ b =>
        rcases (exact_head_preimages b).2.1 aFive with ⟨bFourteen,bGrow⟩ | ⟨bTwo,bFlat⟩
        · exact Or.inl (Or.inr (Or.inl
            ⟨b,rfl,bFourteen,aFive,bGrow,aFlat,width_two b bGrow aFlat⟩))
        · cases b with
          | zero =>
            exact False.elim ((by decide : ActualHead 0≠2) bTwo)
          | succ c =>
            rcases (exact_head_preimages c).2.2.1 bTwo with ⟨cEleven,cGrow⟩ | ⟨cOne,cFlat⟩
            · exact Or.inl (Or.inr (Or.inr
                ⟨c,rfl,cEleven,bTwo,aFive,cGrow,bFlat,aFlat,
                  width_three c cGrow bFlat aFlat⟩))
            · cases c with
              | zero =>
                exact False.elim ((by decide : ActualHead 0≠1) cOne)
              | succ d =>
                obtain ⟨dTen,dGrow⟩ := (exact_head_preimages d).2.2.2 cOne
                exact Or.inr ⟨d,rfl,dTen,cOne,bTwo,aFive,hten,
                  dGrow,cFlat,bFlat,aFlat,width_four d dGrow cFlat bFlat aFlat⟩

private theorem four_step_join (s r count : Nat)
    (_old : s=r+4*count) : s+4=r+4*(count+1) := by omega

private theorem finite_temporal_descent (t : Nat) (hten : ActualHead t=10) :
    ∃ r count : Nat,
      t=r+4*count ∧ OuterTenEntry r ∧
      (∀ j, j≤count → ActualHead (r+4*j)=10) ∧
      (∀ j, j<count → FourStepTenReturn (r+4*j)) ∧
      ActualWidth t=ActualWidth r+count := by
  revert hten
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro hten
    rcases first_route_or_return t hten with entry | ⟨s,time,edge⟩
    · refine ⟨t,0,?_,entry,?_,?_,?_⟩
      · rfl
      · intro j hj
        have zero : j=0 := by omega
        subst j
        exact hten
      · intro j hj
        exact False.elim (Nat.not_lt_zero j hj)
      · exact (Nat.add_zero (ActualWidth t)).symm
    · have earlier : s<t := by omega
      obtain ⟨r,count,oldTime,entry,heads,edges,width⟩ := ih s earlier edge.1
      have newTime : t=r+4*(count+1) := time.trans (four_step_join s r count oldTime)
      refine ⟨r,count+1,newTime,entry,?_,?_,?_⟩
      · intro j hj
        by_cases previous : j≤count
        · exact heads j previous
        · have last : j=count+1 := by omega
          subst j
          rw [←newTime]
          exact hten
      · intro j hj
        by_cases previous : j<count
        · exact edges j previous
        · have last : j=count := by omega
          subst j
          rw [←oldTime]
          exact edge
      · have edgeWidth : ActualWidth (s+4)=ActualWidth s+1 :=
          edge.2.2.2.2.2.2.2.2.2
        calc
          ActualWidth t = ActualWidth (s+4) := congrArg ActualWidth time
          _ = ActualWidth s+1 := edgeWidth
          _ = (ActualWidth r+count)+1 := congrArg (fun x : Nat => x+1) width
          _ = ActualWidth r+(count+1) := Nat.add_assoc _ _ _

private theorem same_canonical_columns
    (n : Nat) (d e : Nat → Nat) (L : Nat)
    (hd : Canonical n d L) (he : Canonical n e L) :
    ∀ i : Nat, i < L → columnSum d L i = columnSum e L i := by
  have heq := value_injective d e L hd.2.1 he.2.1
    (hd.2.2.2.trans he.2.2.2.symm)
  intro i hi
  have hm : L - 1 - i < L := by omega
  simp only [columnSum, reflected, heq i hi, heq (L - 1 - i) hm]

theorem same_actual196_outer_ten_temporal_descent
    (t : Nat) (d : Nat → Nat) (W : Nat)
    (hc : Canonical (orbit 196 t) d W)
    (houter : columnSum d W 0=10) :
    ActualWidth t=W ∧
    (∀ i, i<W → ActualColumns t i=columnSum d W i) ∧
    (∀ u, u≤t → ∃ e : Nat → Nat,
      Canonical (orbit 196 u) e (ActualWidth u) ∧
      (∀ i, i<ActualWidth u →
        columnSum e (ActualWidth u) i=ActualColumns u i)) ∧
    (∀ u, u<t →
      ActualWidth (u+1)=nextWidth (ActualColumns u) (ActualWidth u) ∧
      (∀ i, i<ActualWidth (u+1) →
        ActualColumns (u+1) i=nextColumns (ActualColumns u) (ActualWidth u) i)) ∧
    (∃ r count : Nat,
      t=r+4*count ∧ OuterTenEntry r ∧
      (∀ j, j≤count → ActualHead (r+4*j)=10) ∧
      (∀ j, j<count → FourStepTenReturn (r+4*j)) ∧
      W=ActualWidth r+count ∧
      ((∀ u, u<t → ActualHead u≠10) → r=t ∧ count=0)) := by
  obtain ⟨e,represented,columns⟩ := actual_representation t
  have widthMatches : ActualWidth t=W :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) e (ActualWidth t) represented).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (orbit 196 t) d W hc)
  rw [widthMatches] at represented columns
  have currentRows : ∀ i, i<W → ActualColumns t i=columnSum d W i := by
    intro i hi
    exact (columns i hi).symm.trans
      (same_canonical_columns (orbit 196 t) e d W represented hc i hi)
  have hten : ActualHead t=10 := (currentRows 0 hc.1).trans houter
  obtain ⟨r,count,time,entry,heads,edges,width⟩ := finite_temporal_descent t hten
  refine ⟨widthMatches,currentRows,?_,?_,?_⟩
  · intro u _hu
    exact actual_representation u
  · intro u _hu
    refine ⟨rfl,?_⟩
    intro i _hi
    rfl
  · refine ⟨r,count,time,entry,heads,edges,widthMatches.symm.trans width,?_⟩
    intro first
    have originHead : ActualHead r=10 := by
      simpa only [Nat.mul_zero,Nat.add_zero] using heads 0 (Nat.zero_le count)
    by_cases same : r=t
    · refine ⟨same,?_⟩
      omega
    · have earlier : r<t := by omega
      exact False.elim (first r earlier originHead)

#check same_actual196_outer_ten_temporal_descent
#print axioms same_actual196_outer_ten_temporal_descent

end P196.Research.Actual196OuterTenTemporalEntry
