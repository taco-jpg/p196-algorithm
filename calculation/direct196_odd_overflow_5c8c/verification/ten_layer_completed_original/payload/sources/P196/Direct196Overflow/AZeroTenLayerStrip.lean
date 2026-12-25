import P196.Direct196Overflow.AZeroTenLayerCertificate

/-!
Semantic consumer of the checked retained ten-layer frontiers.
All ten adjacent maps, all original initial states, the full fixed
prefixes, binary final columns, and the existing Route interval are kept.
-/
namespace Direct196Overflow.AZeroTenLayerStrip
open Agent107.FoldedTransducer (Transition emit initial)
open N152CarrySeparation.NeutralRunInverse (Route canHold tile tick)
open X07AdaptiveZeros.RegularInverseLanguage (interval)
set_option autoImplicit false
set_option Elab.async false

private theorem allows_prefix (p : List Nat) (i a : Nat)
    (h : i < p.length → a = p.getD i 0) :
    Allows (prefixSlot p i) a := by
  by_cases hi : i < p.length
  · simpa only [prefixSlot,if_pos hi,Allows] using h hi
  · simp only [prefixSlot,if_neg hi,Allows]

private theorem frontier_next (m b : Nat) (hc : Excluded m b)
    (i : Nat) (hi : i < 11) (s t : Node)
    (hs : s ∈ frontier m b i)
    (ht : t ∈ nexts (columnSpec m b i) s) :
    t ∈ frontier m b (i+1) := by
  have h := finite_table_closed m b hc i hi
  change ((frontier m b i).all fun s =>
    (nexts (columnSpec m b i) s).all fun t =>
      decide (t ∈ frontier m b (i+1))) = true at h
  have hnext := (List.all_eq_true.mp h) s hs
  exact of_decide_eq_true ((List.all_eq_true.mp hnext) t ht)

private theorem route_cons_choices (s t a : Nat) (w : List Nat)
    (hr : Route s (a :: w) t) :
    ∃ u, u ∈ routeChoices true s a ∧ Route u w t := by
  cases hr with
  | @hold s t w hc hr =>
      refine ⟨s,?_,hr⟩
      simp [routeChoices,AZeroFiveLayerStrip.routeNext,hc]
  | @move s t w hr =>
      refine ⟨tick s,?_,hr⟩
      simp [routeChoices,AZeroFiveLayerStrip.routeNext]

private theorem route_frontier (m b : Nat) (I : Nat → Nat)
    (path : Nat → Nat → Node)
    (hstep : ∀ i, i < 11 → ∀ s t,
      t ∈ routeChoices (columnSpec m b i).routeActive s (I i) →
      path i s ∈ frontier m b i →
      path (i+1) t ∈ frontier m b (i+1))
    (a n s t : Nat) (ha : 2 ≤ a) (hn : a+n ≤ 11)
    (hstop : a+n ≤ m+3)
    (hr : Route s (interval I a n) t)
    (hs : path a s ∈ frontier m b a) :
    path (a+n) t ∈ frontier m b (a+n) := by
  induction n generalizing a s with
  | zero =>
      change Route s [] t at hr
      cases hr
      simpa only [Nat.add_zero] using hs
  | succ n ih =>
      change Route s (I a :: interval I (a+1) n) t at hr
      obtain ⟨u,hu,htail⟩ := route_cons_choices s t (I a)
        (interval I (a+1) n) hr
      have hactive : (columnSpec m b a).routeActive = true := by
        simp [columnSpec,ha,show a < m+3 by omega]
      have hnext := hstep a (by omega) s u
        (by simpa only [hactive] using hu) hs
      have hend := ih (a:=a+1) (s:=u) (by omega) (by omega)
        (by omega) htail hnext
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hend

private theorem after_route_frontier (m b : Nat) (I : Nat → Nat)
    (path : Nat → Nat → Node)
    (hstep : ∀ i, i < 11 → ∀ s t,
      t ∈ routeChoices (columnSpec m b i).routeActive s (I i) →
      path i s ∈ frontier m b i →
      path (i+1) t ∈ frontier m b (i+1))
    (a n rho : Nat) (ha : m+3 ≤ a) (hn : a+n ≤ 11)
    (hs : path a rho ∈ frontier m b a) :
    path (a+n) rho ∈ frontier m b (a+n) := by
  induction n generalizing a with
  | zero => simpa only [Nat.add_zero] using hs
  | succ n ih =>
      have hactive : (columnSpec m b a).routeActive = false := by
        simp [columnSpec,show ¬a < m+3 by omega]
      have hnext := hstep a (by omega) rho rho
        (by simp [hactive,routeChoices]) hs
      have hend := ih (a:=a+1) (by omega) (by omega) hnext
      simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hend

/-- The five retained empty cases cannot arise from eleven coherent
columns of the ten ORIGINAL transducers. No centre assumption is needed. -/
theorem eleven_columns_impossible
    (m b finish : Nat)
    (R P L K J I H G F E D : Nat → Nat)
    (sR sP sL sK sJ sI sH sG sF sE : Nat → FState)
    (hcase : Excluded m b)
    (hR0 : sR 0 = initial 1)
    (hP0 : sP 0 = initial 1)
    (hL0 : sL 0 = initial 0)
    (hK0 : sK 0 = initial 0)
    (hJ0 : sJ 0 = initial 0)
    (hI0 : sI 0 = initial 0)
    (hH0 : sH 0 = initial 1)
    (hG0 : sG 0 = initial 0)
    (hF0 : sF 0 = initial 1)
    (hE0 : sE 0 = initial 0)
    (hRt : ∀ i, i < 11 → Transition (sR i) (R i) (sR (i+1)))
    (hPt : ∀ i, i < 11 → Transition (sP i) (P i) (sP (i+1)))
    (hLt : ∀ i, i < 11 → Transition (sL i) (L i) (sL (i+1)))
    (hKt : ∀ i, i < 11 → Transition (sK i) (K i) (sK (i+1)))
    (hJt : ∀ i, i < 11 → Transition (sJ i) (J i) (sJ (i+1)))
    (hIt : ∀ i, i < 11 → Transition (sI i) (I i) (sI (i+1)))
    (hHt : ∀ i, i < 11 → Transition (sH i) (H i) (sH (i+1)))
    (hGt : ∀ i, i < 11 → Transition (sG i) (G i) (sG (i+1)))
    (hFt : ∀ i, i < 11 → Transition (sF i) (F i) (sF (i+1)))
    (hEt : ∀ i, i < 11 → Transition (sE i) (E i) (sE (i+1)))
    (hRe : ∀ i, i < 11 → emit (sR i) (R i)
      (sR (i+1)).high = P i)
    (hPe : ∀ i, i < 11 → emit (sP i) (P i)
      (sP (i+1)).high = L i)
    (hLe : ∀ i, i < 11 → emit (sL i) (L i)
      (sL (i+1)).high = K i)
    (hKe : ∀ i, i < 11 → emit (sK i) (K i)
      (sK (i+1)).high = J i)
    (hJe : ∀ i, i < 11 → emit (sJ i) (J i)
      (sJ (i+1)).high = I i)
    (hIe : ∀ i, i < 11 → emit (sI i) (I i)
      (sI (i+1)).high = H i)
    (hHe : ∀ i, i < 11 → emit (sH i) (H i)
      (sH (i+1)).high = G i)
    (hGe : ∀ i, i < 11 → emit (sG i) (G i)
      (sG (i+1)).high = F i)
    (hFe : ∀ i, i < 11 → emit (sF i) (F i)
      (sF (i+1)).high = E i)
    (hEe : ∀ i, i < 11 → emit (sE i) (E i)
      (sE (i+1)).high = D i)
    (hRp : ∀ i, i < 3 → R i = ([9,9,11] : List Nat).getD i 0)
    (hPp : ∀ i, i < 3 → P i = ([10,9,1] : List Nat).getD i 0)
    (hLp : ∀ i, i < 4 → L i = ([1,0,11,3] : List Nat).getD i 0)
    (hKp : ∀ i, i < 4 → K i = ([2,1,2,7] : List Nat).getD i 0)
    (hJp : ∀ i, i < 4 → J i = ([4,2,4,14] : List Nat).getD i 0)
    (hIp : ∀ i, i < 4 → I i = ([8,4,9,9] : List Nat).getD i 0)
    (hHp : ∀ i, i < (hPrefix m b).length →
      H i = (hPrefix m b).getD i 0)
    (hGp : ∀ i, i < (gPrefix m b).length →
      G i = (gPrefix m b).getD i 0)
    (hFp : ∀ i, i < (fPrefix m b).length →
      F i = (fPrefix m b).getD i 0)
    (hEp : ∀ i, i < (ePrefix m b).length →
      E i = (ePrefix m b).getD i 0)
    (hDp : ∀ i, i < (dPrefix m b).length →
      D i = (dPrefix m b).getD i 0)
    (hbinary : ∀ i, i < 11 → D i = 0 ∨ D i = 11)
    (hroute : Route 1 (interval I 2 (m+1)) finish) : False := by
  have hm : m ≤ 7 := by
    rcases hcase with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  let path (i rho : Nat) : Node :=
    ⟨[sR i,sP i,sL i,sK i,sJ i,sI i,sH i,sG i,sF i,sE i],rho⟩
  have hstep : ∀ i, i < 11 → ∀ s t,
      t ∈ routeChoices (columnSpec m b i).routeActive s (I i) →
      path i s ∈ frontier m b i →
      path (i+1) t ∈ frontier m b (i+1) := by
    intro i hi s t ht hs
    apply frontier_next m b hcase i hi (path i s) (path (i+1) t) hs
    apply column_next_complete (columnSpec m b i) (path i s) (path (i+1) t)
      (R i) [P i,L i,K i,J i,I i,H i,G i,F i,E i,D i] (hRt i hi).1
    · change RawColumn
        [prefixSlot [9,9,11] i,prefixSlot [10,9,1] i,
         prefixSlot [1,0,11,3] i,prefixSlot [2,1,2,7] i,
         prefixSlot [4,2,4,14] i,prefixSlot [8,4,9,9] i,
         prefixSlot (hPrefix m b) i,prefixSlot (gPrefix m b) i,
         prefixSlot (fPrefix m b) i,prefixSlot (ePrefix m b) i,
         prefixSlot (dPrefix m b) i]
        [sR i,sP i,sL i,sK i,sJ i,sI i,sH i,sG i,sF i,sE i]
        [sR (i+1),sP (i+1),sL (i+1),sK (i+1),sJ (i+1),
         sI (i+1),sH (i+1),sG (i+1),sF (i+1),sE (i+1)]
        [R i,P i,L i,K i,J i,I i,H i,G i,F i,E i,D i]
      refine RawColumn.cons (allows_prefix [9,9,11] i (R i) (hRp i))
        (hRt i hi) (hRe i hi) ?_
      refine RawColumn.cons (allows_prefix [10,9,1] i (P i) (hPp i))
        (hPt i hi) (hPe i hi) ?_
      refine RawColumn.cons (allows_prefix [1,0,11,3] i (L i) (hLp i))
        (hLt i hi) (hLe i hi) ?_
      refine RawColumn.cons (allows_prefix [2,1,2,7] i (K i) (hKp i))
        (hKt i hi) (hKe i hi) ?_
      refine RawColumn.cons (allows_prefix [4,2,4,14] i (J i) (hJp i))
        (hJt i hi) (hJe i hi) ?_
      refine RawColumn.cons (allows_prefix [8,4,9,9] i (I i) (hIp i))
        (hIt i hi) (hIe i hi) ?_
      refine RawColumn.cons (allows_prefix (hPrefix m b) i (H i) (hHp i))
        (hHt i hi) (hHe i hi) ?_
      refine RawColumn.cons (allows_prefix (gPrefix m b) i (G i) (hGp i))
        (hGt i hi) (hGe i hi) ?_
      refine RawColumn.cons (allows_prefix (fPrefix m b) i (F i) (hFp i))
        (hFt i hi) (hFe i hi) ?_
      refine RawColumn.cons (allows_prefix (ePrefix m b) i (E i) (hEp i))
        (hEt i hi) (hEe i hi) ?_
      exact RawColumn.nil (prefixSlot (dPrefix m b) i) (D i)
        (allows_prefix (dPrefix m b) i (D i) (hDp i)) (hbinary i hi)
    · change t ∈ routeChoices (columnSpec m b i).routeActive s (I i)
      exact ht
  have hstart : path 0 1 ∈ frontier m b 0 := by
    change (⟨[sR 0,sP 0,sL 0,sK 0,sJ 0,sI 0,sH 0,sG 0,sF 0,sE 0],1⟩ : Node)
      ∈ [initialNode]
    rw [hR0,hP0,hL0,hK0,hJ0,hI0,hH0,hG0,hF0,hE0]
    exact List.mem_singleton.mpr rfl
  have hfirst := hstep 0 (by decide) 1 1
    (by simp [columnSpec,routeChoices]) hstart
  have hsecond := hstep 1 (by decide) 1 1
    (by simp [columnSpec,routeChoices]) hfirst
  have hmid : path (m+3) finish ∈ frontier m b (m+3) := by
    have h := route_frontier m b I path hstep 2 (m+1) 1 finish
      (by decide) (by omega) (by omega) hroute hsecond
    simpa only [show 2+(m+1)=m+3 by omega] using h
  have hend : path 11 finish ∈ frontier m b 11 := by
    have h := after_route_frontier m b I path hstep (m+3) (11-(m+3))
      finish (by omega) (by omega) hmid
    simpa only [show m+3+(11-(m+3))=11 by omega] using h
  rw [frontier_eleven_empty m b hcase] at hend
  exact List.not_mem_nil hend

#print axioms eleven_columns_impossible
end Direct196Overflow.AZeroTenLayerStrip
