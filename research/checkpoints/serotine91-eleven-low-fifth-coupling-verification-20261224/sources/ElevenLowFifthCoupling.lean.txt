import P196.Direct196Nongrowth.ActualElevenLowClock10100111

/-! Three SAME incoming transitions share reflected carries at the next column.
This source remains uncompiled until its exact original native receipt. -/
namespace P196.Direct196Nongrowth.ElevenLowFifthCoupling
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem next_agrees
    (n : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical n e W) (hd : Canonical (step n) d L) :
    nextWidth (columnSum e W) W = L ∧
      ∀ i, i < L → nextColumns (columnSum e W) W i = columnSum d L i := by
  let q := columnSum e W
  obtain ⟨f,hf,hrep⟩ := representation_next n e q W he (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f d (nextWidth q W) L hf hd
  refine ⟨hw,?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hcols i (by omega))

private theorem five_coordinates (q : Nat → Nat) (a b c d e : Nat)
    (h : wordPrefix q 5 = [a,b,c,d,e]) :
    q 0 = a ∧ q 1 = b ∧ q 2 = c ∧ q 3 = d ∧ q 4 = e := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · have hx := congrArg (fun w : List Nat => w.getD 0 0) h
    change q 0 = a at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 1 0) h
    change q 1 = b at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 2 0) h
    change q 2 = c at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 3 0) h
    change q 3 = d at hx
    exact hx
  · have hx := congrArg (fun w : List Nat => w.getD 4 0) h
    change q 4 = e at hx
    exact hx

theorem physical_three_step_forced_fifth
    (k j c b : Nat → Nat) (K : Nat)
    (hk : Admissible K k) (hj : Admissible K j)
    (hc : Admissible (K+1) c) (hK : 6 ≤ K)
    (hk0 : carry k K = 0) (hj1 : carry j K = 1)
    (hc0 : carry c (K+1) = 0)
    (hkj : ∀ i, i < K → nextColumns k K i = j i)
    (hjc : ∀ i, i < K+1 → nextColumns j K i = c i)
    (hcb : ∀ i, i < K+1 → nextColumns c (K+1) i = b i)
    (hkp : wordPrefix k 5 = [6,13,13,10,14])
    (hjp : wordPrefix j 5 = [13,7,8,2,9])
    (hcp : wordPrefix c 5 = [4,11,15,10,11]) :
    1 ≤ j 5 ∧ 10 ≤ c 5 ∧ b 4 = 4 := by
  obtain ⟨kv0,kv1,kv2,kv3,kv4⟩ := five_coordinates k 6 13 13 10 14 hkp
  obtain ⟨jv0,jv1,jv2,jv3,jv4⟩ := five_coordinates j 13 7 8 2 9 hjp
  obtain ⟨cv0,cv1,cv2,cv3,cv4⟩ := five_coordinates c 4 11 15 10 11 hcp
  have kl4 : carry k 4 = 1 := by simp [carry,kv0,kv1,kv2,kv3]
  have kl5 : carry k 5 = 1 := by
    change (k 4 + carry k 4) / 10 = 1
    rw [kv4,kl4]
  have kb5le := carry_bounded k K hk.2.2.1 (K-5) (Nat.sub_le K 5)
  have kb6le := carry_bounded k K hk.2.2.1 (K-6) (Nat.sub_le K 6)
  have kb4eq := (folded_carry_transition k K 4 (by omega) hk.2.2.2.1).2
  have ik4 : K-1-4 = K-5 := by omega
  rw [ik4,kv4] at kb4eq
  have kb4 : carry k (K-4) = 1 := by omega
  have e4 := next_column_no_overflow k K 4 (by omega) hk.2.2.2.1 hk0
  rw [hkj 4 (by omega),jv4,kv4,kl4,kl5,kb4,ik4] at e4
  have kb5 : carry k (K-5) = 0 := by omega
  have kb5eq := (folded_carry_transition k K 5 (by omega) hk.2.2.2.1).2
  have ik5 : K-1-5 = K-6 := by omega
  rw [ik5,kb5] at kb5eq
  have kfive : k 5 + carry k (K-6) ≤ 9 := by omega
  have e5 := next_column_no_overflow k K 5 (by omega) hk.2.2.2.1 hk0
  rw [hkj 5 (by omega),kl5,kb5,ik5] at e5
  have jpositive : 1 ≤ j 5 := by
    by_cases hsmall : k 5 ≤ 8
    · have kl6 : carry k 6 = 0 := by
        change (k 5 + carry k 5) / 10 = 0
        rw [kl5]
        omega
      rw [kl6] at e5
      omega
    · have kfive9 : k 5 = 9 := by omega
      have kl6 : carry k 6 = 1 := by
        change (k 5 + carry k 5) / 10 = 1
        rw [kfive9,kl5]
      rw [kl6] at e5
      omega
  have jl4 : carry j 4 = 0 := by simp [carry,jv0,jv1,jv2,jv3]
  have jl5 : carry j 5 = 0 := by
    change (j 4 + carry j 4) / 10 = 0
    rw [jv4,jl4]
  have jb4le := carry_bounded j K hj.2.2.1 (K-4) (Nat.sub_le K 4)
  have jb5le := carry_bounded j K hj.2.2.1 (K-5) (Nat.sub_le K 5)
  have jb3eq := (folded_carry_transition j K 3 (by omega) hj.2.2.2.1).2
  have ij3 : K-1-3 = K-4 := by omega
  rw [ij3,jv3] at jb3eq
  have jb3 : carry j (K-3) = 0 := by omega
  have g4 := next_column_overflow_interior j K 4
    (by decide) (by omega) hj.2.2.2.1 hj1
  have ij4 : K-4+1 = K-3 := by omega
  rw [hjc 4 (by omega),cv4,jv4,jv3,jl4,jl5,ij4,jb3] at g4
  have jb4 : carry j (K-4) = 0 := by omega
  have jb4eq := (folded_carry_transition j K 4 (by omega) hj.2.2.2.1).2
  rw [ik4,jv4,jb4] at jb4eq
  have jb5 : carry j (K-5) = 0 := by omega
  have jb5eq := (folded_carry_transition j K 5 (by omega) hj.2.2.2.1).2
  rw [ik5,jb5] at jb5eq
  have jfive : j 5 ≤ 9 := by omega
  have jl6 : carry j 6 = 0 := by
    change (j 5 + carry j 5) / 10 = 0
    rw [jl5]
    omega
  have g5 := next_column_overflow_interior j K 5
    (by decide) (by omega) hj.2.2.2.1 hj1
  have ij5 : K-5+1 = K-4 := by omega
  rw [hjc 5 (by omega),jv4,jl5,jl6,ij5,jb4,jb5] at g5
  have cfive : 10 ≤ c 5 := by omega
  have cl4 : carry c 4 = 1 := by simp [carry,cv0,cv1,cv2,cv3]
  have cl5 : carry c 5 = 1 := by
    change (c 4 + carry c 4) / 10 = 1
    rw [cv4,cl4]
  have cfivele := hc.2.2.1 5 (by omega)
  have cb6le := carry_bounded c (K+1) hc.2.2.1
    ((K+1)-6) (Nat.sub_le (K+1) 6)
  have cb5eq := (folded_carry_transition c (K+1) 5
    (by omega) hc.2.2.2.1).2
  have ic5 : K+1-1-5 = K+1-6 := by omega
  rw [ic5] at cb5eq
  have cb5 : carry c (K+1-5) = 1 := by omega
  have cb4eq := (folded_carry_transition c (K+1) 4
    (by omega) hc.2.2.2.1).2
  have ic4 : K+1-1-4 = K+1-5 := by omega
  rw [ic4,cv4,cb5] at cb4eq
  have cb4 : carry c (K+1-4) = 1 := by omega
  have eC4 := next_column_no_overflow c (K+1) 4
    (by omega) hc.2.2.2.1 hc0
  rw [hcb 4 (by omega),cv4,cl4,cl5,cb4,ic4,cb5] at eC4
  exact ⟨jpositive,cfive,by omega⟩

private theorem checked_low_c :
    ActualElevenTwoRankRefinedClock00111.retainedTriples.all
      (fun p => decide (p.1.getD 1 0 = 7 →
        p.2.2 = [4,11,15,10,11])) = true := by
  decide

private theorem checked_low_a :
    ActualElevenTwoRankRefinedClock00111.retainedQuadruples.all
      (fun p => decide (p.2.1.getD 1 0 = 7 →
        p.2.2.1.getD 4 0 = 4 → 13 ≤ p.1.getD 4 0)) = true := by
  decide

theorem actual196_low_fifth_coupling
    (t : Nat) (c b f a e d : Nat → Nat) (C B U V W L r : Nat)
    (hc : Canonical (orbit 196 (t-5)) c C)
    (hb : Canonical (orbit 196 (t-4)) b B)
    (hf : Canonical (orbit 196 (t-3)) f U)
    (ha : Canonical (orbit 196 (t-2)) a V)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L)
    (hL : 6 ≤ L) (hr0 : 5 ≤ r) (hr1 : r ≤ 8)
    (hcurrent : [columnSum d L 0,columnSum d L 1,columnSum d L 2,
      columnSum d L 3,columnSum d L 4] = [1,7,15,11,r]) :
    (columnSum f U 1 = 7 →
      6 ≤ r ∧ columnSum b B 4 = 4 ∧ 10 ≤ columnSum c C 5) ∧
    (r = 5 → columnSum f U 1 = 16 ∧ columnSum f U 2 = 13) := by
  have hrefined := ActualElevenTwoRankRefinedClock00111.actual196_incoming_clock00111_two_rank_refined
    t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
  obtain ⟨hprev,htrip,hquad,_hf3,hcases⟩ := hrefined
  have hlow : columnSum f U 1 = 7 →
      6 ≤ r ∧ columnSum b B 4 = 4 ∧ 10 ≤ columnSum c C 5 := by
    intro hf7
    have hbase := ActualElevenLowClock10100111.actual196_low_clock10100111
      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent
    obtain ⟨hL15,p,k,j,P,K,J,_hp,hk,hj,_hP10,hK10,_hJ10,hJK,hKP,hLP,
      _hpp,hkp,hjp,_hp1,hk0,hj1,_hclock8⟩ := hbase.2 hf7
    have hprevCopy := hprev
    obtain ⟨hfirst,holder,hLC,_hclock5,_hquadOld⟩ := hprevCopy
    obtain ⟨_hC6,_hB6,_hUB,hBC,hc0,_hb0,_hf18,_hb9,_hc4,_htripleOld⟩ := holder
    have hCK : C = K+1 := by omega
    have hBK : B = K+1 := by omega
    have hcpImp := of_decide_eq_true ((List.all_eq_true.mp checked_low_c)
      (wordPrefix (columnSum f U) 5,wordPrefix (columnSum b B) 5,
        wordPrefix (columnSum c C) 5) htrip)
    change columnSum f U 1 = 7 →
      wordPrefix (columnSum c C) 5 = [4,11,15,10,11] at hcpImp
    have hcp := hcpImp hf7
    obtain ⟨v,N,hv,_hlo,hhi⟩ := DecimalWidthGrowth.numeric196_width_bounds t
    have hLN : L = N :=
      (DecimalPrefixObstruction.canonical_columns_agree (orbit 196 t) d v L N hd hv).1
    have ht23 : 23 ≤ t := by omega
    have hjStep : Canonical (step (orbit 196 (t-7))) j J := by
      change Canonical (orbit 196 (t-7+1)) j J
      simpa only [show t-7+1 = t-6 by omega] using hj
    have hcStep : Canonical (step (orbit 196 (t-6))) c C := by
      change Canonical (orbit 196 (t-6+1)) c C
      simpa only [show t-6+1 = t-5 by omega] using hc
    have hbStep : Canonical (step (orbit 196 (t-5))) b B := by
      change Canonical (orbit 196 (t-5+1)) b B
      simpa only [show t-5+1 = t-4 by omega] using hb
    have hkjRaw := (next_agrees (orbit 196 (t-7)) k j K J hk hjStep).2
    have hjcRaw := (next_agrees (orbit 196 (t-6)) j c J C hj hcStep).2
    have hcbRaw := (next_agrees (orbit 196 (t-5)) c b C B hc hbStep).2
    have hkj : ∀ i, i < K →
        nextColumns (columnSum k K) K i = columnSum j J i := by
      intro i hi
      exact hkjRaw i (by omega)
    have hjc : ∀ i, i < K+1 →
        nextColumns (columnSum j J) K i = columnSum c C i := by
      intro i hi
      simpa only [hJK] using (hjcRaw i (by omega))
    have hcb : ∀ i, i < K+1 →
        nextColumns (columnSum c C) (K+1) i = columnSum b B i := by
      intro i hi
      simpa only [hCK] using (hcbRaw i (by omega))
    have hadmK : Admissible K (columnSum k K) :=
      NormalizationBridge.canonical_admissible (orbit 196 (t-7)) k K hk
    have hadmJ : Admissible K (columnSum j J) := by
      simpa only [hJK] using
        (NormalizationBridge.canonical_admissible (orbit 196 (t-6)) j J hj)
    have hadmC : Admissible (K+1) (columnSum c C) := by
      simpa only [hCK] using
        (NormalizationBridge.canonical_admissible (orbit 196 (t-5)) c C hc)
    have hjGrow : carry (columnSum j J) K = 1 := by
      simpa only [hJK] using hj1
    have hcNG : carry (columnSum c C) (K+1) = 0 := by
      simpa only [hCK] using hc0
    obtain ⟨_hjPositive,hcSixth,hbFourth⟩ :=
      physical_three_step_forced_fifth
        (columnSum k K) (columnSum j J) (columnSum c C) (columnSum b B)
        K hadmK hadmJ hadmC (by omega) hk0 hjGrow hcNG hkj hjc hcb hkp hjp hcp
    have hlowA := of_decide_eq_true ((List.all_eq_true.mp checked_low_a)
      (wordPrefix (columnSum a V) 5,wordPrefix (columnSum f U) 5,
        wordPrefix (columnSum b B) 5,wordPrefix (columnSum c C) 5) hquad)
    change columnSum f U 1 = 7 → columnSum b B 4 = 4 →
      13 ≤ columnSum a V 4 at hlowA
    have ha4 : columnSum a V 4 = r+7 := by
      have hx := congrArg (fun w : List Nat => w.getD 4 0) hfirst.2.1
      change columnSum a V 4 = r+7 at hx
      exact hx
    have ha13 := hlowA hf7 hbFourth
    exact ⟨by omega,hbFourth,hcSixth⟩
  refine ⟨hlow,?_⟩
  intro hr5
  rcases hcases with hseven | hsixteen
  · have hge := (hlow hseven.1).1
    omega
  · exact hsixteen

#print axioms physical_three_step_forced_fifth
#print axioms actual196_low_fifth_coupling

end P196.Direct196Nongrowth.ElevenLowFifthCoupling
