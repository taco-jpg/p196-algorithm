import P196.Direct196Nongrowth.OuterOne1715NeighborFifth
namespace P196.Direct196Nongrowth.OuterOne1715NeighborSixth
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.OuterOne1715NeighborFifth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem quotient_stable (x l c : Nat) (hx : x ≤ 18)
    (hl : l ≤ 1) (hc : c ≤ 1) (hne : x ≠ 9) :
    (x+l)/10 = (x+c)/10 := by
  by_cases hsmall : x < 9
  · have ha : x+l < 10 := by omega
    have hb : x+c < 10 := by omega
    rw [Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb]
  · have hlarge : 10 ≤ x := by omega
    have ha : (x+l)/10 = 1 := by omega
    have hb : (x+c)/10 = 1 := by omega
    rw [ha,hb]

private theorem delay_identity (w v a l x b c : Nat)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14)
    (hvlo : w ≤ v+8) (hvhi : v < w)
    (hx : x ≤ 18) (hb : b ≤ 1) (hc : c ≤ 1)
    (hcarry : b = (x+c)/10)
    (hsource : (a+9=w ∧ l=0) ∨ (a=w ∧ l=1))
    (hem : v = (x+l)%10 + (a+b)%10) :
    (x+l)/10 = b ∧ (x+c)%10+w+b = v+9+c := by
  rcases hsource with ⟨ha,hl⟩ | ⟨ha,hl⟩
  · subst l
    have hsmall : a+b < 10 := by omega
    rw [Nat.mod_eq_of_lt hsmall] at hem
    have hne : x ≠ 9 := by
      intro heq
      rw [heq] at hem
      omega
    have hlow : (x+0)/10 = b :=
      (quotient_stable x 0 c hx (by decide) hc hne).trans hcarry.symm
    have hm := Nat.mod_add_div (x+0) 10
    have hn := Nat.mod_add_div (x+c) 10
    rw [hlow] at hm
    rw [← hcarry] at hn
    exact ⟨hlow, by omega⟩
  · subst l
    have hdiv : (a+b)/10 = 1 := by omega
    have hd := Nat.mod_add_div (a+b) 10
    rw [hdiv] at hd
    have hne : x ≠ 9 := by
      intro heq
      rw [heq] at hem
      omega
    have hlow : (x+1)/10 = b :=
      (quotient_stable x 1 c hx (by decide) hc hne).trans hcarry.symm
    have hm := Nat.mod_add_div (x+1) 10
    have hn := Nat.mod_add_div (x+c) 10
    rw [hlow] at hm
    rw [← hcarry] at hn
    exact ⟨hlow, by omega⟩

theorem output_prefix_1715_neighbor_sixth_bounds
    (q : Nat → Nat) (L w v : Nat)
    (ha : Admissible L q) (hN : 4 ≤ nextWidth q L)
    (h0 : nextColumns q L 0 = 1) (h1 : nextColumns q L 1 = 7)
    (h2 : nextColumns q L 2 = 15) (h3 : nextColumns q L 3 = w)
    (h4 : nextColumns q L 4 = v)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14)
    (hvlo : w ≤ v+8) (hvhi : v < w) :
    carry q L = 1 ∧ 7 ≤ L ∧ carry q 5 = carry q (L-4) ∧
      extended q L (L-5)+w+carry q (L-4) = v+9+carry q (L-5) ∧
      v+8 ≤ w+nextColumns q L 5 ∧ w+nextColumns q L 5 ≤ v+19 := by
  obtain ⟨hg,hL,_,_,_,hsource,_,_⟩ :=
    output_prefix_1715_neighbor_fifth_bounds q L w ha hN h0 h1 h2 h3 hwlo hwhi
  have hi3 : 3 < L := by omega
  have hi4 : 4 < L := by omega
  have hi5 : 5 < L := by omega
  have hb4 := carry_bounded q L ha.2.2.1 (L-4) (Nat.sub_le L 4)
  have hb5 := carry_bounded q L ha.2.2.1 (L-5) (Nat.sub_le L 5)
  have hx := ha.2.2.1 4 hi4
  have hidx3 : L-1-3 = L-4 := by omega
  have hidx4 : L-1-4 = L-5 := by omega
  have hdelay4 := folded_delay_update q L 3 hi3 ha.2.2.2.1
  rw [hidx3] at hdelay4
  change extended q L (L-4) = (q 3+carry q (L-4))%10 at hdelay4
  have hem4 := folded_emission_overflow q L 4 hi4 hg
  rw [h4,hdelay4] at hem4
  have hcarry := (folded_carry_transition q L 4 hi4 ha.2.2.2.1).2
  rw [hidx4] at hcarry
  obtain ⟨hlow,hidentity⟩ := delay_identity w v (q 3) (carry q 4) (q 4)
    (carry q (L-4)) (carry q (L-5)) hwlo hwhi hvlo hvhi hx hb4 hb5
    hcarry hsource hem4
  have hlow5 : carry q 5 = carry q (L-4) := hlow
  have hdelay5 := folded_delay_update q L 4 hi4 ha.2.2.2.1
  rw [hidx4] at hdelay5
  change extended q L (L-5) = (q 4+carry q (L-5))%10 at hdelay5
  have hid : extended q L (L-5)+w+carry q (L-4) =
      v+9+carry q (L-5) := by
    rw [hdelay5]
    exact hidentity
  have hem5 := folded_emission_overflow q L 5 hi5 hg
  have hmod : (q 5+carry q 5)%10 ≤ 9 :=
    Nat.le_of_lt_succ (Nat.mod_lt _ (by decide : 0 < 10))
  exact ⟨hg,hL,hlow5,hid,by omega,by omega⟩

theorem canonical_prefix_1715_neighbor_sixth_bounds
    (n : Nat) (d e : Nat → Nat) (W N w v : Nat)
    (hsource : Canonical n d W) (htarget : Canonical (step n) e N)
    (hN : 4 ≤ N) (h0 : columnSum e N 0 = 1) (h1 : columnSum e N 1 = 7)
    (h2 : columnSum e N 2 = 15) (h3 : columnSum e N 3 = w)
    (h4 : columnSum e N 4 = v)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14)
    (hvlo : w ≤ v+8) (hvhi : v < w) :
    8 ≤ N ∧ v+8 ≤ w+columnSum e N 5 ∧ w+columnSum e N 5 ≤ v+19 := by
  have hwide := (canonical_prefix_1715_neighbor_fifth_bounds n d e W N w
    hsource htarget hN h0 h1 h2 h3 hwlo hwhi).1
  let q := columnSum d W
  have ha : Admissible W q :=
    NormalizationBridge.canonical_admissible n d W hsource
  obtain ⟨f,hf,hrep⟩ := representation_next n d q W hsource (fun _ _ => rfl)
  obtain ⟨hw,hcols⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (step n) f e (nextWidth q W) N hf htarget
  have hagree (i : Nat) (hi : i < N) :
      nextColumns q W i = columnSum e N i :=
    (hrep i (by omega)).symm.trans (hcols i (by omega))
  have hz : nextColumns q W 0 = 1 := by rw [hagree 0 (by omega),h0]
  have hone : nextColumns q W 1 = 7 := by rw [hagree 1 (by omega),h1]
  have htwo : nextColumns q W 2 = 15 := by rw [hagree 2 (by omega),h2]
  have hthree : nextColumns q W 3 = w := by rw [hagree 3 (by omega),h3]
  have hfour : nextColumns q W 4 = v := by rw [hagree 4 (by omega),h4]
  obtain ⟨_,_,_,_,hlo,hhi⟩ := output_prefix_1715_neighbor_sixth_bounds
    q W w v ha (by omega) hz hone htwo hthree hfour hwlo hwhi hvlo hvhi
  refine ⟨hwide,?_,?_⟩
  · rw [← hagree 5 (by omega)]
    exact hlo
  · rw [← hagree 5 (by omega)]
    exact hhi

theorem numeric_after_one_prefix_1715_neighbor_sixth_bounds
    (n t w v : Nat) (hn : 0 < n) (ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit n t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = w)
    (h4 : columnSum d L 4 = v)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14)
    (hvlo : w ≤ v+8) (hvhi : v < w) :
    8 ≤ L ∧ v+8 ≤ w+columnSum d L 5 ∧ w+columnSum d L 5 ≤ v+19 := by
  have hs : t-1+1 = t := by omega
  have he := LychrelCertificates.orbit_add n (t-1) 1
  rw [hs] at he
  obtain ⟨e,W,hsource⟩ := canonical_exists (orbit n (t-1)) (orbit_positive n hn _)
  have htarget : Canonical (step (orbit n (t-1))) d L := by
    change Canonical (orbit (orbit n (t-1)) 1) d L
    rw [← he]
    exact hd
  exact canonical_prefix_1715_neighbor_sixth_bounds (orbit n (t-1)) e d W L w v
    hsource htarget hL h0 h1 h2 h3 h4 hwlo hwhi hvlo hvhi

theorem actual196_prefix_1715_neighbor_sixth_bounds
    (t w v : Nat) (d : Nat → Nat) (L : Nat)
    (hd : Canonical (orbit 196 t) d L) (hL : 4 ≤ L)
    (h0 : columnSum d L 0 = 1) (h1 : columnSum d L 1 = 7)
    (h2 : columnSum d L 2 = 15) (h3 : columnSum d L 3 = w)
    (h4 : columnSum d L 4 = v)
    (hwlo : 10 ≤ w) (hwhi : w ≤ 14)
    (hvlo : w ≤ v+8) (hvhi : v < w) :
    8 ≤ L ∧ v+8 ≤ w+columnSum d L 5 ∧ w+columnSum d L 5 ≤ v+19 := by
  by_cases ht : 1 ≤ t
  · exact numeric_after_one_prefix_1715_neighbor_sixth_bounds
      196 t w v (by decide) ht d L hd hL h0 h1 h2 h3 h4 hwlo hwhi hvlo hvhi
  · have hearly :=
      P196.Direct196Nongrowth.Prefix17159AfterFive.actual196_before_five_outer_ne_one
        t (by omega) d L hd
    exact False.elim (hearly h0)

#print axioms output_prefix_1715_neighbor_sixth_bounds
#print axioms canonical_prefix_1715_neighbor_sixth_bounds
#print axioms numeric_after_one_prefix_1715_neighbor_sixth_bounds
#print axioms actual196_prefix_1715_neighbor_sixth_bounds
end P196.Direct196Nongrowth.OuterOne1715NeighborSixth
