import P196.Boundaries.V3Junctions.RefillFibre.Gauge
import P196.Boundaries.V3Junctions.RefillSources.FixedBarrier

/-! The four opposed moving cuts after the actual a=5 refill output.
All prefixes below follow from actual finite normalization carries.
This excludes one four-step return to the full nine-coefficient fibre,
not later returns, other source caps, or general decimal orbits. -/
namespace V3ReturnContract.FourCuts
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem raw_prefix_from_take (R P : List Nat) (h : R.take P.length=P) :
    ∃ T, R=P++T := by
  refine ⟨R.drop P.length,?_⟩
  simpa only [h] using (List.take_append_drop P.length R).symm

private theorem prefix_survives_trim (v : Nat) (V0 P T R : List Nat) (p : Nat)
    (hP : ∀ x ∈ P, x≠v) (h : P++T=R++rp (v::V0) p) :
    ∃ S, R=P++S := by
  induction P generalizing R with
  | nil => exact ⟨R,rfl⟩
  | cons x P ih =>
    cases R with
    | nil =>
      have hx := hP x (by simp)
      cases p with
      | zero => simp [rp] at h
      | succ p => simp [rp] at h; exact False.elim (hx h.1)
    | cons y R =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨hx,hh⟩ := h
      subst y
      obtain ⟨S,hS⟩ := ih R (fun z hz => hP z (by simp [hz])) hh
      exact ⟨S,by simp only [hS,List.cons_append]⟩

private theorem cut_prefix (x v : Nat) (P T V0 R : List Nat) (j p : Nat)
    (hx : x≠9) (hP : ∀ y ∈ x::P, y≠v)
    (h : (x::P)++T=List.replicate j 9++(R++rp (v::V0) p)) :
    j=0 ∧ ∃ S, R=(x::P)++S := by
  cases j with
  | succ j =>
    have hh := congrArg (fun Q : List Nat => Q.headD 0) h
    simp [List.replicate_succ] at hh
    exact False.elim (hx hh)
  | zero =>
    refine ⟨rfl,?_⟩
    apply prefix_survives_trim v V0 (x::P) T R p hP
    simpa only [List.replicate_zero,List.nil_append] using h

private theorem phase2_raw (t : Nat) (ht : t%6=2) :
    ∃ T, capNext t [10,14,9,2,9,10]++capPort t [10,14,9,2,9,10]=
      [0,6,4,12]++T := by
  have hd : rightCarry t=1 := by simp [rightCarry,ht]
  have ho : ¬t%2=1 := by omega
  have hh : highCarry t [10,14,9,2,9,10]=1 := by simp [highCarry,hd,norm_cons]
  have hi : capIn t [10,14,9,2,9,10]=0 := by simp [capIn,hh]
  apply raw_prefix_from_take _ [0,6,4,12]
  simp [capNext,ho,capEven,hi,hh,hd,norm_cons]

private theorem phase3_raw (t : Nat) (D : List Nat)
    (ht : t%2=1) (hD : ∀ v ∈ D, v≤18) :
    ∃ c T, c≤1 ∧ capNext t (0::6::4::12::D)++capPort t (0::6::4::12::D)=
      [1,12,9,4+c]++T := by
  have hDr : ∀ v ∈ D.reverse, v≤18 := by intro v hv; exact hD v (List.mem_reverse.mp hv)
  let c := (norm 10 D.reverse (rightCarry t)).2
  have hc : c≤1 := norm_carry_le_one 10 (by decide) D.reverse (rightCarry t) hDr (rightCarry_le t)
  have hq : (12+c)/10=1 := by omega
  have hr : (12+c)%10=2+c := by omega
  have hq0 : (12+(norm 10 D.reverse (rightCarry t)).2)/10=1 := hq
  have hr0 : (12+(norm 10 D.reverse (rightCarry t)).2)%10=2+c := hr
  have hh : highCarry t (0::6::4::12::D)=0 := by
    simp [highCarry,List.reverse_cons,norm_append,norm_cons,norm_nil,hq0]
  have hi : capIn t (0::6::4::12::D)=1 := by simp [capIn,hh]
  have hp : (capNext t (0::6::4::12::D)++capPort t (0::6::4::12::D)).take 4=[1,12,9,4+c] := by
    simp [capNext,ht,capOdd,hi,List.reverse_cons,norm_append,norm_cons,norm_nil,hq0,hr0]
    omega
  obtain ⟨T,hT⟩ := raw_prefix_from_take _ [1,12,9,4+c] hp
  exact ⟨c,T,hc,hT⟩

private theorem phase4_raw (t : Nat) (A : List Nat)
    (ht : t%6=4) (hc : (norm 10 A.reverse 0).2=0) :
    ∃ T, capNext t (1::12::9::A)++capPort t (1::12::9::A)=[11,4,2]++T := by
  have he : t%2=0 := by omega
  have hd : rightCarry t=0 := by simp [rightCarry,ht]
  have hh : highCarry t (1::12::9::A)=0 := by
    simp [highCarry,List.reverse_cons,norm_append,norm_cons,norm_nil,hd,hc]
  have hi : capIn t (1::12::9::A)=1 := by simp [capIn,hh]
  apply raw_prefix_from_take _ [11,4,2]
  rw [V3RefillSources.even_cap_whole t _ he]
  simp [hi,hh,List.reverse_cons,norm_append,norm_cons,norm_nil,hd,hc]

private theorem phase5_raw (t : Nat) (D : List Nat)
    (ht : t%2=1) (hD : ∀ v ∈ D, v≤18) :
    ∃ T, capNext t (11::4::2::D)++capPort t (11::4::2::D)=[2,9]++T := by
  have hDr : ∀ v ∈ D.reverse, v≤18 := by intro v hv; exact hD v (List.mem_reverse.mp hv)
  have hc := norm_carry_le_one 10 (by decide) D.reverse (rightCarry t) hDr (rightCarry_le t)
  have hq : (2+(norm 10 D.reverse (rightCarry t)).2)/10=0 := by omega
  have hh : highCarry t (11::4::2::D)=1 := by
    simp [highCarry,List.reverse_cons,norm_append,norm_cons,norm_nil,hq]
  have hi : capIn t (11::4::2::D)=0 := by simp [capIn,hh]
  apply raw_prefix_from_take _ [2,9]
  simp [capNext,ht,capOdd,hi,List.reverse_cons,norm_append,norm_cons,norm_nil,hq]

/-- From the actual post-refund G5 cap, four exact opposed cap/port cuts
cannot reach any member of the complete refill fibre. All four leading
neutral removals and RIGHT trims are arbitrary natural numbers. -/
theorem no_four_opposed_cuts_to_fibre
    (t a j0 p0 j1 p1 j2 p2 j3 p3 : Nat) (m : RefillGauge) (R1 R2 R3 : List Nat)
    (ht : t%6=2)
    (hR1 : ∀ v ∈ R1, v≤18) (hR2 : ∀ v ∈ R2, v≤18) (hR3 : ∀ v ∈ R3, v≤18)
    (h0 : capNext t [10,14,9,2,9,10]++capPort t [10,14,9,2,9,10]=
      List.replicate j0 9++(R1++rp (V (t+1)) p0))
    (h1 : capNext (t+1) R1++capPort (t+1) R1=
      List.replicate j1 9++(R2++rp (V (t+2)) p1))
    (h2 : capNext (t+2) R2++capPort (t+2) R2=
      List.replicate j2 9++(R3++rp (V (t+3)) p2)) :
    capNext (t+3) R3++capPort (t+3) R3 ≠
      List.replicate j3 9++(gaugeRefillSource a m++rp (V (t+4)) p3) := by
  have hm1 : (t+1)%6=3 := by omega
  have hm2 : (t+2)%6=4 := by omega
  have hm3 : (t+3)%6=5 := by omega
  have hv1 : V (t+1)=[2,5,5] := by simp [V,hm1,N76AssemblyMod11.innerBands]
  have hv2 : V (t+2)=[4,10,10] := by simp [V,hm2,N76AssemblyMod11.innerBands]
  have hv3 : V (t+3)=[5,5,2] := by simp [V,hm3,N76AssemblyMod11.innerBands]
  obtain ⟨T0,hT0⟩ := phase2_raw t ht
  obtain ⟨hj0,D1,hD1⟩ := cut_prefix 0 2 [6,4,12] T0 [5,5] R1 j0 p0
    (by decide) (by simp) (by simpa only [hv1,hT0] using h0)
  have hb1 : ∀ v ∈ D1, v≤18 := by
    intro v hv
    exact hR1 v (by rw [hD1]; simp [hv])
  obtain ⟨c,T1,hc,hT1⟩ := phase3_raw (t+1) D1 (by omega) hb1
  have hs1 : [1,12,9]++((4+c)::T1)=List.replicate j1 9++(R2++rp [4,10,10] p1) := by
    simpa only [hD1,hv2,List.cons_append,List.nil_append,hT1] using h1
  obtain ⟨hj1,A,hA⟩ := cut_prefix 1 4 [12,9] ((4+c)::T1) [10,10] R2 j1 p1
    (by decide) (by simp) hs1
  have hAcut : (4+c)::T1=A++rp [4,10,10] p1 := by
    simpa only [hj1,List.replicate_zero,List.nil_append,hA,List.append_assoc,
      List.append_right_inj] using hs1
  have hAc : (norm 10 A.reverse 0).2=0 := by
    cases hA0 : A with
    | nil => simp [hA0,norm_nil]
    | cons x D =>
      have hx : x=4+c := by
        have h := congrArg (fun X : List Nat => X.headD 0) hAcut
        simpa only [hA0,List.cons_append,List.headD_cons] using h.symm
      have hDr : ∀ v ∈ D.reverse, v≤18 := by
        intro v hv
        exact hR2 v (by rw [hA,hA0]; simp [List.mem_reverse.mp hv])
      have hd := norm_carry_le_one 10 (by decide) D.reverse 0 hDr (by decide)
      have hq : (x+(norm 10 D.reverse 0).2)/10=0 := by omega
      simp only [hA0,List.reverse_cons,norm_append,norm_cons,norm_nil,hq]
  obtain ⟨T2,hT2⟩ := phase4_raw (t+2) A hm2 hAc
  obtain ⟨hj2,D3,hD3⟩ := cut_prefix 11 5 [4,2] T2 [5,2] R3 j2 p2
    (by decide) (by simp) (by simpa only [hA,hv3,List.cons_append,List.nil_append,hT2] using h2)
  have hb3 : ∀ v ∈ D3, v≤18 := by
    intro v hv
    exact hR3 v (by rw [hD3]; simp [hv])
  obtain ⟨T3,hT3⟩ := phase5_raw (t+3) D3 (by omega) hb3
  intro h3
  have hs3 : [2,9]++T3=List.replicate j3 9++(gaugeRefillSource a m++rp (V (t+4)) p3) := by
    simpa only [hD3,List.cons_append,List.nil_append,hT3] using h3
  cases j3 with
  | succ j => simp [List.replicate_succ] at hs3
  | zero =>
    have h := congrArg (fun X : List Nat => X.getD 1 0) hs3
    simp [gaugeRefillSource] at h
    omega

#print axioms no_four_opposed_cuts_to_fibre
end V3ReturnContract.FourCuts
