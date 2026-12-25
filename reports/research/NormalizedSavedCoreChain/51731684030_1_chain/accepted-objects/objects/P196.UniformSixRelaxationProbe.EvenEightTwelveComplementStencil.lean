import P196.UniformSixRelaxationProbe.EvenLargeGapTurn
import P196.PaperCarryCentralizer.Words

/-! A local inward-column complement extension of the ten-row obstruction.
Only shared arrays are complemented. No global complemented Fields object,
hidden temporal period, or terminal inlet bound is assumed. -/
namespace UniformSixRelaxationProbe.EvenEightTwelveComplementStencil
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The original shallow rules, plus exactly the four deeper source laws
needed to derive its gap premise on either local complement. -/
structure DeepRules (A L H : Nat → Nat → Nat) : Prop where
  bounds : ∀ i, i≤8 → ∀ d, A i d≤18 ∧ L i d≤1 ∧ H i d≤1
  low : ∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
    L i d=(A i (d+1)+L i (d+1))/10
  high : ∀ i, i≤8 → ∀ d, 1≤d → d≤4 →
    H i d=(A i d+H i (d-1))/10
  even : ∀ i, i≤8 → i%2=0 → ∀ d, 1≤d → d≤5 →
    A (i+1) d=(A i d+L i d)%10+(A i (d+1)+H i d)%10
  odd : ∀ i, i≤7 → i%2=1 → ∀ d, 1≤d → d≤5 →
    A (i+1) d=(A i d+L i d)%10+(A i d+H i (d-1))%10
  low_five : ∀ i, i≤2 → L i 5=(A i 6+L i 6)/10
  high_five : ∀ i, i≤2 → H i 5=(A i 5+H i 4)/10
  even_zero_six : A 1 6=(A 0 6+L 0 6)%10+(A 0 7+H 0 6)%10
  odd_one_six : A 2 6=(A 1 6+L 1 6)%10+(A 1 6+H 1 5)%10

def complementCoefficient (A : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun i d => 18-A i d

def complementPort (B : Nat → Nat → Nat) : Nat → Nat → Nat :=
  fun i d => 1-B i d

private theorem complemented_column (p c : Nat) (hp : p≤18) (hc : c≤1) :
    (18-p+(1-c))%10=9-(p+c)%10 ∧
    (18-p+(1-c))/10=1-(p+c)/10 := by
  have hs := P196.PaperCarryCentralizer.complement_column
    (b:=10) (p:=p) (c:=c) (by decide) hp hc
  exact ⟨congrArg Prod.fst hs,congrArg Prod.snd hs⟩

private theorem complemented_sum (x y : Nat) :
    18-(x%10+y%10)=(9-x%10)+(9-y%10) := by
  have hx := Nat.mod_lt x (show 0<10 by decide)
  have hy := Nat.mod_lt y (show 0<10 by decide)
  omega

private theorem complemented_update (p l n h q : Nat)
    (hp : p≤18) (hl : l≤1) (hn : n≤18) (hh : h≤1)
    (he : q=(p+l)%10+(n+h)%10) :
    18-q=(18-p+(1-l))%10+(18-n+(1-h))%10 := by
  rw [(complemented_column p l hp hl).1,
    (complemented_column n h hn hh).1,he]
  exact complemented_sum (p+l) (n+h)

/-- Scalar carry/digit complement preserves every law in this finite stencil.
The update proof uses two bounded remainders, not a bound on the target row. -/
theorem complement_rules (A L H : Nat → Nat → Nat) (r : DeepRules A L H) :
    DeepRules (complementCoefficient A) (complementPort L) (complementPort H) := by
  constructor
  · intro i _hi d
    exact ⟨Nat.sub_le 18 (A i d),Nat.sub_le 1 (L i d),Nat.sub_le 1 (H i d)⟩
  · intro i hi d hd hd4
    have hb := r.bounds i hi (d+1)
    change 1-L i d=(18-A i (d+1)+(1-L i (d+1)))/10
    rw [(complemented_column _ _ hb.1 hb.2.1).2,r.low i hi d hd hd4]
  · intro i hi d hd hd4
    have ha := (r.bounds i hi d).1
    have hh := (r.bounds i hi (d-1)).2.2
    change 1-H i d=(18-A i d+(1-H i (d-1)))/10
    rw [(complemented_column _ _ ha hh).2,r.high i hi d hd hd4]
  · intro i hi he d hd hd5
    have hb := r.bounds i hi d
    have hn := (r.bounds i hi (d+1)).1
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hn hb.2.2
      (r.even i hi he d hd hd5)
  · intro i hi he d hd hd5
    have hi8 : i≤8 := Nat.le_trans hi (by decide)
    have hb := r.bounds i hi8 d
    have hh := (r.bounds i hi8 (d-1)).2.2
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hb.1 hh
      (r.odd i hi he d hd hd5)
  · intro i hi
    have hb := r.bounds i (Nat.le_trans hi (by decide)) 6
    change 1-L i 5=(18-A i 6+(1-L i 6))/10
    rw [(complemented_column _ _ hb.1 hb.2.1).2,r.low_five i hi]
  · intro i hi
    have hi8 : i≤8 := Nat.le_trans hi (by decide)
    have ha := (r.bounds i hi8 5).1
    have hh := (r.bounds i hi8 4).2.2
    change 1-H i 5=(18-A i 5+(1-H i 4))/10
    rw [(complemented_column _ _ ha hh).2,r.high_five i hi]
  · have hb := r.bounds 0 (by decide) 6
    have hn := (r.bounds 0 (by decide) 7).1
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hn hb.2.2 r.even_zero_six
  · have hb := r.bounds 1 (by decide) 6
    have hh := (r.bounds 1 (by decide) 5).2.2
    exact complemented_update _ _ _ _ _ hb.1 hb.2.1 hb.1 hh r.odd_one_six

private theorem early_high (a h q : Nat) (ha : a≤3) (hh : h≤1)
    (he : q=(a+h)/10) : q=0 := by omega

private theorem eleven_high (h q : Nat) (hh : h≤1)
    (he : q=(11+h)/10) : q=1 := by omega

private theorem eleven_zero_next (x h : Nat) (hh : h≤1)
    (he : x=(11+0)%10+(11+h)%10) : x≤3 := by
  have hb : h=0 ∨ h=1 := by omega
  rcases hb with hb | hb
  · rw [hb] at he
    omega
  · rw [hb] at he
    omega

private theorem first_summand_le (x a b : Nat) (he : x=a+b) : a≤x := by omega

/-- The deeper source equations derive the precise gap consumed by the
existing ten-row contradiction. This statement applies to either stencil. -/
theorem depth_five_gap (A L H : Nat → Nat → Nat) (r : DeepRules A L H)
    (hq0 : A 0 5=2 ∨ A 0 5=11) (hq1 : A 1 5=11) (hk1 : L 1 5=0) :
    A 2 5+8≤A 3 5 := by
  have hh0 : (A 0 5=2 ∧ H 0 5=0) ∨ (A 0 5=11 ∧ H 0 5=1) := by
    have hs : H 0 5=(A 0 5+H 0 4)/10 := r.high_five 0 (by decide)
    have hb : H 0 4≤1 := (r.bounds 0 (by decide) 4).2.2
    rcases hq0 with hq0 | hq0
    · left
      refine ⟨hq0,?_⟩
      exact early_high _ _ _ (by rw [hq0]; decide) hb hs
    · right
      refine ⟨hq0,?_⟩
      rw [hq0] at hs
      exact eleven_high _ _ hb hs
  have hh1 : H 1 5=1 := by
    have hs : H 1 5=(A 1 5+H 1 4)/10 := r.high_five 1 (by decide)
    rw [hq1] at hs
    exact eleven_high _ _ (r.bounds 1 (by decide) 4).2.2 hs
  have hq2 : A 2 5≤3 := by
    have hs : A 2 5=(A 1 5+L 1 5)%10+(A 1 5+H 1 4)%10 :=
      r.odd 1 (by decide) (by decide) 5 (by decide) (by decide)
    rw [hq1,hk1] at hs
    exact eleven_zero_next _ _ (r.bounds 1 (by decide) 4).2.2 hs
  have hh2 : H 2 5=0 :=
    early_high _ _ _ hq2 (r.bounds 2 (by decide) 4).2.2
      (r.high_five 2 (by decide))
  have hl0 : L 0 5=(A 0 6+L 0 6)/10 := r.low_five 0 (by decide)
  have hl1 : (A 1 6+L 1 6)/10=0 :=
    (r.low_five 1 (by decide)).symm.trans hk1
  have hl2 : L 2 5=(A 2 6+L 2 6)/10 := r.low_five 2 (by decide)
  have he0 : 11=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 := by
    have hs : A 1 5=(A 0 5+L 0 5)%10+(A 0 6+H 0 5)%10 :=
      r.even 0 (by decide) (by decide) 5 (by decide) (by decide)
    simpa only [hq1] using hs
  have he2 : A 3 5=(A 2 5+L 2 5)%10+A 2 6%10 := by
    have hs : A 3 5=(A 2 5+L 2 5)%10+(A 2 6+H 2 5)%10 :=
      r.even 2 (by decide) (by decide) 5 (by decide) (by decide)
    simpa only [hh2,Nat.add_zero] using hs
  have hve : (A 0 6+L 0 6)%10≤A 1 6 :=
    first_summand_le _ _ _ r.even_zero_six
  have hvo : A 2 6=(A 1 6+L 1 6)%10+(A 1 6+1)%10 := by
    simpa only [hh1] using r.odd_one_six
  have h0 := r.bounds 0 (by decide) 6
  have h1 := r.bounds 1 (by decide) 6
  have h2 := r.bounds 2 (by decide) 6
  have hs := EvenLargeGapTurn.scalar_gap_bounds
    2 9 (A 0 5) (A 2 5) (A 3 5) (L 0 5) (L 2 5) (H 0 5)
    (A 0 6) (L 0 6) (A 1 6) (L 1 6) (A 2 6) (L 2 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hh0 (Nat.le_trans hq2 (by decide))
    ⟨h0.1,h0.2.1,h1.1,h1.2.1,h2.1,h2.2.1⟩
    hl0 hl1 hl2 he0 he2 hve hvo
  exact hs.1

/-- Actual source rows supply the complete extended stencil. Every local
equation is an application of the already accepted Physical API. Source
rows are strictly before T; no carry contract is requested at target9. -/
theorem fields_deep_rules {M T : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M T) (t c : Nat)
    (ht : t+9≤T) (hc : c+2<M) (heven : t%2=0)
    (ho : ∀ u, t≤u → u≤t+9 → origin u+7≤c) :
    DeepRules (fun i d => Fields.column E (t+i) (c-d))
      (fun i d => Fields.inlet E (t+i) (c-d))
      (fun i d => Fields.high E (t+i) (c-d)) := by
  constructor
  · intro i hi d
    exact ⟨Physical.column_bound E h (t+i) (c-d) (by omega),
      Physical.inlet_bound E h (t+i) (c-d) (by omega),
      Physical.high_bound E h (t+i) (c-d) (by omega)⟩
  · intro i hi d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-(d+1))
      (by omega) (by omega) (by omega)
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hp] using hs
  · intro i hi d hd hd4
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hp] using hs
  · intro i hi he d hd hd5
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=1 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-d-1=c-(d+1) := by omega
    have hp : c-(d+1)+1=c-d := by omega
    simpa only [hg,hsub,hp,Nat.add_assoc] using hs
  · intro i hi he d hd hd5
    have hou := ho (t+i) (by omega) (by omega)
    have hov := ho (t+i+1) (by omega) (by omega)
    have hg : growth (t+i)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+i) (c-d)
      (by omega) (by omega) (by omega) (by omega)
    have hp : c-d+1=c-(d-1) := by omega
    simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs
  · intro i hi
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.inlet_step E h (t+i) (c-6)
      (by omega) (by omega) (by omega)
    have hp : c-6+1=c-5 := by omega
    simpa only [hp] using hs
  · intro i hi
    have hou := ho (t+i) (by omega) (by omega)
    have hs := Physical.high_step E h (t+i) (c-5)
      (by omega) (by omega) (by omega)
    have hp : c-5+1=c-4 := by omega
    simpa only [hp] using hs
  · have hou := ho t (by omega) (by omega)
    have hov := ho (t+1) (by omega) (by omega)
    have hg : growth t=1 := by unfold growth; omega
    have hs := Physical.column_step E h t (c-6)
      (by omega) (by omega) (by omega) (by omega)
    have hsub : c-6-1=c-7 := by omega
    have hp : c-7+1=c-6 := by omega
    simpa only [hg,hsub,hp] using hs
  · have hou := ho (t+1) (by omega) (by omega)
    have hov := ho (t+1+1) (by omega) (by omega)
    have hg : growth (t+1)=0 := by unfold growth; omega
    have hs := Physical.column_step E h (t+1) (c-6)
      (by omega) (by omega) (by omega) (by omega)
    have hp : c-6+1=c-5 := by omega
    simpa only [hg,Nat.sub_zero,hp,Nat.add_assoc] using hs

#print axioms complement_rules
#print axioms depth_five_gap
#print axioms fields_deep_rules
end UniformSixRelaxationProbe.EvenEightTwelveComplementStencil
