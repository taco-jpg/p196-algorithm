import P196.DigitCarry.RunDynamics.BandBudgets.Cores

/-! REPORT220 Theorems6--7. The flanks of an internal maximal nine-run
determine its two actual entering carries. Its overflowing descendant,
both boundary coefficients and the new flank classes are all derived. -/

namespace PaperBandBudgets

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns

def flankFlip (s : Nat) : Nat := if s<9 then s+10 else s-10

theorem flankFlip_properties (s : Nat) (hs : s≤18) (hn : s≠9) :
    flankFlip s≤18 ∧ flankFlip s≠9 ∧ kap (flankFlip s)+kap s=1 ∧
      (flankFlip s:Int)=(s:Int)+10-20*(kap s:Int) := by
  by_cases hh : s<9
  · have hk : ¬10≤s := by omega
    have hk' : 10≤s+10 := by omega
    have hf : flankFlip s=s+10 := if_pos hh
    have hs0 : kap s=0 := if_neg hk
    have hf1 : kap (flankFlip s)=1 := by rw [hf]; exact if_pos hk'
    rw [hf1,hs0,hf]
    omega
  · have hk : 10≤s := by omega
    have hk' : ¬10≤s-10 := by omega
    have hf : flankFlip s=s-10 := if_neg hh
    have hs1 : kap s=1 := if_pos hk
    have hf0 : kap (flankFlip s)=0 := by rw [hf]; exact if_neg hk'
    rw [hf0,hs1,hf]
    omega

theorem nine_flank_carries (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hr : MaximalRun q L 9 a b) (hal : 0<a) (hbr : b<L) :
    carry q a=kap (q (a-1)) ∧ carry q (L-b)=kap (q b) := by
  have hp : q (a-1)≠9 := hr.2.2.2.1.resolve_left (by omega)
  have ht : q b≠9 := hr.2.2.2.2.resolve_left (by omega)
  have h0 := carry_reset q L (q (a-1)) (a-1) ha (by have := hr.1; omega) rfl hp
  have h1 := carry_reset q L (q b) (L-1-b) ha (by omega) (ha.2.2.2.1 b hbr).symm ht
  simpa only [show a-1+1=a by omega,show L-1-b+1=L-b by omega] using And.intro h0 h1

theorem nine_flank_table (p t : Nat) :
    9*(2-kap p-kap t)=
      if 10≤p then (if 10≤t then 0 else 9) else (if 10≤t then 9 else 18) := by
  unfold kap
  split <;> split <;> decide

theorem nine_boundary_scalar (p y : Nat) (hp : p≤18) (hn : p≠9) (hy : y≤1) :
    (((9+kap p)%10+(p+y)%10:Nat):Int)=(p:Int)+9+(y:Int)-19*(kap p:Int) := by
  unfold kap
  split <;> omega

/-- Both actual boundary values, before imposing opposite flank classes. -/
theorem nine_overflow_boundaries (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hr : MaximalRun q L 9 a b) (hal : 0<a) (hbr : b<L) (hg : carry q L=1) :
    (nextColumns q L a:Int)=(q (a-1):Int)+9+(kap (q b):Int)-19*(kap (q (a-1)):Int) ∧
      (nextColumns q L b:Int)=(q b:Int)+9+(kap (q (a-1)):Int)-19*(kap (q b):Int) := by
  have hab := hr.1
  have hb := hr.2.1
  have hrun := hr.2.2.1
  have hp : q (a-1)≠9 := hr.2.2.2.1.resolve_left (by omega)
  have ht : q b≠9 := hr.2.2.2.2.resolve_left (by omega)
  obtain ⟨hl,hh⟩ := nine_flank_carries q L a b ha hr hal hbr
  have hx := carry_bounded q L ha.2.2.1 a (by omega)
  have hy := carry_bounded q L ha.2.2.1 (L-b) (by omega)
  have hcb := band_carry q L a b 9 ha hab hb hrun b hab (by omega)
  rw [(run_nine_arithmetic (carry q a) hx).1,hl] at hcb
  have hm := band_mirror q L a b 9 ha hb hrun
  have hca := band_carry q L (L-b) (L-a) 9 ha (by omega) (by omega) hm
    (L-a) (by omega) (by omega)
  rw [(run_nine_arithmetic (carry q (L-b)) hy).1,hh] at hca
  constructor
  · rw [next_overflow_pos q L a ha hg hal (by omega),hl,hca,hrun a (by omega) hab]
    exact nine_boundary_scalar (q (a-1)) (kap (q b)) (ha.2.2.1 _ (by omega)) hp (kap_bit _)
  · rw [next_overflow_pos q L b ha hg (by omega) hbr,hcb,hh,hrun (b-1) (by omega) (by omega),
      Nat.add_comm ((q b+kap (q (a-1)))%10) ((9+kap (q b))%10)]
    exact nine_boundary_scalar (q b) (kap (q (a-1))) (ha.2.2.1 _ hbr) ht (kap_bit _)

theorem nine_opposite_no_overflow (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hr : MaximalRun q L 9 a b) (hal : 0<a) (hbr : b<L)
    (hop : kap (q (a-1))+kap (q b)=1) (hg : carry q L=0) :
    Band (nextColumns q L) a b 9 := by
  have hh := nine_run_no_overflow q L a b ha hr.1 hr.2.1 hr.2.2.1 hg
  obtain ⟨hl,hh'⟩ := nine_flank_carries q L a b ha hr hal hbr
  rw [hl,hh'] at hh
  have he : 9*(2-kap (q (a-1))-kap (q b))=9 := by omega
  rwa [he] at hh

/-- Exact maximal descendant and the two class-flipping physical boundaries.
The source interval has at least two positions, so the descendant is nonempty. -/
theorem nine_opposite_overflow (q : Nat → Nat) (L a b : Nat) (ha : Admissible L q)
    (hr : MaximalRun q L 9 a b) (hal : 0<a) (hbr : b<L) (hsize : a+1<b)
    (hop : kap (q (a-1))+kap (q b)=1) (hg : carry q L=1) :
    MaximalRun (nextColumns q L) (nextWidth q L) 9 (a+1) b ∧
      nextColumns q L a=flankFlip (q (a-1)) ∧
      nextColumns q L b=flankFlip (q b) ∧
      kap (nextColumns q L a)+kap (nextColumns q L b)=1 ∧
      b-(a+1)=(b-a)-1 := by
  have hp : q (a-1)≠9 := hr.2.2.2.1.resolve_left (by omega)
  have ht : q b≠9 := hr.2.2.2.2.resolve_left (by omega)
  have hp' := flankFlip_properties (q (a-1)) (ha.2.2.1 _ (by omega)) hp
  have ht' := flankFlip_properties (q b) (ha.2.2.1 _ hbr) ht
  obtain ⟨hleft,hright⟩ := nine_overflow_boundaries q L a b ha hr hal hbr hg
  have heleft : nextColumns q L a=flankFlip (q (a-1)) := by
    have hb0 := kap_bit (q (a-1))
    have hb1 := kap_bit (q b)
    have he := hp'.2.2.2
    omega
  have heright : nextColumns q L b=flankFlip (q b) := by
    have hb0 := kap_bit (q (a-1))
    have hb1 := kap_bit (q b)
    have he := ht'.2.2.2
    omega
  have hrun := nine_run_overflow q L a b ha hr.1 hr.2.1 hr.2.2.1 hg
  obtain ⟨hl,hh⟩ := nine_flank_carries q L a b ha hr hal hbr
  rw [hl,hh] at hrun
  have he : 9*(2-kap (q (a-1))-kap (q b))=9 := by omega
  rw [he] at hrun
  refine ⟨⟨hsize,?_,hrun,?_,?_⟩,heleft,heright,?_,by omega⟩
  · simp only [nextWidth,hg,Nat.one_ne_zero,if_false]
    omega
  · right
    simpa only [Nat.add_sub_cancel,heleft] using hp'.2.1
  · right
    simpa only [heright] using ht'.2.1
  · rw [heleft,heright]
    have h0 := hp'.2.2.1
    have h1 := ht'.2.2.1
    omega

/-- A maximal constant run containing one position of another constant
interval contains that entire interval. -/
theorem maximal_contains_band (q : Nat → Nat) (L s a b lo hi i : Nat)
    (hr : MaximalRun q L s a b) (hb : hi≤L) (hw : Band q lo hi s)
    (hlo : lo≤i) (hhi : i<hi) (ha : a≤i) (hbi : i<b) : lo≥a ∧ hi≤b := by
  constructor
  · by_cases hh : a≤lo
    · exact hh
    · have hz : a≠0 := by omega
      have hn := hr.2.2.2.1.resolve_left hz
      exact False.elim (hn (hw (a-1) (by omega) (by omega)))
  · by_cases hh : hi≤b
    · exact hh
    · have hz : b≠L := by omega
      have hn := hr.2.2.2.2.resolve_left hz
      exact False.elim (hn (hw b (by omega) (by omega)))

theorem maximal_overlap_unique (q : Nat → Nat) (L s a b c d i : Nat)
    (hr : MaximalRun q L s a b) (hs : MaximalRun q L s c d)
    (ha : a≤i) (hb : i<b) (hc : c≤i) (hd : i<d) : a=c ∧ b=d := by
  have h0 := maximal_contains_band q L s a b c d i hr hs.2.1 hs.2.2.1 hc hd ha hb
  have h1 := maximal_contains_band q L s c d a b i hs hr.2.1 hr.2.2.1 ha hb hc hd
  omega

/-- Without overflow, a tracked maximal descendant is obtained by literal
absorption on its two sides. Equality of the two gains is not assumed. -/
theorem nine_no_overflow_absorption (q : Nat → Nat) (L a b c d : Nat)
    (ha : Admissible L q) (hr : MaximalRun q L 9 a b) (hal : 0<a) (hbr : b<L)
    (hop : kap (q (a-1))+kap (q b)=1) (hg : carry q L=0)
    (ht : MaximalRun (nextColumns q L) (nextWidth q L) 9 c d)
    (hc : c≤a) (hd : a<d) :
    c≤a ∧ b≤d ∧ (d-c)=(b-a)+(a-c)+(d-b) := by
  have hrun := nine_opposite_no_overflow q L a b ha hr hal hbr hop hg
  have hwidth : nextWidth q L=L := by simp only [nextWidth,hg,if_true]
  have hh := maximal_contains_band (nextColumns q L) (nextWidth q L) 9 c d a b a ht
    (by rw [hwidth]; exact hr.2.1) hrun (by omega) hr.1 hc hd
  have hsize := ht.1
  have hsize' := hr.1
  exact ⟨hh.1,hh.2,by omega⟩

#print axioms PaperBandBudgets.nine_flank_carries
#print axioms PaperBandBudgets.nine_flank_table
#print axioms PaperBandBudgets.nine_overflow_boundaries
#print axioms PaperBandBudgets.nine_opposite_overflow
#print axioms PaperBandBudgets.nine_no_overflow_absorption

end PaperBandBudgets
