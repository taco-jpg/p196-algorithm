import CompactDonorSecondSeam4952
import CompactDonorFirstCarryRestrictions
import Lean.PrivateName

/-! Actual third-Link consequences across the extended48..56 seam.
The B=1 branch retains the supplied profiles and both later high fields.
A zero first-target high at50 forces a linked alternative at52 and54;
the surviving second-target high at48 remains explicit. -/
namespace Rec0Rotation.CompactDonorThirdSeam4856
open W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorBOneActualWindow
open Rec0Rotation.CompactDonorSecondSeam4952
open Rec0Rotation.CompactDonorFirstCarryRestrictions
open Rec0Rotation.CompactDonorFirstColumnThreeLinks
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "thirdSeamPortEq" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.port_eq))
macro "thirdSeamLinkAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBOneActualWindow
    `Rec0Rotation.CompactDonorBOneActualWindow.link_at))

private theorem moving_one_complement
    (p q : Port) (x y : Nat)
    (hl : p.lo=1) (hd : p.delay+p.hi=1)
    (h : Step 0 p x y q) (vhi : q.hi≤1) (vd : q.delay≤9) :
    x=9*p.hi ∧ q.lo=p.hi ∧
    q.delay+q.hi=y+p.hi ∧ p.hi≤q.hi ∧ y≤10 := by
  have bh:=h.1.2.1
  have hb : p.hi=0 ∨ p.hi=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h
  rcases hb with hb | hb <;>
    refine ⟨?_,?_,?_,?_,?_⟩ <;> omega

private theorem odd_moving_tail
    (c : Nat) (hc : c≤1) (q52 r51 r52 : Port) (z51 z52 z53 : Nat)
    (ql : q52.lo=1) (qd : q52.delay+q52.hi=3+4*c)
    (h51 : Step 3 ⟨0,1,0⟩ z51 z52 r51)
    (h52 : Step 0 q52 z52 z53 r52)
    (v51 : r51.hi≤1) (v52 : r52.hi≤1) :
    z52=2+4*c+9*q52.hi ∧
    z51=11+2*c+4*q52.hi ∧
    r51.lo=1 ∧ r51.hi=q52.hi ∧ r51.delay=0 ∧
    r52.lo=q52.hi ∧
    r52.delay+r52.hi+2+4*c=z53+q52.hi := by
  have bh:=h52.1.2.1
  have hb : q52.hi=0 ∨ q52.hi=1 := by omega
  have hc' : c=0 ∨ c=1 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h51 h52
  rcases hb with hb | hb <;> rcases hc' with hc0 | hc1 <;>
    refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> omega

private theorem local_zero_fifty
    (c : Nat) (hc : c≤1) (q48 q50 q52 r48 r49 r50 r51 r52 : Port)
    (z48 z49 z50 z51 z52 z53 : Nat)
    (l48 : q48.lo=1) (d48 : q48.delay+q48.hi=1)
    (l50 : q50.lo=0) (d50 : q50.delay=8+q50.hi)
    (l52 : q52.lo=1) (d52 : q52.delay+q52.hi=3+4*c)
    (h48 : Step 0 q48 z48 z49 r48)
    (h49 : Step 1 ⟨0,1,0⟩ z49 z50 r49)
    (h50 : Step 2 q50 z50 z51 r50)
    (h51 : Step 3 ⟨0,1,0⟩ z51 z52 r51)
    (h52 : Step 0 q52 z52 z53 r52)
    (v48 : r48.hi≤1) (vd48 : r48.delay≤9)
    (v49 : r49.hi≤1) (v50 : r50.hi≤1)
    (v51 : r51.hi≤1) (v52 : r52.hi≤1) :
    c=1 ∧
    q48=⟨1,q48.hi,1-q48.hi⟩ ∧
    q50=⟨0,0,8⟩ ∧ q52=⟨1,1,6⟩ ∧
    z48=9*q48.hi ∧ z49=9 ∧ z50=9 ∧ z51=17 ∧ z52=15 ∧
    r48.lo=q48.hi ∧ r48.delay+r48.hi=9+q48.hi ∧ q48.hi≤r48.hi ∧
    r49=⟨0,1,0⟩ ∧ r50=⟨0,0,9⟩ ∧ r51=⟨1,1,0⟩ ∧
    r52.lo=1 ∧ r52.delay+r52.hi+5=z53 := by
  have b48:=h48.1.2.1
  have b50:=h50.1.2.1
  have b52:=h52.1.2.1
  have bc : c≤1 := hc
  obtain ⟨a48,rl48,rd48,rh48,u49⟩ :=
    moving_one_complement q48 r48 z48 z49 l48 d48 h48 v48 vd48
  obtain ⟨a52,a51,rl51,rh51,rd51,rl52,rd52⟩ :=
    odd_moving_tail c hc q52 r51 r52 z51 z52 z53 l52 d52 h51 h52 v51 v52
  have low51 : 11≤z51 := by omega
  have upper51 : z51≤17 := by omega
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h49 h50
  have eq49 : z49=9 := by
    by_cases he : z49=9
    · exact he
    have ten : z49=10 := by omega
    have u50 : z50≤1 := by omega
    have u51 : z51≤10 := by omega
    omega
  have eq50 : z50=9 := by omega
  have e51 : z51=17+q50.hi := by omega
  have zero50 : q50.hi=0 := by omega
  have eq51 : z51=17 := by omega
  have one54 : c=1 := by omega
  have one52 : q52.hi=1 := by omega
  have eq52 : z52=15 := by omega
  have pq48 : q48=⟨1,q48.hi,1-q48.hi⟩ :=
    thirdSeamPortEq q48 1 q48.hi (1-q48.hi) l48 rfl (by omega)
  have pq50 : q50=⟨0,0,8⟩ :=
    thirdSeamPortEq q50 0 0 8 l50 zero50 (by omega)
  have pq52 : q52=⟨1,1,6⟩ :=
    thirdSeamPortEq q52 1 1 6 l52 one52 (by omega)
  have pr49 : r49=⟨0,1,0⟩ :=
    thirdSeamPortEq r49 0 1 0 (by omega) (by omega) (by omega)
  have pr50 : r50=⟨0,0,9⟩ :=
    thirdSeamPortEq r50 0 0 9 (by omega) (by omega) (by omega)
  have pr51 : r51=⟨1,1,0⟩ :=
    thirdSeamPortEq r51 1 1 0 rl51 (by omega) rd51
  exact ⟨one54,pq48,pq50,pq52,a48,eq49,eq50,eq51,eq52,
    rl48,by omega,rh48,pr49,pr50,pr51,by omega,by omega⟩

private theorem local_late_range
    (k : Nat) (r52 r53 r54 r55 : Port) (z53 z54 z55 z56 : Nat)
    (entry : r52.delay+r52.hi+5=z53)
    (h53 : Step 1 ⟨1,1,0⟩ z53 z54 r53)
    (h54 : Step 2 ⟨1,k,k⟩ z54 z55 r54)
    (h55 : Step 3 ⟨0,0,0⟩ z55 z56 r55)
    (v52 : r52.hi≤1) (vd52 : r52.delay≤9)
    (v53 : r53.hi≤1) (v54 : r54.hi≤1) (v55 : r55.hi≤1) :
    9≤z53 ∧ z53≤15 ∧ r53.lo=1 ∧ r53.delay=0 ∧
    z54+19=2*z53+r53.hi ∧ z54≤12 ∧ z55≤9 ∧
    r55=⟨0,r55.hi,0⟩ ∧ z56=2*z55+r55.hi ∧
    (k=1 → 14≤z53 ∧ z55+8=z54 ∧ r54.lo=1 ∧ 2≤z56 ∧ z56≤9) := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,clock,advance] at h53 h54 h55
  have low53 : 9≤z53 := by omega
  have up53 : z53≤15 := by omega
  have lo53 : r53.lo=1 := by omega
  have de53 : r53.delay=0 := by omega
  have eq54 : z54+19=2*z53+r53.hi := by omega
  have up54 : z54≤12 := by omega
  have up55 : z55≤9 := by omega
  have pr55 : r55=⟨0,r55.hi,0⟩ :=
    thirdSeamPortEq r55 0 r55.hi 0 (by omega) rfl (by omega)
  have eq56 : z56=2*z55+r55.hi := by omega
  refine ⟨low53,up53,lo53,de53,eq54,up54,up55,pr55,eq56,?_⟩
  intro hk
  have low54 : 9≤z54 := by omega
  have eq55 : z55+8=z54 := by omega
  exact ⟨by omega,eq55,by omega,by omega,by omega⟩

/-- Actual fields on the surviving H50=0 alternative. No independent
periodicity or canonical replacement of p, q, r, or z is imposed. -/
structure ZeroFiftyReadout (p q r : Profile) (z : Column) (j : Epoch) : Prop where
  high52 : (p (at80 j 52)).hi=1
  high54 : (p (at80 j 54)).hi=1
  second48 : q (at80 j 48)=⟨1,(q (at80 j 48)).hi,1-(q (at80 j 48)).hi⟩
  second50 : q (at80 j 50)=⟨0,0,8⟩
  second52 : q (at80 j 52)=⟨1,1,6⟩
  second54 : q (at80 j 54)=⟨1,(q (at80 j 54)).hi,(q (at80 j 54)).hi⟩
  second55 : q (at80 j 55)=⟨0,0,0⟩
  secondLow56 : (q (at80 j 56)).lo=1
  coefficient48 : z (at80 j 48)=9*(q (at80 j 48)).hi
  coefficient49 : z (at80 j 49)=9
  coefficient50 : z (at80 j 50)=9
  coefficient51 : z (at80 j 51)=17
  coefficient52 : z (at80 j 52)=15
  thirdLow48 : (r (at80 j 48)).lo=(q (at80 j 48)).hi
  thirdDelay48 : (r (at80 j 48)).delay+(r (at80 j 48)).hi=
    9+(q (at80 j 48)).hi
  thirdHigh48 : (q (at80 j 48)).hi≤(r (at80 j 48)).hi
  third49 : r (at80 j 49)=⟨0,1,0⟩
  third50 : r (at80 j 50)=⟨0,0,9⟩
  third51 : r (at80 j 51)=⟨1,1,0⟩
  thirdLow52 : (r (at80 j 52)).lo=1
  thirdDelay52 : (r (at80 j 52)).delay+(r (at80 j 52)).hi+5=z (at80 j 53)
  coefficient53Lower : 9≤z (at80 j 53)
  coefficient53Upper : z (at80 j 53)≤15
  thirdLow53 : (r (at80 j 53)).lo=1
  thirdDelay53 : (r (at80 j 53)).delay=0
  coefficient54Relation : z (at80 j 54)+19=2*z (at80 j 53)+(r (at80 j 53)).hi
  coefficient54Bound : z (at80 j 54)≤12
  coefficient55Bound : z (at80 j 55)≤9
  third55 : r (at80 j 55)=⟨0,(r (at80 j 55)).hi,0⟩
  coefficient56Relation : z (at80 j 56)=2*z (at80 j 55)+(r (at80 j 55)).hi
  high54_branch : (q (at80 j 54)).hi=1 →
    14≤z (at80 j 53) ∧ z (at80 j 55)+8=z (at80 j 54) ∧
    (r (at80 j 54)).lo=1 ∧ 2≤z (at80 j 56) ∧ z (at80 j 56)≤9

/-- The zero high field at50 forces the full actual alternative through56.
Validity of the final supplied profile r is explicit. -/
theorem b_one_zero_fifty
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1) (hzero : (p (at80 j 50)).hi=0) :
    ZeroFiftyReadout p q r z j := by
  have hq : ∀ i : Time, Valid i.val (q i) := fun i => (hthird i).1
  have i44 : (⟨44,by omega⟩ : Fin 80)=(44 : Fin 80) := by
    apply Fin.ext
    change (44 : Nat) = (44 : Fin 80).val
    decide +kernel
  have hp44 : p (at80 j 44)=⟨0,0,6⟩ := by
    simpa only [i44] using
      ((patched_third_first_carries B p q r y z hfirst hsecond hthird j).2.2 hB)
  obtain ⟨hs,hl,join52⟩ :=
    donor_second_joined_seams B p q y hfirst hsecond hq j
  obtain ⟨_,highPair,join48⟩ :=
    b_one_high_seam B p q y hfirst hsecond hq j hB hp44
  have bp52 := (hsecond (at80 j 52)).1.2.1
  have bp54 := (hsecond (at80 j 54)).1.2.1
  have one52 : (p (at80 j 52)).hi=1 := by omega
  rcases b_one_second_window B p q y hfirst hsecond hq j hB hp44 with
    ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ql48⟩
  have qd48 : (q (at80 j 48)).delay+(q (at80 j 48)).hi=1 := by omega
  have ql50 : (q (at80 j 50)).lo=0 := by
    simpa only [hzero] using hs.targetLow50
  have qd50 : (q (at80 j 50)).delay=8+(q (at80 j 50)).hi := by
    have hd:=hs.targetDelay50
    omega
  have ql52 : (q (at80 j 52)).lo=1 := by
    simpa only [one52] using hs.targetLow52
  have qd52 : (q (at80 j 52)).delay+(q (at80 j 52)).hi=
      3+4*(p (at80 j 54)).hi := by omega
  have q49 : q (at80 j 49)=⟨0,1,0⟩ := by
    simpa only [hzero,Nat.sub_zero] using hs.target49
  have q51 : q (at80 j 51)=⟨0,1,0⟩ := by
    simpa only [one52] using hs.target51
  have phase48 : ((48 : Fin 80).val%4)=0 := by decide +kernel
  have phase49 : ((49 : Fin 80).val%4)=1 := by decide +kernel
  have phase50 : ((50 : Fin 80).val%4)=2 := by decide +kernel
  have phase51 : ((51 : Fin 80).val%4)=3 := by decide +kernel
  have phase52 : ((52 : Fin 80).val%4)=0 := by decide +kernel
  have g48 : Step 0 (q (at80 j 48)) (z (at80 j 48))
      (z (at80 j 49)) (r (at80 j 48)) := by
    simpa only [phase48] using
      (thirdSeamLinkAt _ _ _ hthird j (48 : Fin 80) (49 : Fin 80) (by decide +kernel))
  have g49 : Step 1 ⟨0,1,0⟩ (z (at80 j 49))
      (z (at80 j 50)) (r (at80 j 49)) := by
    simpa only [phase49,q49] using
      (thirdSeamLinkAt _ _ _ hthird j (49 : Fin 80) (50 : Fin 80) (by decide +kernel))
  have g50 : Step 2 (q (at80 j 50)) (z (at80 j 50))
      (z (at80 j 51)) (r (at80 j 50)) := by
    simpa only [phase50] using
      (thirdSeamLinkAt _ _ _ hthird j (50 : Fin 80) (51 : Fin 80) (by decide +kernel))
  have g51 : Step 3 ⟨0,1,0⟩ (z (at80 j 51))
      (z (at80 j 52)) (r (at80 j 51)) := by
    simpa only [phase51,q51] using
      (thirdSeamLinkAt _ _ _ hthird j (51 : Fin 80) (52 : Fin 80) (by decide +kernel))
  have g52 : Step 0 (q (at80 j 52)) (z (at80 j 52))
      (z (at80 j 53)) (r (at80 j 52)) := by
    simpa only [phase52] using
      (thirdSeamLinkAt _ _ _ hthird j (52 : Fin 80) (53 : Fin 80) (by decide +kernel))
  obtain ⟨one54,pq48,pq50,pq52,a48,a49,a50,a51,a52,
      rl48,rd48,rh48,pr49,pr50,pr51,rl52,rd52⟩ :=
    local_zero_fifty (c := (p (at80 j 54)).hi) (hc := bp54)
      (l48 := ql48) (d48 := qd48) (l50 := ql50) (d50 := qd50)
      (l52 := ql52) (d52 := qd52)
      (h48 := g48) (h49 := g49) (h50 := g50) (h51 := g51) (h52 := g52)
      (v48 := (hr (at80 j 48)).2.1) (vd48 := (hr (at80 j 48)).2.2.1)
      (v49 := (hr (at80 j 49)).2.1) (v50 := (hr (at80 j 50)).2.1)
      (v51 := (hr (at80 j 51)).2.1) (v52 := (hr (at80 j 52)).2.1)
  have q53 : q (at80 j 53)=⟨1,1,0⟩ := by
    simpa only [one54] using hl.target53
  have ql54 : (q (at80 j 54)).lo=1 := by
    simpa only [one54] using hl.targetLow54
  have qd54 : (q (at80 j 54)).delay=(q (at80 j 54)).hi := by
    have hd:=hl.targetDelay54
    omega
  have q54 : q (at80 j 54)=⟨1,(q (at80 j 54)).hi,(q (at80 j 54)).hi⟩ :=
    thirdSeamPortEq _ 1 _ _ ql54 rfl qd54
  have phase53 : ((53 : Fin 80).val%4)=1 := by decide +kernel
  have phase54 : ((54 : Fin 80).val%4)=2 := by decide +kernel
  have phase55 : ((55 : Fin 80).val%4)=3 := by decide +kernel
  have g53 : Step 1 ⟨1,1,0⟩ (z (at80 j 53))
      (z (at80 j 54)) (r (at80 j 53)) := by
    simpa only [phase53,q53] using
      (thirdSeamLinkAt _ _ _ hthird j (53 : Fin 80) (54 : Fin 80) (by decide +kernel))
  have g54 : Step 2 (q (at80 j 54)) (z (at80 j 54))
      (z (at80 j 55)) (r (at80 j 54)) := by
    simpa only [phase54] using
      (thirdSeamLinkAt _ _ _ hthird j (54 : Fin 80) (55 : Fin 80) (by decide +kernel))
  rw [q54] at g54
  have g55 : Step 3 ⟨0,0,0⟩ (z (at80 j 55))
      (z (at80 j 56)) (r (at80 j 55)) := by
    simpa only [phase55,hl.target55] using
      (thirdSeamLinkAt _ _ _ hthird j (55 : Fin 80) (56 : Fin 80) (by decide +kernel))
  obtain ⟨low53,up53,lo53,de53,eq54,up54,up55,pr55,eq56,hk54⟩ :=
    local_late_range (entry := rd52) (h53 := g53) (h54 := g54) (h55 := g55)
      (v52 := (hr (at80 j 52)).2.1) (vd52 := (hr (at80 j 52)).2.2.1)
      (v53 := (hr (at80 j 53)).2.1) (v54 := (hr (at80 j 54)).2.1)
      (v55 := (hr (at80 j 55)).2.1)
  exact {
    high52 := one52
    high54 := one54
    second48 := pq48
    second50 := pq50
    second52 := pq52
    second54 := q54
    second55 := hl.target55
    secondLow56 := hl.targetLow56
    coefficient48 := a48
    coefficient49 := a49
    coefficient50 := a50
    coefficient51 := a51
    coefficient52 := a52
    thirdLow48 := rl48
    thirdDelay48 := rd48
    thirdHigh48 := rh48
    third49 := pr49
    third50 := pr50
    third51 := pr51
    thirdLow52 := rl52
    thirdDelay52 := rd52
    coefficient53Lower := low53
    coefficient53Upper := up53
    thirdLow53 := lo53
    thirdDelay53 := de53
    coefficient54Relation := eq54
    coefficient54Bound := up54
    coefficient55Bound := up55
    third55 := pr55
    coefficient56Relation := eq56
    high54_branch := hk54
  }

/-- A necessary B=1 disjunction retaining the actual first-target highs. -/
theorem b_one_high_fifty_fiftyfour
    (B : Branches) (p q r : Profile) (y z : Column)
    (hfirst : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p)
    (hsecond : Link p y q) (hthird : Link q z r)
    (hr : ∀ i : Time, Valid i.val (r i))
    (j : Epoch) (hB : B j=1) :
    1≤(p (at80 j 50)).hi+(p (at80 j 54)).hi := by
  by_cases hz : (p (at80 j 50)).hi=0
  · have hc:=b_one_zero_fifty B p q r y z hfirst hsecond hthird hr j hB hz
    have h54:=hc.high54
    omega
  · omega

/-- One first-column word works in all epochs of any supplied four-Link
chain. The fourth Link supplies r validity; the final profile s is arbitrary. -/
theorem donor_four_links_late_constraints
    (x y z w : Column) (p q r s : Profile)
    (h0 : Link (donorProfile 0) x p)
    (h1 : Link p y q) (h2 : Link q z r) (h3 : Link r w s) :
    ∃ B : Branches,
      x=patchedColumn (fun _ => 1) B (donorColumn 0) ∧
      patchedProfile (fun _ => 1) B p=p ∧
      ∀ j : Epoch, B j=1 →
        1≤(p (at80 j 50)).hi+(p (at80 j 54)).hi ∧
        ((p (at80 j 50)).hi=0 → ZeroFiftyReadout p q r z j) := by
  obtain ⟨B,hx,hp⟩:=donor_three_links_first_column x y z p q r h0 h1 h2
  have hf : Link (donorProfile 0)
      (patchedColumn (fun _ => 1) B (donorColumn 0)) p := by
    simpa only [hx] using h0
  have hr : ∀ i : Time, Valid i.val (r i) := fun i => (h3 i).1
  refine ⟨B,hx,hp,?_⟩
  intro j hB
  exact ⟨b_one_high_fifty_fiftyfour B p q r y z hf h1 h2 hr j hB,
    fun hz => b_one_zero_fifty B p q r y z hf h1 h2 hr j hB hz⟩

#print axioms b_one_zero_fifty
#print axioms b_one_high_fifty_fiftyfour
#print axioms donor_four_links_late_constraints
end Rec0Rotation.CompactDonorThirdSeam4856
