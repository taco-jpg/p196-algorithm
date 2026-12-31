import CompactDonorColumn
import CompactSpatialOutgoingTransfer
import Lean.PrivateName

/-! Complete first-column classification at the original donor cut zero.
The target is the SAME actual profile. Its validity is explicit, or supplied
by a following Link. Accepted deleting-column uniqueness, ordinary-block
arithmetic and the two exceptional scalar windows are reused. -/
namespace Rec0Rotation.CompactDonorFirstColumn
open Agent120.Neutral LatticeBand P8UniversalPump W20Spatial W20ScalarT240
open Rec0Rotation.CompactDonorBranchPatch
open Rec0Rotation.CompactDonorColumn
open Rec0Rotation.CompactSpatialOutgoingTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "firstOriginalPhase" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactRootPredecessor
    `Rec0Rotation.CompactRootPredecessor.step_phase))
macro "firstDonorAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.donor_at))
macro "firstPhaseAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.phase_at))
macro "firstEpochAt" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorBranchPatch
    `Rec0Rotation.CompactDonorBranchPatch.epoch_at))
macro "firstZeroAnchors" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactDonorColumn
    `Rec0Rotation.CompactDonorColumn.zero_column_anchors))
macro "firstHeadPeriodic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactPeriodicHeadFootprint
    `Rec0Rotation.CompactPeriodicHeadFootprint.donor_head_periodic))
macro "firstHeadData" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData))
macro "firstBlockData" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.blockData))
macro "firstDonorHead" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.donorHead))
macro "firstHeadsAll" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.heads_all))
macro "firstPortsAll" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ports_all))
macro "firstPairArithmetic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.pair_arithmetic))
macro "firstAppendArithmetic" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.append_arithmetic))
macro "firstScalarCompatible" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.ScalarCompatible))
macro "firstScalarAll" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.scalar_all))
macro "firstWindowA" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.scalar_twenty_four))
macro "firstWindowB" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactExceptionalFlagWindows
    `Rec0Rotation.CompactExceptionalFlagWindows.scalar_forty_four))

macro "firstHeadLo1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.lo1))
macro "firstHeadHi1" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.hi1))
macro "firstHeadLo2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.lo2))
macro "firstHeadHi2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.hi2))
macro "firstHeadDelay2" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.delay2))
macro "firstHeadLo3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.lo3))
macro "firstHeadHi3" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.hi3))
macro "firstHeadX" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.x))
macro "firstHeadY" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.y))
macro "firstHeadZ" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.z))
macro "firstHeadW" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactHeadFootprint
    `Rec0Rotation.CompactHeadFootprint.HeadData.w))

private def sample (j : Epoch) (n : Nat) : Time :=
  ⟨(80*j.val+n)%240,by omega⟩

private theorem sample_at (j : Epoch) (r : Fin 80) :
    sample j r.val=at80 j r := by
  apply Fin.ext
  have hj:=j.isLt
  have hr:=r.isLt
  dsimp only [sample,at80]
  omega

private theorem sample_tick (j : Epoch) (n : Nat) :
    tick (sample j n)=sample j (n+1) := by
  apply Fin.ext
  dsimp only [tick,sample]
  omega

private theorem sample_four (j : Epoch) (n : Nat) :
    (sample j n).val%4=n%4 := by
  dsimp only [sample]
  omega

private theorem head_mod (n : Nat) :
    firstDonorHead n=firstDonorHead (n%80) := by
  have h:=firstHeadPeriodic (n/80) (n%80)
  have hn : 80*(n/80)+n%80=n := by omega
  rw [hn] at h
  exact h

private theorem sample_column (j : Epoch) (n : Nat) :
    donorColumn 0 (sample j n)=firstDonorHead n := by
  have hm : (sample j n).val%80=n%80 := by
    dsimp only [sample]
    omega
  calc
    donorColumn 0 (sample j n)=firstDonorHead (sample j n).val := by
      rfl
    _=firstDonorHead ((sample j n).val%80) := head_mod _
    _=firstDonorHead (n%80) := congrArg _ hm
    _=firstDonorHead n := (head_mod n).symm

private theorem deleting_fixed (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p)
    (i : Time) (hi : i.val%4=0) :
    x i=donorColumn 0 i := by
  obtain ⟨O,M,_,hx,_⟩ :=
    (outgoing_transfer_iff (donorProfile 0) (donor_profile_valid 0) p x).mp ⟨hp,h⟩
  obtain ⟨O',M',_,hx',_⟩ :=
    (outgoing_transfer_iff (donorProfile 0) (donor_profile_valid 0)
      (donorProfile 1) (donorColumn 0)).mp
        ⟨donor_profile_valid 1,donor_column_link 0 (by omega)⟩
  rw [hx,hx']
  exact (outgoing_deleting_column (donorProfile 0) O i hi).trans
    (outgoing_deleting_column (donorProfile 0) O' i hi).symm

private theorem step_sample (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (j : Epoch) (n : Nat) (hn : n<80) :
    Step (n%4) (donorPort 0 n) (x (sample j n))
      (x (sample j (n+1))) (p (sample j n)) := by
  have hd : donorProfile 0 (sample j n)=donorPort 0 n := by
    rw [sample_at j (⟨n,hn⟩ : Fin 80)]
    exact firstDonorAt j ⟨n,hn⟩
  have hs := (firstOriginalPhase (sample j n).val _ _ _ _).mp (h (sample j n))
  simpa only [sample_four,sample_tick,hd] using hs

private theorem odd_fields (t : Nat) (a b : Port) (x y : Nat)
    (ht : t%2≠0) (h : Step t a x y b) :
    x≤18 ∧ a.lo≤1 ∧ y=(x+a.lo)%10+(x+b.hi)%10 ∧
      (x+b.hi)/10=a.hi := by
  rcases h with ⟨hv,hx,_,_,hh,he,_⟩
  have h4 : t%4≠0 := by omega
  simp only [Emit,clock,advance,ht,h4,↓reduceIte] at he
  exact ⟨hx,hv.1,he.symm,hh⟩

private theorem growing_fields (a b : Port) (x y : Nat)
    (h : Step 2 a x y b) :
    x≤18 ∧ a.lo≤1 ∧ y=(x+a.lo)%10+a.delay ∧
      (x+b.hi)/10=a.hi := by
  rcases h with ⟨hv,hx,_,_,hh,he,_⟩
  have he' : y=(x+a.lo)%10+a.delay := by
    simpa [Emit,clock,advance] using he.symm
  exact ⟨hx,hv.1,he',hh⟩

private def BlockEquations (d : firstHeadData) (x y z r q s : Nat) : Prop :=
  x≤18 ∧ y≤18 ∧ z≤18 ∧ r≤1 ∧ q≤1 ∧ s≤1 ∧
  (firstHeadLo1 d)≤1 ∧ (firstHeadLo2 d)≤1 ∧ (firstHeadLo3 d)≤1 ∧
  y=(x+(firstHeadLo1 d))%10+(x+r)%10 ∧
  z=(y+(firstHeadLo2 d))%10+(firstHeadDelay2 d) ∧
  (firstHeadW d)=(z+(firstHeadLo3 d))%10+(z+s)%10 ∧
  (x+r)/10=(firstHeadHi1 d) ∧ (y+q)/10=(firstHeadHi2 d) ∧ (z+s)/10=(firstHeadHi3 d)

private theorem block_equations (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p)
    (j : Epoch) (k : Fin 20) :
    ∃ r q s : Nat, BlockEquations (firstBlockData k)
      (x (sample j (4*k.val+1))) (x (sample j (4*k.val+2)))
      (x (sample j (4*k.val+3))) r q s := by
  let d:=firstBlockData k
  have hk:=k.isLt
  have hp1:= (firstPortsAll k).1
  have hp2:= (firstPortsAll k).2.1
  have hp3:= (firstPortsAll k).2.2
  have h1 : Step 1 (⟨(firstHeadLo1 d),(firstHeadHi1 d),0⟩ : Port)
      (x (sample j (4*k.val+1))) (x (sample j (4*k.val+2)))
      (p (sample j (4*k.val+1))) := by
    have ht : (4*k.val+1)%4=1 := by omega
    simpa only [ht,hp1,Nat.add_assoc] using
      step_sample x p h j (4*k.val+1) (by omega)
  have h2 : Step 2 (⟨(firstHeadLo2 d),(firstHeadHi2 d),(firstHeadDelay2 d)⟩ : Port)
      (x (sample j (4*k.val+2))) (x (sample j (4*k.val+3)))
      (p (sample j (4*k.val+2))) := by
    have ht : (4*k.val+2)%4=2 := by omega
    simpa only [ht,hp2,Nat.add_assoc] using
      step_sample x p h j (4*k.val+2) (by omega)
  have h3 : Step 3 (⟨(firstHeadLo3 d),(firstHeadHi3 d),0⟩ : Port)
      (x (sample j (4*k.val+3))) (x (sample j (4*k.val+4)))
      (p (sample j (4*k.val+3))) := by
    have ht : (4*k.val+3)%4=3 := by omega
    simpa only [ht,hp3,Nat.add_assoc] using
      step_sample x p h j (4*k.val+3) (by omega)
  have hw : x (sample j (4*k.val+4))=(firstHeadW d) := by
    have ht : (sample j (4*k.val+4)).val%4=0 := by
      rw [sample_four]
      omega
    exact (deleting_fixed x p h hp _ ht).trans
      ((sample_column j _).trans (firstHeadsAll k).2.2.2)
  obtain ⟨hx,hl1,he1,ho1⟩ := odd_fields 1 _ _ _ _ (by omega) h1
  obtain ⟨hy,hl2,he2,ho2⟩ := growing_fields _ _ _ _ h2
  obtain ⟨hz,hl3,he3,ho3⟩ := odd_fields 3 _ _ _ _ (by omega) h3
  rw [hw] at he3
  exact ⟨(p (sample j (4*k.val+1))).hi,
    (p (sample j (4*k.val+2))).hi,(p (sample j (4*k.val+3))).hi,
    hx,hy,hz,(hp _).2.1,(hp _).2.1,(hp _).2.1,
    hl1,hl2,hl3,he1,he2,he3,ho1,ho2,ho3⟩

private theorem ordinary_arithmetic (k : Fin 20) (h6 : k.val≠6)
    (h11 : k.val≠11) (x y z r q s : Nat)
    (h : BlockEquations (firstBlockData k) x y z r q s) :
    x=(firstHeadX (firstBlockData k)) ∧ y=(firstHeadY (firstBlockData k)) ∧ z=(firstHeadZ (firstBlockData k)) := by
  let d:=firstBlockData k
  rcases h with ⟨hx,hy,hz,hr,hq,hs,hl1,hl2,hl3,he1,he2,he3,ho1,ho2,ho3⟩
  obtain ⟨a,ha,haL,haU,hrL,hrU,hae⟩ :=
    firstPairArithmetic x (firstHeadLo1 d) r (firstHeadHi1 d) y hx hl1 he1 ho1
  obtain ⟨b,hb,hbL,hbU,hqL,hqU,hbe⟩ :=
    firstAppendArithmetic y (firstHeadLo2 d) q (firstHeadHi2 d) (firstHeadDelay2 d) z hy hl2 he2 ho2
  obtain ⟨c,hc,hcL,hcU,hsL,hsU,hce⟩ :=
    firstPairArithmetic z (firstHeadLo3 d) s (firstHeadHi3 d) (firstHeadW d) hz hl3 he3 ho3
  have hcpt : firstScalarCompatible d x y z r q s a b c :=
    ⟨hx,hy,hz,hr,hq,hs,ha,hb,hc,haL,haU,hrL,hrU,hae,
      hbL,hbU,hqL,hqU,hbe,hcL,hcU,hsL,hsU,hce⟩
  exact firstScalarAll k h6 h11 x y z r q s a b c hcpt

/- The auxiliary a/beta parameters below are algebraic witnesses for the
accepted scalar-window lemmas. They are not asserted to be a physical row.
The X/Y/Z values remain the SAME three actual column coefficients. -/
private theorem six_arithmetic (x y z r q s : Nat)
    (h : BlockEquations (firstBlockData (6 : Fin 20)) x y z r q s) :
    (x=6 ∧ y=12 ∧ z=9) ∨ (x=8 ∧ y=17 ∧ z=14) := by
  change x≤18 ∧ y≤18 ∧ z≤18 ∧ r≤1 ∧ q≤1 ∧ s≤1 ∧
    0≤1 ∧ 1≤1 ∧ 0≤1 ∧
    y=(x+0)%10+(x+r)%10 ∧ z=(y+1)%10+6 ∧
    9=(z+0)%10+(z+s)%10 ∧
    (x+r)/10=0 ∧ (y+q)/10=1 ∧ (z+s)/10=1 at h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,_,_,_,he1,he2,he3,ho1,ho2,ho3⟩
  simp only [Nat.add_zero] at he1 he3
  have hxr : x+r<10 := by omega
  have hxl : x<10 := by omega
  have hlinear : y=2*x+r := by
    rw [Nat.mod_eq_of_lt hxl,Nat.mod_eq_of_lt hxr] at he1
    omega
  have hyl : 9≤y := by omega
  have hzl : 9≤z := by omega
  have hxl' : 5≤x := by
    by_cases hlarge : 5≤x
    · exact hlarge
    · exfalso
      have hy9 : y=9 := by omega
      rw [hy9] at he2
      have hz6 : z=6 := by simpa using he2
      omega
  have hw1 : x-5+1<10 := by omega
  have hw0 : x-5+0<10 := by omega
  have hw : x=(x-5+1)%10+4+(x-5+0)/10 := by
    rw [Nat.mod_eq_of_lt hw1,Nat.div_eq_of_lt hw0]
    omega
  have hwin := firstWindowA (x-5) 0 x r y q z s
    (by omega) (by omega) hr hq hs hy hw he1 ho1 ho2 he2 he3 ho3
  rcases hwin.1 with ha | ha
  · exact Or.inl ⟨ha.1,ha.2.1,ha.2.2.1⟩
  · exact Or.inr ⟨ha.1,ha.2.1,ha.2.2.1⟩

private theorem eleven_arithmetic (x y z r q s : Nat)
    (h : BlockEquations (firstBlockData (11 : Fin 20)) x y z r q s) :
    (x=4 ∨ x=9) ∧ y=9 ∧ z=13 := by
  change x≤18 ∧ y≤18 ∧ z≤18 ∧ r≤1 ∧ q≤1 ∧ s≤1 ∧
    1≤1 ∧ 0≤1 ∧ 1≤1 ∧
    y=(x+1)%10+(x+r)%10 ∧ z=(y+0)%10+4 ∧
    7=(z+1)%10+(z+s)%10 ∧
    (x+r)/10=0 ∧ (y+q)/10=1 ∧ (z+s)/10=1 at h
  rcases h with ⟨hx,hy,hz,hr,hq,hs,_,_,_,he1,he2,he3,ho1,ho2,ho3⟩
  simp only [Nat.add_zero] at he2
  have hxl : x<10 := by omega
  have hyl : 9≤y := by omega
  have hm1 := Nat.mod_add_div (x+1) 10
  have hm2 := Nat.mod_add_div (x+r) 10
  have hxl' : 3≤x := by omega
  have hw0 : x-3<10 := by omega
  have hw1 : x-3+0<10 := by omega
  have hw : x=(x-3)%10+3+(x-3+0)/10 := by
    rw [Nat.mod_eq_of_lt hw0,Nat.div_eq_of_lt hw1]
    omega
  have hwin := firstWindowB (x-3) 0 x r y q z s
    (by omega) (by omega) hr hq hs hy hw he1 ho1 ho2 he2 he3 ho3
  refine ⟨?_,hwin.2.1,hwin.2.2.1⟩
  rcases hwin.1 with ha | ha
  · exact Or.inl ha.1
  · exact Or.inr ha.1

private theorem a_choices (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p) (j : Epoch) :
    (x (at80 j 25)=6 ∧ x (at80 j 26)=12 ∧ x (at80 j 27)=9) ∨
      (x (at80 j 25)=8 ∧ x (at80 j 26)=17 ∧ x (at80 j 27)=14) := by
  obtain ⟨r,q,s,hb⟩ := block_equations x p h hp j (6 : Fin 20)
  have ha := six_arithmetic _ _ _ r q s hb
  have h25 : sample j 25=at80 j 25 := sample_at j 25
  have h26 : sample j 26=at80 j 26 := sample_at j 26
  have h27 : sample j 27=at80 j 27 := sample_at j 27
  change (x (sample j 25)=6 ∧ x (sample j 26)=12 ∧ x (sample j 27)=9) ∨
    (x (sample j 25)=8 ∧ x (sample j 26)=17 ∧ x (sample j 27)=14) at ha
  simpa only [h25,h26,h27] using ha

private theorem b_choices (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p) (j : Epoch) :
    (x (at80 j 45)=4 ∨ x (at80 j 45)=9) ∧
      x (at80 j 46)=9 ∧ x (at80 j 47)=13 := by
  obtain ⟨r,q,s,hb⟩ := block_equations x p h hp j (11 : Fin 20)
  have ha := eleven_arithmetic _ _ _ r q s hb
  have h45 : sample j 45=at80 j 45 := sample_at j 45
  have h46 : sample j 46=at80 j 46 := sample_at j 46
  have h47 : sample j 47=at80 j 47 := sample_at j 47
  change (x (sample j 45)=4 ∨ x (sample j 45)=9) ∧
    x (sample j 46)=9 ∧ x (sample j 47)=13 at ha
  simpa only [h45,h46,h47] using ha

private def aWord (x : Column) : Branches := fun j =>
  if x (at80 j 25)=6 then 0 else 1

private def bWord (x : Column) : Branches := fun j =>
  if x (at80 j 45)=4 then 0 else 1

private theorem selected_heads (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p) :
    SelectedHeads (aWord x) (bWord x) x := by
  intro j
  have ha:=a_choices x p h hp j
  have hb:=b_choices x p h hp j
  have hA : x (at80 j 25)=6+2*(aWord x j).val ∧
      x (at80 j 26)=12+5*(aWord x j).val ∧
      x (at80 j 27)=9+5*(aWord x j).val := by
    rcases ha with ⟨h25,h26,h27⟩ | ⟨h25,h26,h27⟩ <;>
      simp [aWord,h25,h26,h27]
  have hB : x (at80 j 45)=4+5*(bWord x j).val := by
    rcases hb.1 with h45 | h45 <;> simp [bWord,h45]
  exact ⟨hA.1,hA.2.1,hA.2.2,hB⟩

private theorem block_values (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p)
    (j : Epoch) (k : Fin 20) :
    x (sample j (4*k.val+1))=
        (if k.val=6 then 6+2*(aWord x j).val
         else if k.val=11 then 4+5*(bWord x j).val else (firstHeadX (firstBlockData k))) ∧
    x (sample j (4*k.val+2))=
        (if k.val=6 then 12+5*(aWord x j).val else (firstHeadY (firstBlockData k))) ∧
    x (sample j (4*k.val+3))=
        (if k.val=6 then 9+5*(aWord x j).val else (firstHeadZ (firstBlockData k))) := by
  by_cases h6 : k.val=6
  · have hk : k=(6 : Fin 20) := by
      apply Fin.ext
      exact h6
    subst k
    have hs:=selected_heads x p h hp j
    have h25 : sample j 25=at80 j 25 := sample_at j 25
    have h26 : sample j 26=at80 j 26 := sample_at j 26
    have h27 : sample j 27=at80 j 27 := sample_at j 27
    change x (sample j 25)=6+2*(aWord x j).val ∧
      x (sample j 26)=12+5*(aWord x j).val ∧
      x (sample j 27)=9+5*(aWord x j).val
    have hs' : x (at80 j 25)=6+2*(aWord x j).val ∧
        x (at80 j 26)=12+5*(aWord x j).val ∧
        x (at80 j 27)=9+5*(aWord x j).val := ⟨hs.1,hs.2.1,hs.2.2.1⟩
    simpa only [h25,h26,h27] using hs'
  by_cases h11 : k.val=11
  · have hk : k=(11 : Fin 20) := by
      apply Fin.ext
      exact h11
    subst k
    have hs:=selected_heads x p h hp j
    have hb:=b_choices x p h hp j
    have h45 : sample j 45=at80 j 45 := sample_at j 45
    have h46 : sample j 46=at80 j 46 := sample_at j 46
    have h47 : sample j 47=at80 j 47 := sample_at j 47
    change x (sample j 45)=4+5*(bWord x j).val ∧
      x (sample j 46)=9 ∧ x (sample j 47)=13
    have hs' : x (at80 j 45)=4+5*(bWord x j).val ∧
        x (at80 j 46)=9 ∧ x (at80 j 47)=13 := ⟨hs.2.2.2,hb.2.1,hb.2.2⟩
    simpa only [h45,h46,h47] using hs'
  obtain ⟨r,q,s,hb⟩:=block_equations x p h hp j k
  have ho:=ordinary_arithmetic k h6 h11 _ _ _ r q s hb
  simpa only [h6,h11,↓reduceIte] using ho

private theorem sample_phase_epoch (j : Epoch) (n : Nat) (hn : n<80) :
    phase (sample j n)=n ∧ epoch (sample j n)=j := by
  have ht : sample j n=at80 j (⟨n,hn⟩ : Fin 80) := sample_at j ⟨n,hn⟩
  rw [ht]
  exact ⟨firstPhaseAt j ⟨n,hn⟩,firstEpochAt j ⟨n,hn⟩⟩

private theorem block_column (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p)
    (j : Epoch) (k : Fin 20) :
    x (sample j (4*k.val+1))=
      patchedColumn (aWord x) (bWord x) (donorColumn 0) (sample j (4*k.val+1)) ∧
    x (sample j (4*k.val+2))=
      patchedColumn (aWord x) (bWord x) (donorColumn 0) (sample j (4*k.val+2)) ∧
    x (sample j (4*k.val+3))=
      patchedColumn (aWord x) (bWord x) (donorColumn 0) (sample j (4*k.val+3)) := by
  have hk:=k.isLt
  have hv:=block_values x p h hp j k
  have hd1 : donorColumn 0 (sample j (4*k.val+1))=(firstHeadX (firstBlockData k)) :=
    (sample_column j _).trans (firstHeadsAll k).1
  have hd2 : donorColumn 0 (sample j (4*k.val+2))=(firstHeadY (firstBlockData k)) :=
    (sample_column j _).trans (firstHeadsAll k).2.1
  have hd3 : donorColumn 0 (sample j (4*k.val+3))=(firstHeadZ (firstBlockData k)) :=
    (sample_column j _).trans (firstHeadsAll k).2.2.1
  have ht1:=sample_phase_epoch j (4*k.val+1) (by omega)
  have ht2:=sample_phase_epoch j (4*k.val+2) (by omega)
  have ht3:=sample_phase_epoch j (4*k.val+3) (by omega)
  have h125 : (4*k.val+1=25) ↔ k.val=6 := by omega
  have h145 : (4*k.val+1=45) ↔ k.val=11 := by omega
  have h226 : (4*k.val+2=26) ↔ k.val=6 := by omega
  have h327 : (4*k.val+3=27) ↔ k.val=6 := by omega
  have h126 : 4*k.val+1≠26 := by omega
  have h127 : 4*k.val+1≠27 := by omega
  have h225 : 4*k.val+2≠25 := by omega
  have h227 : 4*k.val+2≠27 := by omega
  have h245 : 4*k.val+2≠45 := by omega
  have h325 : 4*k.val+3≠25 := by omega
  have h326 : 4*k.val+3≠26 := by omega
  have h345 : 4*k.val+3≠45 := by omega
  refine ⟨?_,?_,?_⟩
  · simpa only [patchedColumn,ht1.1,ht1.2,hd1,h125,h145,h126,h127,↓reduceIte]
      using hv.1
  · simpa only [patchedColumn,ht2.1,ht2.2,hd2,h226,h225,h227,h245,↓reduceIte]
      using hv.2.1
  · simpa only [patchedColumn,ht3.1,ht3.2,hd3,h327,h325,h326,h345,↓reduceIte]
      using hv.2.2

private theorem column_complete (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p) :
    x=patchedColumn (aWord x) (bWord x) (donorColumn 0) := by
  funext i
  have hv:=i.isLt
  have hph : phase i<80 := by dsimp only [phase]; omega
  by_cases h0 : i.val%4=0
  · have h25 : phase i≠25 := by dsimp only [phase]; omega
    have h26 : phase i≠26 := by dsimp only [phase]; omega
    have h27 : phase i≠27 := by dsimp only [phase]; omega
    have h45 : phase i≠45 := by dsimp only [phase]; omega
    simpa only [patchedColumn,h25,h26,h27,h45,↓reduceIte] using
      deleting_fixed x p h hp i h0
  let j:=epoch i
  let k : Fin 20:=⟨phase i/4,by omega⟩
  have hk : k.val=phase i/4 := rfl
  have hr : phase i=4*k.val+1 ∨ phase i=4*k.val+2 ∨ phase i=4*k.val+3 := by
    dsimp only [phase] at hk ⊢
    omega
  have hb:=block_column x p h hp j k
  rcases hr with hr | hr | hr
  · have he : sample j (4*k.val+1)=i := by
      apply Fin.ext
      change (80*(i.val/80)+(4*k.val+1))%240=i.val
      dsimp only [phase] at hr
      omega
    simpa only [he] using hb.1
  · have he : sample j (4*k.val+2)=i := by
      apply Fin.ext
      change (80*(i.val/80)+(4*k.val+2))%240=i.val
      dsimp only [phase] at hr
      omega
    simpa only [he] using hb.2.1
  · have he : sample j (4*k.val+3)=i := by
      apply Fin.ext
      change (80*(i.val/80)+(4*k.val+3))%240=i.val
      dsimp only [phase] at hr
      omega
    simpa only [he] using hb.2.2

private theorem actual_anchors (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p) :
    Anchors x := by
  intro j
  have ha:=firstZeroAnchors j
  have h24 : x (at80 j 24)=donorColumn 0 (at80 j 24) :=
    deleting_fixed x p h hp _ (by dsimp only [at80]; omega)
  have h28 : x (at80 j 28)=donorColumn 0 (at80 j 28) :=
    deleting_fixed x p h hp _ (by dsimp only [at80]; omega)
  have h44 : x (at80 j 44)=donorColumn 0 (at80 j 44) :=
    deleting_fixed x p h hp _ (by dsimp only [at80]; omega)
  have hb:=b_choices x p h hp j
  exact ⟨h24.trans ha.1,h28.trans ha.2.1,h44.trans ha.2.2.1,hb.2.1⟩

/-- Every actual first column with a valid target belongs to the original
two-word family. The supplied target itself satisfies patch_complete;
its high fields and all unsupported times are not replaced. -/
theorem donor_first_column_complete (x : Column) (p : Profile)
    (h : Link (donorProfile 0) x p) (hp : ValidProfile p) :
    ∃ A B : Branches,
      x=patchedColumn A B (donorColumn 0) ∧ patchedProfile A B p=p := by
  refine ⟨aWord x,bWord x,column_complete x p h hp,?_⟩
  exact (patch_complete (aWord x) (bWord x) x p h hp
    (actual_anchors x p h hp) (selected_heads x p h hp)).2

/-- A following SAME Link supplies exactly the target validity needed
above. Its own target and coefficient column remain arbitrary. -/
theorem donor_two_links_first_column (x y : Column) (p q : Profile)
    (h : Link (donorProfile 0) x p) (hn : Link p y q) :
    ∃ A B : Branches,
      x=patchedColumn A B (donorColumn 0) ∧ patchedProfile A B p=p := by
  exact donor_first_column_complete x p h (fun i => (hn i).1)

/-- Exact existence characterization for the full first column. The reverse
direction reuses the accepted original donor-side branch construction. -/
theorem donor_first_column_iff (x : Column) :
    (∃ p : Profile, ValidProfile p ∧ Link (donorProfile 0) x p) ↔
      ∃ A B : Branches, x=patchedColumn A B (donorColumn 0) := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨A,B,hx,_⟩:=donor_first_column_complete x p h hp
    exact ⟨A,B,hx⟩
  · rintro ⟨A,B,hx⟩
    have h:=zero_cut_branch_family A B
    refine ⟨patchedProfile A B (donorProfile 1),h.2,?_⟩
    simpa only [hx] using h.1

#print axioms donor_first_column_complete
#print axioms donor_two_links_first_column
#print axioms donor_first_column_iff
end Rec0Rotation.CompactDonorFirstColumn
