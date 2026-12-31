import CompactSpatialIncomingTransfer
import Lean.PrivateName

/-! Exact one-layer grouping of the original Time240 predecessor transfer.
There are sixty disjoint four-time groups, starting at phases2/3/0/1.
Each group uses a Fin16 code for M2/O3/M0/O1. The target profile remains
fixed throughout this theorem; successive spatial layers are not independent.
The target high-carry bound is explicit, as in the original transfer. -/
namespace Rec0Rotation.CompactSpatialIncomingGroups
open W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactSpatialIncomingTransfer
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Lean in
macro "incomingGroupsConstruct" : term =>
  return mkIdent (mkPrivateNameCore `CompactSpatialIncomingTransfer
    `Rec0Rotation.CompactSpatialIncomingTransfer.link_of_compatible)

abbrev Group := Fin 60
abbrev Choice := Fin 16

/-- The final group is238,239,0,1, with the next growing time2. -/
def atTime (b : Group) (r : Fin 4) : Time :=
  ⟨(4*b.val+2+r.val)%240,by omega⟩

def afterTime (b : Group) : Time := ⟨(4*b.val+6)%240,by omega⟩

def groupOf (i : Time) : Group :=
  ⟨((i.val+238)%240)/4,by have h:=i.isLt; omega⟩

def positionOf (i : Time) : Fin 4 :=
  ⟨((i.val+238)%240)%4,by omega⟩

def choiceLow2 (c : Choice) : Fin 2 := ⟨c.val%2,by omega⟩
def choiceOdd3 (c : Choice) : Fin 2 := ⟨(c.val/2)%2,by omega⟩
def choiceLow0 (c : Choice) : Fin 2 := ⟨(c.val/4)%2,by omega⟩
def choiceOdd1 (c : Choice) : Fin 2 :=
  ⟨c.val/8,by have h:=c.isLt; omega⟩

def packChoice (m2 o3 m0 o1 : Fin 2) : Choice :=
  ⟨m2.val+2*o3.val+4*m0.val+8*o1.val,by
    have h2:=m2.isLt
    have h3:=o3.isLt
    have h0:=m0.isLt
    have h1:=o1.isLt
    omega⟩

/-- Values of O at even times are unused by the transfer. -/
def localOdd (c : Choice) (i : Time) : Fin 2 :=
  if i.val%4=3 then choiceOdd3 c else choiceOdd1 c

/-- Values of M at odd times are unused by the transfer. -/
def localLow (c : Choice) (i : Time) : Fin 2 :=
  if i.val%4=2 then choiceLow2 c else choiceLow0 c

def chosenOdd (K : Group → Choice) (i : Time) : Fin 2 :=
  localOdd (K (groupOf i)) i

def chosenLow (K : Group → Choice) (i : Time) : Fin 2 :=
  localLow (K (groupOf i)) i

def observedChoice (O M : Time → Fin 2) (b : Group) : Choice :=
  packChoice (M (atTime b 0)) (O (atTime b 1))
    (M (atTime b 2)) (O (atTime b 3))

/-- The exact per-time arithmetic body of CarryCompatible.
No Step, Link, existential column, or target Valid premise is hidden here. -/
def ArithmeticAt (q : Profile) (O M : Time → Fin 2) (i : Time) : Prop :=
  let x:=predecessorColumn q O i
  let y:=predecessorColumn q O (tick i)
  let l:=predecessorLow q O M i
  x≤18 ∧ (x+l)/10=(q i).lo ∧
  if i.val%2=0 then
    if i.val%4=0 then (q i).delay≤y ∧ y≤(q i).delay+9
    else (q i).delay≤9 ∧ (x+l)%10≤y ∧ y≤(x+l)%10+9
  else
    (q i).delay=0 ∧
    if (O i).val=1 then y=9 ∧ (q i).lo≠(q i).hi
    else (q i).hi≤y+20*(q i).lo ∧ (x+(q i).hi)/10=(q i).lo

def GroupCompatible (q : Profile) (b : Group) (c : Choice) : Prop :=
  ∀ r : Fin 4, ArithmeticAt q (localOdd c) (localLow c) (atTime b r)

/-- Full prescribed-source equality includes lo, hi, and delay at every time. -/
def GroupMatches (p q : Profile) (b : Group) (c : Choice) : Prop :=
  GroupCompatible q b c ∧
  ∀ r : Fin 4,
    p (atTime b r)=
      predecessorProfile q (localOdd c) (localLow c) (atTime b r)

/-- With a prescribed source, only the two odd exception bits remain free. -/
abbrev OddChoice := Fin 4

def pairOdd3 (e : OddChoice) : Fin 2 := ⟨e.val%2,by omega⟩
def pairOdd1 (e : OddChoice) : Fin 2 := ⟨e.val/2,by have h:=e.isLt; omega⟩

def packOddPair (o3 o1 : Fin 2) : OddChoice :=
  ⟨o3.val+2*o1.val,by have h3:=o3.isLt; have h1:=o1.isLt; omega⟩

def prescribedLow (p : Profile) (hlo : ∀ i, (p i).lo≤1) (i : Time) : Fin 2 :=
  ⟨(p i).lo,by have h:=hlo i; omega⟩

def prescribedChoice (p : Profile) (hlo : ∀ i, (p i).lo≤1)
    (b : Group) (e : OddChoice) : Choice :=
  packChoice (prescribedLow p hlo (atTime b 0)) (pairOdd3 e)
    (prescribedLow p hlo (atTime b 2)) (pairOdd1 e)

private theorem low2_pack (m2 o3 m0 o1 : Fin 2) :
    choiceLow2 (packChoice m2 o3 m0 o1)=m2 := by
  apply Fin.ext
  have h2:=m2.isLt
  have h3:=o3.isLt
  have h0:=m0.isLt
  have h1:=o1.isLt
  dsimp [choiceLow2,packChoice]
  omega

private theorem odd3_pack (m2 o3 m0 o1 : Fin 2) :
    choiceOdd3 (packChoice m2 o3 m0 o1)=o3 := by
  apply Fin.ext
  have h2:=m2.isLt
  have h3:=o3.isLt
  have h0:=m0.isLt
  have h1:=o1.isLt
  dsimp [choiceOdd3,packChoice]
  omega

private theorem low0_pack (m2 o3 m0 o1 : Fin 2) :
    choiceLow0 (packChoice m2 o3 m0 o1)=m0 := by
  apply Fin.ext
  have h2:=m2.isLt
  have h3:=o3.isLt
  have h0:=m0.isLt
  have h1:=o1.isLt
  dsimp [choiceLow0,packChoice]
  omega

private theorem odd1_pack (m2 o3 m0 o1 : Fin 2) :
    choiceOdd1 (packChoice m2 o3 m0 o1)=o1 := by
  apply Fin.ext
  have h2:=m2.isLt
  have h3:=o3.isLt
  have h0:=m0.isLt
  have h1:=o1.isLt
  dsimp [choiceOdd1,packChoice]
  omega

private theorem pack_bits (c : Choice) :
    packChoice (choiceLow2 c) (choiceOdd3 c) (choiceLow0 c) (choiceOdd1 c)=c := by
  apply Fin.ext
  have hc:=c.isLt
  dsimp [packChoice,choiceLow2,choiceOdd3,choiceLow0,choiceOdd1]
  omega

private theorem group_at (b : Group) (r : Fin 4) :
    groupOf (atTime b r)=b := by
  apply Fin.ext
  have hb:=b.isLt
  have hr:=r.isLt
  dsimp [groupOf,atTime]
  omega

private theorem position_at (b : Group) (r : Fin 4) :
    positionOf (atTime b r)=r := by
  apply Fin.ext
  have hb:=b.isLt
  have hr:=r.isLt
  dsimp [positionOf,atTime]
  omega

private theorem at_recover (i : Time) :
    atTime (groupOf i) (positionOf i)=i := by
  apply Fin.ext
  have hi:=i.isLt
  dsimp [atTime,groupOf,positionOf]
  omega

private theorem at_phase (b : Group) (r : Fin 4) :
    (atTime b r).val%4=(2+r.val)%4 := by
  have hb:=b.isLt
  have hr:=r.isLt
  dsimp [atTime]
  omega

private theorem at_parity (b : Group) (r : Fin 4) :
    (atTime b r).val%2=r.val%2 := by
  have hb:=b.isLt
  have hr:=r.isLt
  dsimp [atTime]
  omega

private theorem after_phase (b : Group) : (afterTime b).val%4=2 := by
  have hb:=b.isLt
  dsimp [afterTime]
  omega

private theorem tick_zero (b : Group) : tick (atTime b 0)=atTime b 1 := by
  apply Fin.ext
  have hb:=b.isLt
  dsimp [W20Spatial.tick,atTime]
  omega

private theorem tick_one (b : Group) : tick (atTime b 1)=atTime b 2 := by
  apply Fin.ext
  have hb:=b.isLt
  dsimp [W20Spatial.tick,atTime]
  omega

private theorem tick_two (b : Group) : tick (atTime b 2)=atTime b 3 := by
  apply Fin.ext
  have hb:=b.isLt
  dsimp [W20Spatial.tick,atTime]
  omega

private theorem tick_three (b : Group) : tick (atTime b 3)=afterTime b := by
  apply Fin.ext
  have hb:=b.isLt
  dsimp [W20Spatial.tick,atTime,afterTime]
  omega

private theorem four_cases (r : Fin 4) : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by
  have hr:=r.isLt
  have hc : r.val=0 ∨ r.val=1 ∨ r.val=2 ∨ r.val=3 := by omega
  rcases hc with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem column_agree (q : Profile) (O P : Time → Fin 2) (b : Group)
    (h3 : O (atTime b 1)=P (atTime b 1))
    (h1 : O (atTime b 3)=P (atTime b 3)) (r : Fin 4) :
    predecessorColumn q O (atTime b r)=predecessorColumn q P (atTime b r) := by
  rcases four_cases r with rfl | rfl | rfl | rfl
  all_goals
    simp [predecessorColumn,at_phase,tick_zero,tick_one,tick_two,tick_three,h3,h1]

private theorem after_column_agree (q : Profile) (O P : Time → Fin 2) (b : Group) :
    predecessorColumn q O (afterTime b)=predecessorColumn q P (afterTime b) := by
  simp only [predecessorColumn,after_phase]

private theorem next_column_agree (q : Profile) (O P : Time → Fin 2) (b : Group)
    (h3 : O (atTime b 1)=P (atTime b 1))
    (h1 : O (atTime b 3)=P (atTime b 3)) (r : Fin 4) :
    predecessorColumn q O (tick (atTime b r))=
      predecessorColumn q P (tick (atTime b r)) := by
  rcases four_cases r with rfl | rfl | rfl | rfl
  · simpa only [tick_zero] using column_agree q O P b h3 h1 1
  · simpa only [tick_one] using column_agree q O P b h3 h1 2
  · simpa only [tick_two] using column_agree q O P b h3 h1 3
  · simpa only [tick_three] using after_column_agree q O P b

private theorem low_agree (q : Profile) (O M P N : Time → Fin 2) (b : Group)
    (h3 : O (atTime b 1)=P (atTime b 1))
    (h1 : O (atTime b 3)=P (atTime b 3))
    (h2 : M (atTime b 0)=N (atTime b 0))
    (h0 : M (atTime b 2)=N (atTime b 2)) (r : Fin 4) :
    predecessorLow q O M (atTime b r)=predecessorLow q P N (atTime b r) := by
  have hthree : (3 : Fin 4).val=3 := rfl
  have hn:=next_column_agree q O P b h3 h1 r
  rcases four_cases r with rfl | rfl | rfl | rfl
  all_goals simp [predecessorLow,at_parity,h2,h0,hn,hthree]

private theorem profile_agree (q : Profile) (O M P N : Time → Fin 2) (b : Group)
    (h3 : O (atTime b 1)=P (atTime b 1))
    (h1 : O (atTime b 3)=P (atTime b 3))
    (h2 : M (atTime b 0)=N (atTime b 0))
    (h0 : M (atTime b 2)=N (atTime b 2)) (r : Fin 4) :
    predecessorProfile q O M (atTime b r)=
      predecessorProfile q P N (atTime b r) := by
  have hx:=column_agree q O P b h3 h1 r
  have hy:=next_column_agree q O P b h3 h1 r
  have hl:=low_agree q O M P N b h3 h1 h2 h0 r
  simp only [predecessorProfile,hx,hy,hl]

private theorem arithmetic_agree (q : Profile) (O M P N : Time → Fin 2) (b : Group)
    (h3 : O (atTime b 1)=P (atTime b 1))
    (h1 : O (atTime b 3)=P (atTime b 3))
    (h2 : M (atTime b 0)=N (atTime b 0))
    (h0 : M (atTime b 2)=N (atTime b 2)) (r : Fin 4) :
    ArithmeticAt q O M (atTime b r) ↔ ArithmeticAt q P N (atTime b r) := by
  have hx:=column_agree q O P b h3 h1 r
  have hy:=next_column_agree q O P b h3 h1 r
  have hl:=low_agree q O M P N b h3 h1 h2 h0 r
  rcases four_cases r with rfl | rfl | rfl | rfl
  all_goals simp [ArithmeticAt,at_parity,at_phase,hx,hy,hl,h3,h1]

private theorem observed_fields (O M : Time → Fin 2) (b : Group) :
    O (atTime b 1)=localOdd (observedChoice O M b) (atTime b 1) ∧
    O (atTime b 3)=localOdd (observedChoice O M b) (atTime b 3) ∧
    M (atTime b 0)=localLow (observedChoice O M b) (atTime b 0) ∧
    M (atTime b 2)=localLow (observedChoice O M b) (atTime b 2) := by
  have hthree : (3 : Fin 4).val=3 := rfl
  simp [localOdd,localLow,observedChoice,at_phase,
    low2_pack,odd3_pack,low0_pack,odd1_pack,hthree]

private theorem observed_profile (q : Profile) (O M : Time → Fin 2)
    (b : Group) (r : Fin 4) :
    predecessorProfile q O M (atTime b r)=
      predecessorProfile q (localOdd (observedChoice O M b))
        (localLow (observedChoice O M b)) (atTime b r) := by
  rcases observed_fields O M b with ⟨h3,h1,h2,h0⟩
  exact profile_agree q O M (localOdd (observedChoice O M b))
    (localLow (observedChoice O M b)) b h3 h1 h2 h0 r

private theorem observed_arithmetic (q : Profile) (O M : Time → Fin 2)
    (b : Group) (r : Fin 4) :
    ArithmeticAt q O M (atTime b r) ↔
      ArithmeticAt q (localOdd (observedChoice O M b))
        (localLow (observedChoice O M b)) (atTime b r) := by
  rcases observed_fields O M b with ⟨h3,h1,h2,h0⟩
  exact arithmetic_agree q O M (localOdd (observedChoice O M b))
    (localLow (observedChoice O M b)) b h3 h1 h2 h0 r

private theorem observed_chosen (K : Group → Choice) (b : Group) :
    observedChoice (chosenOdd K) (chosenLow K) b=K b := by
  have hthree : (3 : Fin 4).val=3 := rfl
  simp [observedChoice,chosenOdd,chosenLow,localOdd,localLow,
    group_at,at_phase,pack_bits,hthree]

/-- Exact factorization; every choice is one Fin16 code, not a new variable family. -/
theorem carry_iff_groups (q : Profile) (O M : Time → Fin 2) :
    CarryCompatible q O M ↔
      ∀ b : Group, GroupCompatible q b (observedChoice O M b) := by
  constructor
  · intro h b r
    exact (observed_arithmetic q O M b r).mp (h (atTime b r))
  · intro h i
    have hc:= (observed_arithmetic q O M (groupOf i) (positionOf i)).mpr
      (h (groupOf i) (positionOf i))
    simpa only [at_recover] using hc

/-- A chosen code at each group explicitly constructs the SAME full incoming Link. -/
theorem group_assignment_link (q : Profile) (hhi : ∀ i, (q i).hi≤1)
    (K : Group → Choice) (hK : ∀ b, GroupCompatible q b (K b)) :
    Link (predecessorProfile q (chosenOdd K) (chosenLow K))
      (predecessorColumn q (chosenOdd K)) q := by
  have hc : CarryCompatible q (chosenOdd K) (chosenLow K) := by
    apply (carry_iff_groups q (chosenOdd K) (chosenLow K)).mpr
    intro b
    simpa only [observed_chosen] using hK b
  exact incomingGroupsConstruct q (chosenOdd K) (chosenLow K) hhi hc

/-- One incoming layer exists exactly when all sixty independent Fin16 checks have a satisfying code. -/
theorem incoming_iff_groups (q : Profile) (hhi : ∀ i, (q i).hi≤1) :
    (∃ p : Profile, ∃ x : Column, Link p x q) ↔
      ∀ b : Group, ∃ c : Choice, GroupCompatible q b c := by
  constructor
  · rintro ⟨p,x,h⟩
    rcases (incoming_transfer_iff p q x hhi).mp h with ⟨O,M,_,_,_,_,hc⟩
    intro b
    exact ⟨observedChoice O M b,(carry_iff_groups q O M).mp hc b⟩
  · intro h
    let K : Group → Choice := fun b => Classical.choose (h b)
    have hK (b : Group) : GroupCompatible q b (K b) :=
      Classical.choose_spec (h b)
    exact ⟨predecessorProfile q (chosenOdd K) (chosenLow K),
      predecessorColumn q (chosenOdd K),group_assignment_link q hhi K hK⟩

/-- Prescribed-source equality factors with the same codes and all original Port fields. -/
theorem prescribed_source_iff (p q : Profile) (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link p x q) ↔
      ∀ b : Group, ∃ c : Choice, GroupMatches p q b c := by
  constructor
  · rintro ⟨x,h⟩
    rcases (incoming_transfer_iff p q x hhi).mp h with ⟨O,M,hp,_,_,_,hc⟩
    intro b
    refine ⟨observedChoice O M b,(carry_iff_groups q O M).mp hc b,?_⟩
    intro r
    exact (congrArg (fun P : Profile => P (atTime b r)) hp).trans
      (observed_profile q O M b r)
  · intro h
    let K : Group → Choice := fun b => Classical.choose (h b)
    have hK (b : Group) : GroupMatches p q b (K b) :=
      Classical.choose_spec (h b)
    have hc (b : Group) : GroupCompatible q b (K b) := (hK b).1
    have hp : p=predecessorProfile q (chosenOdd K) (chosenLow K) := by
      funext i
      have ha : predecessorProfile q (chosenOdd K) (chosenLow K)
          (atTime (groupOf i) (positionOf i))=
          predecessorProfile q (localOdd (K (groupOf i)))
            (localLow (K (groupOf i))) (atTime (groupOf i) (positionOf i)) := by
        simpa only [observed_chosen] using
          observed_profile q (chosenOdd K) (chosenLow K) (groupOf i) (positionOf i)
      have hb:=((hK (groupOf i)).2 (positionOf i)).trans ha.symm
      simpa only [at_recover] using hb
    refine ⟨predecessorColumn q (chosenOdd K),?_⟩
    simpa only [hp] using group_assignment_link q hhi K hc

/-- Exact original donor attachment; no cut, temporal phase, or Port field is changed. -/
theorem donor_source_iff (u : Nat) (q : Profile) (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link (fun i => donorPort u i.val) x q) ↔
      ∀ b : Group, ∃ c : Choice,
        GroupMatches (fun i => donorPort u i.val) q b c := by
  exact prescribed_source_iff (fun i => donorPort u i.val) q hhi

private theorem pair3_pack (o3 o1 : Fin 2) :
    pairOdd3 (packOddPair o3 o1)=o3 := by
  apply Fin.ext
  have h3:=o3.isLt
  have h1:=o1.isLt
  dsimp [pairOdd3,packOddPair]
  omega

private theorem pair1_pack (o3 o1 : Fin 2) :
    pairOdd1 (packOddPair o3 o1)=o1 := by
  apply Fin.ext
  have h3:=o3.isLt
  have h1:=o1.isLt
  dsimp [pairOdd1,packOddPair]
  omega

private theorem matched_choice (p q : Profile) (hlo : ∀ i, (p i).lo≤1)
    (b : Group) (c : Choice) (h : GroupMatches p q b c) :
    prescribedChoice p hlo b (packOddPair (choiceOdd3 c) (choiceOdd1 c))=c := by
  have h2 : prescribedLow p hlo (atTime b 0)=choiceLow2 c := by
    apply Fin.ext
    have hh:=congrArg Port.lo (h.2 (0 : Fin 4))
    simpa [prescribedLow,predecessorProfile,predecessorLow,localLow,
      at_parity,at_phase] using hh
  have h0 : prescribedLow p hlo (atTime b 2)=choiceLow0 c := by
    apply Fin.ext
    have hh:=congrArg Port.lo (h.2 (2 : Fin 4))
    simpa [prescribedLow,predecessorProfile,predecessorLow,localLow,
      at_parity,at_phase] using hh
  simpa only [prescribedChoice,pair3_pack,pair1_pack,h2,h0] using pack_bits c

/-- Prescribing the full source fixes both even low bits: only four local codes remain. -/
theorem prescribed_source_iff_four (p q : Profile)
    (hlo : ∀ i, (p i).lo≤1) (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link p x q) ↔
      ∀ b : Group, ∃ e : OddChoice,
        GroupMatches p q b (prescribedChoice p hlo b e) := by
  constructor
  · intro h b
    rcases (prescribed_source_iff p q hhi).mp h b with ⟨c,hc⟩
    refine ⟨packOddPair (choiceOdd3 c) (choiceOdd1 c),?_⟩
    simpa only [matched_choice p q hlo b c hc] using hc
  · intro h
    apply (prescribed_source_iff p q hhi).mpr
    intro b
    rcases h b with ⟨e,he⟩
    exact ⟨prescribedChoice p hlo b e,he⟩

/-- The four-case donor test retains its explicit original low-carry bound. -/
theorem donor_source_iff_four (u : Nat) (q : Profile)
    (hlo : ∀ i : Time, (donorPort u i.val).lo≤1)
    (hhi : ∀ i, (q i).hi≤1) :
    (∃ x : Column, Link (fun i => donorPort u i.val) x q) ↔
      ∀ b : Group, ∃ e : OddChoice,
        GroupMatches (fun i => donorPort u i.val) q b
          (prescribedChoice (fun i => donorPort u i.val) hlo b e) := by
  exact prescribed_source_iff_four (fun i => donorPort u i.val) q hlo hhi

#print axioms carry_iff_groups
#print axioms group_assignment_link
#print axioms incoming_iff_groups
#print axioms prescribed_source_iff
#print axioms donor_source_iff
#print axioms prescribed_source_iff_four
#print axioms donor_source_iff_four
end Rec0Rotation.CompactSpatialIncomingGroups
