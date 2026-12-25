import P196.NeutralNineCap.EightBulkFiniteCertificate
import P196.NeutralNineCap.EightBulkPrefixReturn

/-! Apply a checked finite deletion graph to exact periodic prefix walks.
The finite time index has the full304*k period. Its last edge is the
original closing edge; no single-lap periodicity is assumed. -/
namespace NeutralNineCap.EightBulkPrefixCertificateWalk

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkPrefixReturn
open P196.FiniteRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 1000

def stateAt (P : Nat → List Nat) (b : Nat → Nat) (t : Nat) : Vertex :=
  ⟨EightBulkTwoColumnGraph.clock t,P t,b t⟩

private def nextIndex (n : Nat) (hn : 0<n) (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,hn⟩

private def prevIndex (n : Nat) (hn : 0<n) (i : Fin n) : Fin n :=
  if h : i.val=0 then ⟨n-1,by omega⟩ else
    ⟨i.val-1,by have hi := i.isLt; omega⟩

private theorem next_prev (n : Nat) (hn : 0<n) (i : Fin n) :
    nextIndex n hn (prevIndex n hn i)=i := by
  apply Fin.ext
  by_cases hz : i.val=0
  · have hl : ¬n-1+1<n := by omega
    simp only [prevIndex,dif_pos hz,nextIndex,Fin.val_mk,dif_neg hl]
    exact hz.symm
  · have hl : i.val-1+1<n := by have hi := i.isLt; omega
    simp only [prevIndex,dif_neg hz,nextIndex,Fin.val_mk,dif_pos hl]
    omega

private theorem state_step (depth k : Nat) (P : Nat → List Nat) (b : Nat → Nat)
    (hw : PeriodicPrefixWalk depth k P b) (t : Nat) :
    Edge (stateAt P b t) (stateAt P b (t+1)) := by
  constructor
  · apply Fin.ext
    change (t+1)%304=(t%304+1)%304
    simp only [Nat.add_mod,Nat.mod_mod]
  · exact hw.2.1 t

private theorem state_periodic (depth k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hw : PeriodicPrefixWalk depth k P b) (t : Nat) :
    stateAt P b (t+304*k)=stateAt P b t := by
  have hc : EightBulkTwoColumnGraph.clock (t+304*k)=
      EightBulkTwoColumnGraph.clock t := by
    apply Fin.ext
    change (t+304*k)%304=t%304
    simp only [Nat.add_mod,Nat.mul_mod,Nat.mod_self,Nat.zero_mul,
      Nat.zero_mod,Nat.add_zero,Nat.mod_mod]
  have hp := hw.2.2 t
  simp only [stateAt,hc,hp.1,hp.2]

/-- Every actual row lies in the separately checked retained set. Domain
coverage is required at every time; rank-zero coverage is independently
required for every graph index. Neither can be replaced by native data. -/
theorem periodic_walk_in_kept (depth k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk depth k P b)
    (C : CheckedGraph Vertex Edge) (m : Nat) (kept : Fin m → Fin C.count)
    (hzero : ∀ i, C.rank i=0 → ∃ j, kept j=i)
    (hcover : ∀ t, ∃ i, C.vertex i=stateAt P b t) :
    ∀ t, ∃ j, C.vertex (kept j)=stateAt P b t := by
  have hn : 0<304*k := by omega
  intro t0
  let path : Fin (304*k) → Vertex := fun i => stateAt P b (t0+i.val)
  have hc : ∀ i, ∃ j, C.vertex j=path i := by
    intro i
    exact hcover (t0+i.val)
  have hs : ∀ i, Edge (path i) (path (nextIndex (304*k) hn i)) := by
    intro i
    by_cases hi : i.val+1<304*k
    · have h := state_step depth k P b hw (t0+i.val)
      simpa only [path,nextIndex,dif_pos hi,Nat.add_assoc] using h
    · have hend : i.val+1=304*k := by have hj := i.isLt; omega
      have h := state_step depth k P b hw (t0+i.val)
      rw [Nat.add_assoc,hend,state_periodic depth k P b hw t0] at h
      simpa only [path,nextIndex,dif_neg hi,Nat.add_zero] using h
  have h := covered_walk_in_kept C m kept hzero
    (nextIndex (304*k) hn) (prevIndex (304*k) hn)
    (next_prev (304*k) hn) path hc hs ⟨0,hn⟩
  simpa only [path,Nat.add_zero] using h

/-- A checked head property on retained states transfers to every row
of the full periodic prefix walk, with its actual clock. -/
theorem periodic_heads_of_checked_graph (depth k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat) (hk : 0<k)
    (hw : PeriodicPrefixWalk depth k P b)
    (C : CheckedGraph Vertex Edge) (m : Nat) (kept : Fin m → Fin C.count)
    (hzero : ∀ i, C.rank i=0 → ∃ j, kept j=i)
    (hcover : ∀ t, ∃ i, C.vertex i=stateAt P b t)
    (hhead : ∀ j, (C.vertex (kept j)).cells.headD 0=
      (word (C.vertex (kept j)).phase.val).headD 0) :
    ∀ t, (P t).headD 0=(word t).headD 0 := by
  intro t
  obtain ⟨j,hj⟩ := periodic_walk_in_kept depth k P b hk hw C m kept hzero hcover t
  have hh := hhead j
  rw [hj] at hh
  have hwc := existingEightCutWordCongr (t%304) t (Nat.mod_mod t 304)
  simpa only [stateAt,EightBulkTwoColumnGraph.clock,hwc] using hh

#print axioms periodic_walk_in_kept
#print axioms periodic_heads_of_checked_graph
end NeutralNineCap.EightBulkPrefixCertificateWalk
