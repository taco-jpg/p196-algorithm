import CompactSpatialTwelveSecondSourceInverse
import Lean.PrivateName

/-! Exact full-profile recognition of the existing spatial ring inside the
accepted Second family. Odd entries of the auxiliary low word are irrelevant.
This reuses ring_links and does not classify other incoming paths or assert
a donor connection. In particular the ring branch keeps low0=low10=0. -/
namespace Rec0Rotation.CompactSpatialTwelveRingStock
open W20Spatial
open Rec0Rotation.CompactSpatialTwelveRing
open Rec0Rotation.CompactSpatialTwelveExtension
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

macro "ringStockOriginalEvenLow" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `CompactSpatialTwelveSecondSourceInverse
    `Rec0Rotation.CompactSpatialTwelveSecondSourceInverse.even_second_low))

def Stock (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2) : Prop :=
  (∀ j, B j=0 ∧ C j=1 ∧ D j=1 ∧ E j=0 ∧ F j=1) ∧
  ∀ i : Time, i.val%2=0 → (M i).val=(ringProfile 2 i).lo

private def atTime (j : TwelveBlock) (r : Phase12) : Time :=
  ⟨12*j.val+r.val,by have hj:=j.isLt; have hr:=r.isLt; omega⟩

private theorem phase_at (j : TwelveBlock) (r : Phase12) :
    phase (atTime j r)=r := by
  apply Fin.ext
  change (12*j.val+r.val)%12=r.val
  have hr:=r.isLt
  omega

private theorem block_at (j : TwelveBlock) (r : Phase12) :
    block (atTime j r)=j := by
  apply Fin.ext
  change (12*j.val+r.val)/12=j.val
  have hr:=r.isLt
  omega

private theorem words_from_two_ports (b c d e f m2 m6 : Fin 2)
    (h2 : CompactSpatialTwelveSecondExtension.secondPort 2 b c d e f m2=ringPort 2 2)
    (h6 : CompactSpatialTwelveSecondExtension.secondPort 6 b c d e f m6=ringPort 6 2) :
    b=0 ∧ c=1 ∧ d=1 ∧ e=0 ∧ f=1 := by
  have hb:=b.isLt
  have hc:=c.isLt
  have hd:=d.isLt
  have he:=e.isLt
  have hf:=f.isLt
  have hm2:=congrArg Port.lo h2
  have hv2:=congrArg Port.delay h2
  change m2.val=1 at hm2
  change 4*c.val+2*d.val-b.val-m2.val=5 at hv2
  have hv : b.val=0 ∧ c.val=1 ∧ d.val=1 := by omega
  have hb0 : b=0 := Fin.ext hv.1
  have hc1 : c=1 := Fin.ext hv.2.1
  have hd1 : d=1 := Fin.ext hv.2.2
  have hm6:=congrArg Port.lo h6
  have hv6:=congrArg Port.delay h6
  change m6.val=0 at hm6
  change 6-5*b.val+2*f.val+5*e.val+d.val-m6.val=9 at hv6
  rw [hb0,hd1] at hv6
  change 6+2*f.val+5*e.val+1-m6.val=9 at hv6
  have hw : e.val=0 ∧ f.val=1 := by omega
  exact ⟨hb0,hc1,hd1,Fin.ext hw.1,Fin.ext hw.2⟩

private theorem stock_port (t : Phase12) (m : Fin 2)
    (hm : t.val%2=0 → m.val=(ringPort t 2).lo) :
    CompactSpatialTwelveSecondExtension.secondPort t 0 1 1 0 1 m=ringPort t 2 := by
  rcases t with ⟨t,ht⟩
  have hc : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨
    t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp [CompactSpatialTwelveSecondExtension.secondPort,ringPort,ringCarry,
      ringRow,row4,prevSite,Port.mk.injEq] at hm ⊢
  all_goals omega

private theorem stock_data (t : Phase12) :
    CompactSpatialTwelveSecondExtension.secondCoefficient t 0 1 1 0 1=ringRow t 2 ∧
    sourcePort 1 1 0 (CompactSpatialTwelveSecondExtension.firstLow 1 1 0 1 t) t=
      ringPort t 3 ∧
    coefficient 1 1 0 t=ringRow t 3 ∧
    CompactSpatialTwelvePorts.portFamily t.val (terminalBit 1 0 t)=ringPort t 0 := by
  rcases t with ⟨t,ht⟩
  have hc : t=0 ∨ t=1 ∨ t=2 ∨ t=3 ∨ t=4 ∨ t=5 ∨
    t=6 ∨ t=7 ∨ t=8 ∨ t=9 ∨ t=10 ∨ t=11 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [Rec0Rotation.CompactSpatialTwelveSecondExtension.secondCoefficient,
      Rec0Rotation.CompactSpatialTwelveExtension.sourcePort,
      Rec0Rotation.CompactSpatialTwelveSecondExtension.firstLow,
      Rec0Rotation.CompactSpatialTwelveExtension.coefficient,
      Rec0Rotation.CompactSpatialTwelveExtension.terminalBit,
      Rec0Rotation.CompactSpatialTwelvePorts.portFamily,
      ringPort,ringCarry,ringRow,row4,prevSite,Port.mk.injEq]
  all_goals decide +kernel +revert

/-- Necessary and sufficient recognition of the SAME full240 ring profile.
No periodicity assumption on the five words or low word is added. -/
theorem second_ring_profile_iff (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2) :
    CompactSpatialTwelveSecondExtension.outerProfile B C D E F M=ringProfile 2 ↔
      Stock B C D E F M := by
  constructor
  · intro hp
    constructor
    · intro j
      have h2:=congrFun hp (atTime j 2)
      have h6:=congrFun hp (atTime j 6)
      change CompactSpatialTwelveSecondExtension.secondPort
        (phase (atTime j 2)) (B (block (atTime j 2))) (C (block (atTime j 2)))
        (D (block (atTime j 2))) (E (block (atTime j 2))) (F (block (atTime j 2)))
        (M (atTime j 2))=ringPort (phase (atTime j 2)) 2 at h2
      change CompactSpatialTwelveSecondExtension.secondPort
        (phase (atTime j 6)) (B (block (atTime j 6))) (C (block (atTime j 6)))
        (D (block (atTime j 6))) (E (block (atTime j 6))) (F (block (atTime j 6)))
        (M (atTime j 6))=ringPort (phase (atTime j 6)) 2 at h6
      simp only [phase_at,block_at] at h2 h6
      exact words_from_two_ports (B j) (C j) (D j) (E j) (F j)
        (M (atTime j 2)) (M (atTime j 6)) h2 h6
    · intro i hi
      have he : (phase i).val%2=0 := by
        change (i.val%12)%2=0
        omega
      have hl:=ringStockOriginalEvenLow (B (block i)) (C (block i))
        (D (block i)) (E (block i)) (F (block i)) (M i) (phase i) he
      have hp':=congrArg Port.lo (congrFun hp i)
      change (CompactSpatialTwelveSecondExtension.secondPort (phase i)
        (B (block i)) (C (block i)) (D (block i)) (E (block i))
        (F (block i)) (M i)).lo=(ringProfile 2 i).lo at hp'
      exact hl.symm.trans hp'
  · rintro ⟨hw,hM⟩
    funext i
    obtain ⟨hb,hc,hd,he,hf⟩:=hw (block i)
    change CompactSpatialTwelveSecondExtension.secondPort (phase i)
      (B (block i)) (C (block i)) (D (block i)) (E (block i))
      (F (block i)) (M i)=ringPort (phase i) 2
    rw [hb,hc,hd,he,hf]
    apply stock_port
    intro hi
    have hi' : i.val%2=0 := by
      change (i.val%12)%2=0 at hi
      omega
    simpa only [ringProfile,phase] using hM i hi'

/-- The actual Second column and both interfaces coincide with the original
two ring edges. This is equality of complete profiles, not one-time heads. -/
theorem second_ring_matching (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2)
    (hs : Stock B C D E F M) :
    CompactSpatialTwelveSecondExtension.outerColumn B C D E F=ringColumn 2 ∧
    CompactSpatialTwelveSecondExtension.innerProfile B C D E F=ringProfile 3 ∧
    capColumn (fun _ => 1) B=ringColumn 3 ∧
    centerProfile (fun _ => 1) B=ringProfile 0 := by
  have hw:=hs.1
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    obtain ⟨hb,hc,hd,he,hf⟩:=hw (block i)
    change CompactSpatialTwelveSecondExtension.secondCoefficient (phase i)
      (B (block i)) (C (block i)) (D (block i)) (E (block i))
      (F (block i))=ringRow (phase i) 2
    rw [hb,hc,hd,he,hf]
    exact (stock_data (phase i)).1
  · funext i
    obtain ⟨hb,hc,hd,he,hf⟩:=hw (block i)
    change sourcePort 1 1 (B (block i))
      (CompactSpatialTwelveSecondExtension.firstLow (C (block i)) (D (block i))
        (E (block i)) (F (block i)) (phase i)) (phase i)=ringPort (phase i) 3
    rw [hb,hc,hd,he,hf]
    exact (stock_data (phase i)).2.1
  · funext i
    have hb:=(hw (block i)).1
    change coefficient 1 1 (B (block i)) (phase i)=ringRow (phase i) 3
    rw [hb]
    exact (stock_data (phase i)).2.2.1
  · funext i
    have hb:=(hw (block i)).1
    change CompactSpatialTwelvePorts.portFamily i.val
      (terminalBit 1 (B (block i)) (phase i))=ringPort (phase i) 0
    rw [hb]
    simpa only [CompactSpatialTwelvePorts.portFamily,phase,Nat.mod_mod] using
      (stock_data (phase i)).2.2.2

/-- The SAME two original ring Links are reused; no ring proof is rerun. -/
theorem second_ring_links (B C D E F : TwelveBlock → Fin 2) (M : Time → Fin 2)
    (hs : Stock B C D E F M) :
    Link (CompactSpatialTwelveSecondExtension.outerProfile B C D E F M)
      (CompactSpatialTwelveSecondExtension.outerColumn B C D E F)
      (CompactSpatialTwelveSecondExtension.innerProfile B C D E F) ∧
    Link (CompactSpatialTwelveSecondExtension.innerProfile B C D E F)
      (capColumn (fun _ => 1) B) (centerProfile (fun _ => 1) B) := by
  have hp:=(second_ring_profile_iff B C D E F M).mpr hs
  obtain ⟨hx,hq,hz,ht⟩:=second_ring_matching B C D E F M hs
  have h2:=ring_links (2 : Site4)
  have h3:=ring_links (3 : Site4)
  change Link (ringProfile 2) (ringColumn 2) (ringProfile 3) at h2
  change Link (ringProfile 3) (ringColumn 3) (ringProfile 0) at h3
  constructor
  · simpa only [hp,hx,hq] using h2
  · simpa only [hq,hz,ht] using h3

#print axioms second_ring_profile_iff
#print axioms second_ring_matching
#print axioms second_ring_links
end Rec0Rotation.CompactSpatialTwelveRingStock
