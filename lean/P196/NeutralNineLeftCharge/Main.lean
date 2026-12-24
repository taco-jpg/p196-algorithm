import P196.NeutralNineLeftCharge.Frames0
import P196.NeutralNineLeftCharge.Frames1

/-! Necessary charge cuts for the exact neutral-nine LEFT20 constructor.
This one-sided statement has no RIGHT hypothesis, invented reset carry,
or period76 assumption on cap words. -/
namespace NeutralNineLeftCharge
open N76LiteralBridge
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76LiteralBridge.AlternatingCharge Agent2Exterior PaperMod11

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem frame_data (t c h : Nat) (hc : c<2) (hh : h<2)
    (hg : highGuard (leftFrameAt t c) h=true) :
    Geometry (leftFrameAt t c) c h ∧
    slope (leftFrameAt t c) h=SpatialFourLeftCharge.alpha t ∧
    offset (leftFrameAt t c) 22 c h%11=delta t := by
  have hf : FrameFacts (t%76) := by
    by_cases ht : t%76<38
    · exact frames_first38 ⟨t%76,ht⟩
    · have hb : t%76-38<38 := by omega
      have he : t%76-38+38=t%76 := by omega
      have hh := frames_last38 ⟨t%76-38,hb⟩
      simpa only [he] using hh
  have hx := hf ⟨c,hc⟩ ⟨h,hh⟩
  have hy : highGuard (leftFrameAt t c) h=true →
      Geometry (leftFrameAt t c) c h ∧
      slope (leftFrameAt t c) h=SpatialFourLeftCharge.alpha t ∧
      offset (leftFrameAt t c) 22 c h%11=delta t := by
    simpa only [leftFrameAt,SpatialFourLeftCharge.alpha,delta,Nat.mod_mod] using hx
  exact hy hg

/-- The interface carry equals the true low exit. The true high exit is
computed from that same source and the complementary high inlet. -/
theorem left_step_charge20 (P P' : List Nat) (t c : Nat)
    (hwidth : P.length=20)
    (hcarry : c=leftCarry P t)
    (h : Accept (leftFrameAt t c) (P++[9,9]) (P'++[9,9])) :
    alternatingSum P'%11=
      (SpatialFourLeftCharge.alpha t*(alternatingSum P%11)+delta t)%11 := by
  have hc : c<2 := by
    have he := exit_bound (P++[9,9]) (tableFrame (t%76)).lowIn
      (low_in_bound t) h.1
    change leftCarry P t≤1 at he
    omega
  have hlo : exitCarry (P++[9,9]) (leftFrameAt t c).lowIn=c := by
    exact hcarry.symm
  have hhigh : (leftFrameAt t c).highIn≤1 := by
    change 1-c≤1
    omega
  let r := exitCarry (P++[9,9]).reverse (leftFrameAt t c).highIn
  have hr : r<2 := by
    have he := exit_bound (P++[9,9]).reverse (leftFrameAt t c).highIn hhigh
      (by simpa only [bounded,List.mem_reverse] using h.1)
    change r≤1 at he
    omega
  have hg : highGuard (leftFrameAt t c) r=true := h.2.1
  have hd := frame_data t c r hc hr hg
  have hgeom : Geometry (leftFrameAt t c)
      (exitCarry (P++[9,9]) (leftFrameAt t c).lowIn) r := by
    rw [hlo]
    exact hd.1
  have hw := frame_charge (leftFrameAt t c) (P++[9,9]) (P'++[9,9]) h hgeom
  have hs : alternatingSum (P++[9,9])=alternatingSum P := by
    rw [alternatingSum_append]
    simp only [alternatingSum,Int.sub_zero,Int.sub_self,Int.mul_zero,Int.add_zero]
  have ht : alternatingSum (P'++[9,9])=alternatingSum P' := by
    rw [alternatingSum_append]
    simp only [alternatingSum,Int.sub_zero,Int.sub_self,Int.mul_zero,Int.add_zero]
  have hlen : (P++[9,9]).length=22 := by
    simp only [List.length_append,List.length_cons,List.length_nil,hwidth]
  rw [ht,hs,hlen,hlo,hd.2.1] at hw
  have ho := hd.2.2
  have hm : (SpatialFourLeftCharge.alpha t*alternatingSum P)%11=
      (SpatialFourLeftCharge.alpha t*(alternatingSum P%11))%11 := by
    rw [Int.mul_emod (SpatialFourLeftCharge.alpha t) (alternatingSum P) 11,
      Int.mul_emod (SpatialFourLeftCharge.alpha t) (alternatingSum P%11) 11,
      Int.emod_emod]
  rw [Int.add_emod,ho,hm,Int.emod_add_emod] at hw
  exact hw

/-- The existing even-period scalar theorem supplies the entire temporal
reset argument, including the genuine227-to-zero edge. -/
theorem left20_charge_rows (P : Nat → List Nat)
    (hwidth : ∀ t, t<228 → (P t).length=20)
    (hcap : LeftCaps228 P) :
    ∀ t, t<228 → alternatingSum (P t)%11=rho t := by
  apply EvenPeriodAffineReset.scalar_reset 228 (by decide) (by decide)
    SpatialFourLeftCharge.alpha delta rho (fun t => alternatingSum (P t))
  · intro t _ he
    exact SpatialFourLeftCharge.alpha_even t he
  · intro t _
    rw [rho_mod228]
    exact (rho_step t).symm
  · intro t ht
    exact left_step_charge20 (P t) (P ((t+1)%228)) t (leftCarry (P t) t)
      (hwidth t ht) rfl (hcap t ht)

theorem left20_root_charge (P : Nat → List Nat)
    (hwidth : ∀ t, t<228 → (P t).length=20)
    (hcap : LeftCaps228 P) : alternatingSum (P 0)%11=3 :=
  left20_charge_rows P hwidth hcap 0 (by decide)

#print axioms frame_data
#print axioms left_step_charge20
#print axioms left20_charge_rows
#print axioms left20_root_charge
end NeutralNineLeftCharge
