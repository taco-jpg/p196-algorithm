import P196.NeutralNineCap.EightBulkActualWindowClosure

/-! Finite E8 prefix closure at an arbitrary clock phase.
Each original edge retains its own inlet. Endpoint clock equality and
endpoint prefix equality suffice; phase zero is not assumed.
HeadRigid remains explicit. Pending native Lean 4.19.0 verification. -/
namespace NeutralNineCap.EightBulkPrefixPhaseWindow

open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open RenewalPrefixBarrier N76UniformCapGluing N76LiteralBridge
open NeutralNineCap.EightBulkRotation NeutralNineCap.EightBulkCuts
open NeutralNineCap.EightBulkWidth NeutralNineCap.EightBulkPrefixLift
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixWindow
open NeutralNineCap.EightBulkActualWindowPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

theorem arbitrary_phase_closed_prefix_heads (depth s k : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hrigid : HeadRigid depth) (hk : 0<k)
    (hrow : ∀ t, t<304*k →
      (P (s+t)).length=depth ∧ bounded (P (s+t)) ∧ b (s+t)≤1)
    (hstep : ∀ t, t<304*k →
      Step (EightBulkTwoColumnGraph.clock (s+t))
        (P (s+t)) (P (s+t+1)) (b (s+t)))
    (hclose : P (s+304*k)=P s) :
    ∀ t, t<304*k →
      (P (s+t)).headD 0=(word (s+t)).headD 0 := by
  let n := 304*k
  let r := s%304
  let off := n-r
  have hn : 0<n := by dsimp [n]; omega
  have hr : r<304 := Nat.mod_lt _ (by decide)
  have hrn : r≤n := by dsimp [n]; omega
  have hoff : off+r=n := Nat.sub_add_cancel hrn
  have hsdiv : r+304*(s/304)=s := Nat.mod_add_div s 304
  have hzero : (s+off)%304=0 := by
    have he : s+off=304*(s/304)+304*k := by
      have hn' : n=304*k := rfl
      omega
    rw [he]
    omega
  have hdvd : 304∣n := ⟨k,rfl⟩
  let Q : Nat → List Nat := fun t => P (s+(off+t)%n)
  let B : Nat → Nat := fun t => b (s+(off+t)%n)
  have hclock (t : Nat) :
      EightBulkTwoColumnGraph.clock (s+(off+t)%n) =
        EightBulkTwoColumnGraph.clock t := by
    apply Fin.ext
    change (s+(off+t)%n)%304=t%304
    calc
      (s+(off+t)%n)%304 =
          (s%304+((off+t)%n)%304)%304 := Nat.add_mod _ _ _
      _ = (s%304+(off+t)%304)%304 := by
        rw [Nat.mod_mod_of_dvd (off+t) hdvd]
      _ = (s+(off+t))%304 := (Nat.add_mod _ _ _).symm
      _ = (s+off+t)%304 := by rw [Nat.add_assoc]
      _ = t%304 := by
        rw [Nat.add_mod,hzero,Nat.zero_add,Nat.mod_mod]
  have hwalk : PeriodicPrefixWalk depth k Q B := by
    refine ⟨?_,?_,?_⟩
    · intro t
      exact hrow ((off+t)%n) (Nat.mod_lt _ hn)
    · intro t
      let j := (off+t)%n
      have hj : j<n := Nat.mod_lt _ hn
      have he : Step (EightBulkTwoColumnGraph.clock (s+j))
          (P (s+j)) (P (s+(j+1))) (b (s+j)) := by
        simpa only [Nat.add_assoc] using hstep j hj
      have hc : EightBulkTwoColumnGraph.clock (s+j) =
          EightBulkTwoColumnGraph.clock t := hclock t
      have hm : (j+1)%n=(off+(t+1))%n := by
        change (((off+t)%n)+1)%n=(off+(t+1))%n
        rw [← Nat.add_assoc]
        simp only [Nat.add_mod,Nat.mod_mod]
      have htarg : P (s+(j+1))=P (s+(off+(t+1))%n) := by
        by_cases hlast : j+1=n
        · have hz : (off+(t+1))%n=0 := by
            rw [hlast,Nat.mod_self] at hm
            exact hm.symm
          rw [hlast,hz,Nat.add_zero]
          exact hclose
        · have hlt : j+1<n := by omega
          have hh : j+1=(off+(t+1))%n := by
            simpa only [Nat.mod_eq_of_lt hlt] using hm
          exact congrArg (fun u => P (s+u)) hh
      rw [hc,htarg] at he
      simpa only [Q,B,j] using he
    · intro t
      have hm : (off+(t+304*k))%n=(off+t)%n := by
        change (off+(t+n))%n=(off+t)%n
        rw [← Nat.add_assoc,Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]
      constructor
      · simpa only [Q] using congrArg (fun u => P (s+u)) hm
      · simpa only [B] using congrArg (fun u => b (s+u)) hm
  intro t ht
  have hindex : (off+(r+t))%n=t := by
    rw [← Nat.add_assoc,hoff]
    simp only [Nat.add_mod,Nat.mod_self,Nat.zero_add,Nat.mod_mod,
      Nat.mod_eq_of_lt (show t<n from ht)]
  have hword : word (r+t)=word (s+t) := by
    calc
      word (r+t)=word ((r+t)%304) := (existingPrefixWordClock _).symm
      _ = word ((s+t)%304) := by
        apply congrArg word
        simp only [r,Nat.add_mod,Nat.mod_mod]
      _ = word (s+t) := existingPrefixWordClock _
  have hh := hrigid k Q B hk hwalk (r+t)
  change (P (s+(off+(r+t))%n)).headD 0=(word (r+t)).headD 0 at hh
  rw [hindex,hword] at hh
  exact hh

theorem equal_clock_prefix_heads (depth s e : Nat)
    (P : Nat → List Nat) (b : Nat → Nat)
    (hrigid : HeadRigid depth) (hse : s<e) (hclock : s%304=e%304)
    (hrow : ∀ t, t<e →
      (P t).length=depth ∧ bounded (P t) ∧ b t≤1)
    (hstep : ∀ t, t<e →
      Step (EightBulkTwoColumnGraph.clock t) (P t) (P (t+1)) (b t))
    (hclose : P e=P s) :
    ∀ t, s≤t → t<e → (P t).headD 0=(word t).headD 0 := by
  have hmod : (e-s)%304=0 := by omega
  have hdiv := Nat.mod_add_div (e-s) 304
  have hmul : 304*((e-s)/304)=e-s := by omega
  have hk : 0<(e-s)/304 := by omega
  have hend : s+304*((e-s)/304)=e := by omega
  have hh := arbitrary_phase_closed_prefix_heads depth s ((e-s)/304)
    P b hrigid hk
    (fun t ht => hrow (s+t) (by omega))
    (fun t ht => hstep (s+t) (by omega))
    (by simpa only [hend] using hclose)
  intro t hst hte
  have he := hh (t-s) (by omega)
  have ht : s+(t-s)=t := by omega
  simpa only [ht] using he

theorem equal_clock_actual_window_heads (s e : Nat)
    (R : Nat → List Nat) (hrigid : HeadRigid 7)
    (hse : s<e) (hclock : s%304=e%304)
    (hwidth : ∀ t, t≤e → 7≤(R t).length)
    (hbound : ∀ t, t≤e → bounded (R t))
    (hwindow : ∀ t, t<e →
      (frameWindow (rightFrameAt t) (word t++R t)).take 15 =
        ((rightFrameAt t).targetLeft++word (t+1)++R (t+1)).take 15)
    (hprefix : (R e).take 7=(R s).take 7) :
    ∀ t, s≤t → t<e → (R t).headD 0=(word t).headD 0 := by
  have hdata := finite_actual_window_prefix_trace e R hwidth hbound hwindow
  have hrow : ∀ t, t<e →
      ((R t).take 7).length=7 ∧ bounded ((R t).take 7) ∧
      exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn≤1 := by
    intro t ht
    have h := hdata.1 t (Nat.le_of_lt ht)
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  have hh := equal_clock_prefix_heads 7 s e
    (fun t => (R t).take 7)
    (fun t => exitCarry ((R t).drop 7).reverse (rightFrameAt t).highIn)
    hrigid hse hclock hrow hdata.2 hprefix
  intro t hst hte
  exact ((hdata.1 t (Nat.le_of_lt hte)).2.2.2).symm.trans (hh t hst hte)

#print axioms arbitrary_phase_closed_prefix_heads
#print axioms equal_clock_prefix_heads
#print axioms equal_clock_actual_window_heads

end NeutralNineCap.EightBulkPrefixPhaseWindow
