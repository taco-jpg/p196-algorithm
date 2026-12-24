import P196.PeriodicCapReturn.Full684QuadCertificate.ZeroColor
import P196.PeriodicCapReturn.RightRootSixteen.Core

/-! Physical premises for the conditional zero-color theorem at any positive
228-compatible period. This adapter reuses the period-free physical edge
lemma, the accepted generic width theorem and the accepted sixteen-edge root
filter. Width at least five and the complete numerical checks stay explicit.
Every actual row and the final-to-first edge keep the specified period.
No minimum-width theorem, cap exclusion or numerical certificate is supplied.
This source has not been compiled. -/
namespace PeriodicCapReturn.Full684QuadCertificate.PhysicalPeriod
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N228SpatialThreeBulk
open Full684RetainedPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The generic one-edge prefix theorem transports all actual period rows.
The additional source cell and the reverse carry are taken from the same
physical row; no shorter return or equality between laps is introduced. -/
theorem prefixes_of_right_caps (period k s : Nat) (hp : 0<period)
    (R : Nat → List Nat) (hw : k+1≤(R 0).length)
    (h : RightCaps period (fun t=>tile t s) R) :
    (∀ t, t<period →
      (capPrefixes k R t).length=k ∧ bounded (capPrefixes k R t)) ∧
    (∀ t, t<period →
      Edge s t (capPrefixes k R t) (capPrefixes k R ((t+1)%period))) := by
  have hwidth : ∀ t, t<period → k+1≤(R t).length := by
    intro t ht
    have he := Dynamics.right_caps_constant_width period (fun u=>tile u s)
      (fun _=>rfl) R h t ht
    omega
  have hlength : ∀ t, t<period → ((R t).take k).length=k := by
    intro t ht
    rw [List.length_take,Nat.min_eq_left (by
      have hh := hwidth t ht
      omega)]
  have hsplit : ∀ t, t<period →
      ∃ d T, R t=(R t).take k++(d::T) := by
    intro t ht
    cases hd : (R t).drop k with
    | nil =>
      have hz := congrArg List.length hd
      simp only [List.length_drop,List.length_nil] at hz
      have hh := hwidth t ht
      omega
    | cons d T =>
      refine ⟨d,T,?_⟩
      have he := (List.take_append_drop k (R t)).symm
      rw [hd] at he
      exact he
  constructor
  · intro t ht
    refine ⟨hlength t ht,?_⟩
    intro v hv
    change v∈(R t).take k at hv
    have hm : v∈(R t).take k++(R t).drop k :=
      List.mem_append_left _ hv
    rw [List.take_append_drop] at hm
    exact (h t ht).1 v (List.mem_append_right _ hm)
  · intro t ht
    have ht' : (t+1)%period<period := Nat.mod_lt _ hp
    obtain ⟨d,T,hQ⟩ := hsplit t ht
    have hZ : R ((t+1)%period)=
        (R ((t+1)%period)).take k++(R ((t+1)%period)).drop k :=
      (List.take_append_drop k (R ((t+1)%period))).symm
    have ha := h t ht
    change Accept (rightFrameAt t s) (word t s++R t)
      (word (t+1) s++R ((t+1)%period)) at ha
    rw [hQ,hZ] at ha
    change Edge s t ((R t).take k) ((R ((t+1)%period)).take k)
    exact edge_of_accept s t ((R t).take k) ((R ((t+1)%period)).take k)
      d T ((R ((t+1)%period)).drop k)
      (by rw [hlength t ht,hlength _ ht']) ha

/-- The accepted root-pair theorem only uses the opening sixteen edges.
It therefore applies at every period exceeding sixteen without repeating
any of its finite cut certificates. -/
theorem root_pair_of_right_caps (period : Nat) (hp : 16<period)
    (s : Fin 3) (R : Nat → List Nat) (hw : 2≤(R 0).length)
    (h : RightCaps period (fun t=>tile t s.val) R) :
    (R 0).take 2∈RightRootSixteen.rootPairs s.val := by
  apply RightRootSixteen.root_pair_of_sixteen_edges s R
  · intro t ht
    have he := Dynamics.right_caps_constant_width period
      (fun u=>tile u s.val) (fun _=>rfl) R h t (by omega)
    omega
  · intro t ht
    have ha := h t (by omega)
    have hm : (t+1)%period=t+1 := Nat.mod_eq_of_lt (by omega)
    change Accept (rightFrameAt t s.val) (word t s.val++R t)
      (word (t+1) s.val++R ((t+1)%period)) at ha
    simpa only [hm] using ha

/-- Conditional physical head forcing at every actual row of the chosen
period. The width-five and complete checkB/zero-color premises are not
discharged by this interface. In particular this is not a cap exclusion. -/
theorem checked_zero_forces_physical_heads (C : Certificate)
    (s : Fin 3) (period : Nat) (hp : 0<period) (hclock : period%228=0)
    (hcheck : checkB C s.val (rootsFromPairs (RightRootSixteen.rootPairs s.val))=true)
    (hzero : ∀ t A l, C.label t A=some l → l.color=0)
    (R : Nat → List Nat) (hw : 5≤(R 0).length)
    (h : RightCaps period (fun t=>tile t s.val) R) :
    ∀ t, t<period → (R t).headD 0=cell t s.val := by
  have hproj := prefixes_of_right_caps period 4 s.val hp R hw h
  have hlong : 16<period := by omega
  have hpair := root_pair_of_right_caps period hlong s R (by omega) h
  have hpair' : (capPrefixes 4 R 0).take 2∈RightRootSixteen.rootPairs s.val := by
    simpa only [capPrefixes,List.take_take] using hpair
  have hf := checkB_zero_forces_head_period_of_pair_filter C s.val period
    (RightRootSixteen.rootPairs s.val) hp hclock hcheck hzero
    (capPrefixes 4 R) hproj.1 hproj.2 hpair'
  intro t ht
  have hh := hf t ht
  cases hz : R t <;> simpa [capPrefixes,hz] using hh

#print axioms prefixes_of_right_caps
#print axioms root_pair_of_right_caps
#print axioms checked_zero_forces_physical_heads
end PeriodicCapReturn.Full684QuadCertificate.PhysicalPeriod
