import P196.PeriodicCapReturn.RightExteriorPeriods
import P196.PeriodicCapReturn.SpatialThreeChargePeriods
import P196.PeriodicCapReturn.Full684QuadCertificate.PhysicalPeriod
import P196.N228SpatialThreeBulk.Rotation

/-! Width premises for every positive228-compatible physical right cap.
The accepted sixteen-edge root filter and exterior finite certificates are
reused. The charge theorem is imported from researcher30's period-generic
module; its acceptance must be established with this packet's dependencies.
No charge proof or finite certificate is repeated. All original period
rows and their last-to-zero edge remain in RightCaps. This is uncompiled
source and supplies no numerical checkB proof or cap-exclusion conclusion. -/
namespace PeriodicCapReturn.RightWidthPeriods
open N228SpatialThreeBulk Agent2Exterior PaperMod11
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem root_pair (n : Nat) (hn : 0<n) (s : Fin 3)
    (R : Nat → List Nat) (x y : Nat) (T : List Nat)
    (hz : R 0=x::y::T) (h : RightCaps (228*n) (fun t=>tile t s.val) R) :
    [x,y]∈RightRootSixteen.rootPairs s.val := by
  have hw : 2≤(R 0).length := by rw [hz]; simp
  have hr := Full684QuadCertificate.PhysicalPeriod.root_pair_of_right_caps
    (228*n) (by omega) s R hw h
  rw [hz] at hr
  exact hr

private theorem cut_two_pair (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (x y : Nat) (T : List Nat) (hz : R 0=x::y::T)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) :
    (x=4 ∨ x=13) ∧ (y=6 ∨ y=15) := by
  have hr := root_pair n hn (2 : Fin 3) R x y T hz h
  change [x,y]∈[[4,6],[4,15],[13,6],[13,15]] at hr
  simp only [List.mem_cons,List.not_mem_nil,or_false,List.cons.injEq,
    and_true] at hr
  omega

private theorem no_zero (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) (hz : R 0=[]) : False := by
  have hc := SpatialThreeChargePeriods.returning_right_root_charge_laps n 2 hn R h
  rw [hz] at hc
  change (0:Int)%11=1 at hc
  omega

private theorem no_one (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) (a : Nat)
    (hz : R 0=[a]) : False := by
  have ha := (RightExteriorPeriods.returning_right_root_terminal_laps n 2 hn R h [] a hz).1
  have hc := SpatialThreeChargePeriods.returning_right_root_charge_laps n 2 hn R h
  rw [hz,ha] at hc
  change (4:Int)%11=5 at hc
  omega

private theorem no_two (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) (a b : Nat)
    (hz : R 0=[a,b]) : False := by
  have ha := RightExteriorPeriods.returning_right_root_penultimate_laps n 2 hn R h [] a b hz
  have hb := (RightExteriorPeriods.returning_right_root_terminal_laps n 2 hn R h [a] b hz).1
  have hc := SpatialThreeChargePeriods.returning_right_root_charge_laps n 2 hn R h
  rw [hz,hb] at hc
  simp only [hz,List.length_cons,List.length_nil,
    show SpatialThreeCharge.rootResidue 2 2=1 from rfl] at hc
  change alternatingSum [a,4]%11=1 at hc
  simp only [alternatingSum,Int.sub_zero] at hc
  rcases ha with rfl | rfl <;> omega

private theorem no_three (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) (a b c : Nat)
    (hz : R 0=[a,b,c]) : False := by
  have hp := cut_two_pair n hn R a b [c] hz h
  have ht := RightExteriorPeriods.returning_right_root_tail_laps n 2 hn R h [] a b c hz
  have ha := ht.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  omega

private theorem no_four (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) (a b c d : Nat)
    (hz : R 0=[a,b,c,d]) : False := by
  have hp := cut_two_pair n hn R a b [c,d] hz h
  have ht := RightExteriorPeriods.returning_right_root_tail_laps n 2 hn R h [a] b c d hz
  have hb := ht.1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  omega

private theorem no_five (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) (a b c d e : Nat)
    (hz : R 0=[a,b,c,d,e]) : False := by
  have hp := cut_two_pair n hn R a b [c,d,e] hz h
  have ht := RightExteriorPeriods.returning_right_root_tail_laps n 2 hn R h [a,b] c d e hz
  rcases hp with ⟨ha,hb⟩
  rcases ht with ⟨hc,hd,he⟩
  subst e
  have hcharge := SpatialThreeChargePeriods.returning_right_root_charge_laps n 2 hn R h
  rw [hz] at hcharge
  simp only [hz,List.length_cons,List.length_nil,
    show SpatialThreeCharge.rootResidue 5 2=5 from rfl] at hcharge
  change alternatingSum [a,b,c,d,4]%11=5 at hcharge
  simp only [alternatingSum,Int.sub_zero] at hcharge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases ha with rfl | rfl <;>
    rcases hb with rfl | rfl <;>
    rcases hd with rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    omega

/-- No extra width, suffix, carry or shorter-period premise is required.
The imported full-cap root and charge restrictions rule out lengths zero
through five, so the four-retained-cell physical bridge has enough width. -/
theorem returning_cut2_width_ge_six_laps (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) : 6≤(R 0).length := by
  by_cases hwide : 6≤(R 0).length
  · exact hwide
  · apply False.elim
    have hl : (R 0).length<6 := by omega
    cases hz : R 0 with
    | nil => exact no_zero n hn R h hz
    | cons a A =>
      cases A with
      | nil => exact no_one n hn R h a hz
      | cons b B =>
        cases B with
        | nil => exact no_two n hn R h a b hz
        | cons c C =>
          cases C with
          | nil => exact no_three n hn R h a b c hz
          | cons d D =>
            cases D with
            | nil => exact no_four n hn R h a b c d hz
            | cons e E =>
              cases E with
              | nil => exact no_five n hn R h a b c d e hz
              | cons f F =>
                simp only [hz,List.length_cons] at hl
                omega

theorem returning_cut2_all_widths_ge_six_laps (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 2) R) :
    ∀ t, t<228*n → 6≤(R t).length := by
  intro t ht
  have he := Dynamics.right_caps_constant_width (228*n) (fun u=>tile u 2)
    (fun _=>rfl) R h t ht
  rw [he]
  exact returning_cut2_width_ge_six_laps n hn R h

private theorem cell_mod_period (n t s : Nat) :
    cell (t%(228*n)) s=cell t s := by
  have hd : 114∣228*n := ⟨2*n,by omega⟩
  have hm : (t%(228*n))%114=t%114 := Nat.mod_mod_of_dvd t hd
  simp only [cell,hm]

private theorem cut_congr (n : Nat) (R : Nat → List Nat) (s r : Nat)
    (hc : s%3=r%3) :
    RightCaps (228*n) (fun t=>tile t s) R ↔
      RightCaps (228*n) (fun t=>tile t r) R := by
  simp only [RightCaps,PeriodicCapGluing.ResetTiles.rightFrameAt,
    tile,PeriodicCapGluing.ResetTile.lowPort,
    PeriodicCapGluing.ResetTile.lastDigit,PeriodicCapGluing.ResetTile.highPort,
    word,cell,Nat.add_mod,Nat.mod_mod,hc]

/-- The accepted one-edge padding map is applied at every actual period
row. The padded successor cell at the closing edge is the same physical
cell because 114 divides228*n; no free row equality is assumed. -/
private theorem shift (n s : Nat) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t s) R) :
    RightCaps (228*n) (fun t=>tile t (s+2)) (shiftRight R s) := by
  intro t ht
  have he := right_cap_shift t s (R t) (R ((t+1)%(228*n))) (h t ht)
  simpa only [shiftRight,cell_mod_period] using he

private theorem cut_zero_width (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 0) R) : 5≤(R 0).length := by
  have hw := returning_cut2_width_ge_six_laps n hn (shiftRight R 0)
    (shift n 0 R h)
  simp only [shiftRight,List.length_cons] at hw
  omega

private theorem cut_one_at_least_four (n : Nat) (hn : 0<n)
    (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 1) R) : 4≤(R 0).length := by
  have h0 := shift n 1 R h
  have h2 := shift n 3 (shiftRight R 1) h0
  have hc := (cut_congr n (shiftRight (shiftRight R 1) 3) 5 2 rfl).mp h2
  have hw := returning_cut2_width_ge_six_laps n hn _ hc
  simp only [shiftRight,List.length_cons] at hw
  omega

private theorem no_cut_one_four (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 1) R) (a b c d : Nat)
    (hz : R 0=[a,b,c,d]) : False := by
  have hp := root_pair n hn
    (1 : Fin 3) R a b [c,d] hz h
  simp [RightRootSixteen.rootPairs,RightRootSixteen.admissible] at hp
  have ha : a=4 ∨ a=6 ∨ a=8 ∨ a=13 ∨ a=15 ∨ a=17 := by omega
  have hab : a=13 → b≠5 := by omega
  have ht := RightExteriorPeriods.returning_right_root_tail_laps n 1 hn R h [a] b c d hz
  rcases ht with ⟨hb,hc,hd⟩
  subst d
  have hcharge := SpatialThreeChargePeriods.returning_right_root_charge_laps n 1 hn R h
  rw [hz] at hcharge
  simp only [hz,List.length_cons,List.length_nil,
    show SpatialThreeCharge.rootResidue 4 1=3 from rfl] at hcharge
  change alternatingSum [a,b,c,4]%11=3 at hcharge
  simp only [alternatingSum,Int.sub_zero] at hcharge
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl <;>
    omega

private theorem cut_one_width (n : Nat) (hn : 0<n) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t 1) R) : 5≤(R 0).length := by
  have hw := cut_one_at_least_four n hn R h
  by_cases hg : 5≤(R 0).length
  · exact hg
  · apply False.elim
    have hl : (R 0).length=4 := by omega
    cases hz : R 0 with
    | nil => simp only [hz,List.length_nil] at hl; omega
    | cons a A =>
      cases A with
      | nil => simp only [hz,List.length_cons,List.length_nil] at hl; omega
      | cons b B =>
        cases B with
        | nil => simp only [hz,List.length_cons,List.length_nil] at hl; omega
        | cons c C =>
          cases C with
          | nil => simp only [hz,List.length_cons,List.length_nil] at hl; omega
          | cons d D =>
            cases D with
            | nil => exact no_cut_one_four n hn R h a b c d hz
            | cons e E =>
              simp only [hz,List.length_cons] at hl
              omega

/-- Every finite original positive-period right cap, at any spatial cut, has at least
five free coefficients. No prefix-forcing or extra width premise occurs. -/
theorem returning_right_width_ge_five_laps (n : Nat) (hn : 0<n) (s : Fin 3) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t s.val) R) : 5≤(R 0).length := by
  have hs : s.val=0 ∨ s.val=1 ∨ s.val=2 := by omega
  rcases hs with hs | hs | hs
  · rw [hs] at h
    exact cut_zero_width n hn R h
  · rw [hs] at h
    exact cut_one_width n hn R h
  · rw [hs] at h
    have hw := returning_cut2_width_ge_six_laps n hn R h
    omega

theorem returning_right_all_widths_ge_five_laps (n : Nat) (hn : 0<n) (s : Fin 3) (R : Nat → List Nat)
    (h : RightCaps (228*n) (fun t=>tile t s.val) R) :
    ∀ t, t<228*n → 5≤(R t).length := by
  intro t ht
  have he := Dynamics.right_caps_constant_width (228*n) (fun u=>tile u s.val)
    (fun _=>rfl) R h t ht
  rw [he]
  exact returning_right_width_ge_five_laps n hn s R h

theorem checked_right_width_ge_five_laps (n : Nat) (hn : 0<n) (s : Fin 3) (left right : List (List Nat))
    (h : capsB (228*n) (fun t=>tile t s.val) left right=true) :
    5≤(right.getD 0 []).length :=
  returning_right_width_ge_five_laps n hn s (fun t=>right.getD t [])
    (capsB_sound (228*n) (fun t=>tile t s.val) left right h).2

/-- Every positive period divisible by228 is covered, with its actual
period retained in the physical cap predicate. -/
theorem returning_right_width_ge_five_period (s : Fin 3) (period : Nat)
    (hp : 0<period) (hclock : period%228=0) (R : Nat → List Nat)
    (h : RightCaps period (fun t=>tile t s.val) R) : 5≤(R 0).length := by
  have he : 228*(period/228)=period := by
    have hdiv := Nat.mod_add_div period 228
    omega
  have hn : 0<period/228 := by omega
  rw [←he] at h
  exact returning_right_width_ge_five_laps (period/228) hn s R h

/-- Discharge only the physical width premise in the existing conditional
head theorem. Complete checkB and every lookup's zero-color identity
remain explicit. This theorem is not a cap exclusion. -/
theorem checked_zero_forces_physical_heads
    (C : Full684QuadCertificate.Certificate) (s : Fin 3) (period : Nat)
    (hp : 0<period) (hclock : period%228=0)
    (hcheck : Full684QuadCertificate.checkB C s.val
      (Full684QuadCertificate.rootsFromPairs (RightRootSixteen.rootPairs s.val))=true)
    (hzero : ∀ t A l, C.label t A=some l → l.color=0)
    (R : Nat → List Nat) (h : RightCaps period (fun t=>tile t s.val) R) :
    ∀ t, t<period → (R t).headD 0=cell t s.val :=
  Full684QuadCertificate.PhysicalPeriod.checked_zero_forces_physical_heads
    C s period hp hclock hcheck hzero R
    (returning_right_width_ge_five_period s period hp hclock R h) h

#print axioms returning_cut2_width_ge_six_laps
#print axioms returning_cut2_all_widths_ge_six_laps
#print axioms returning_right_width_ge_five_laps
#print axioms returning_right_all_widths_ge_five_laps
#print axioms checked_right_width_ge_five_laps
#print axioms returning_right_width_ge_five_period
#print axioms checked_zero_forces_physical_heads
end PeriodicCapReturn.RightWidthPeriods
