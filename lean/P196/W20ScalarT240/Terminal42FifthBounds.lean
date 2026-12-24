import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive

/-!
Five original42-to43 fifth-cell bounds, retaining the same physical suffix carry.
The stationary output/coordinate/list helpers are credited copies from
Head9Third43Cut; no pending theorem from that module is imported.
Only accepted physical projection, head and width foundations are used.
No prefix census, solver, or43/44 consequence is repeated.
SOURCE ONLY: compilation, official replay and axiom audit pending.
-/
namespace W20ScalarT240.Terminal42FifthBounds
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

private theorem stationary_output (t : Nat) (Q Z : List Nat) (c : Nat)
    (ha : advance t≠1) (he : partialEdgeB t Q Z c=true) :
    partialRaw t Q c=Z := by
  simp only [partialEdgeB,if_neg ha,Bool.and_eq_true,decide_eq_true_eq] at he
  exact he.2

private theorem coordinates42 (a b d e c : Nat) (dst : List Nat)
    (he : partialEdgeB 42 [4,a,b,d,e] dst c=true) :
    dst.getD 1 0=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 ∧
    dst.getD 2 0=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 ∧
    dst.getD 3 0=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 ∧
    dst.getD 4 0=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 := by
  have h := stationary_output 42 [4,a,b,d,e] dst c (by decide) he
  rw [←h]
  exact ⟨rfl,rfl,rfl,rfl⟩


/-- Conditional bounds at the five target third/fourth pairs. -/
structure FifthBounds (z w y : Nat) : Prop where
  ten_five : z=10 → w=5 → 2≤y
  fourteen_ten : z=14 → w=10 → y≤14
  fourteen_fifteen : z=14 → w=15 → 8≤y
  ten_seven : z=10 → w=7 → 4≤y
  fourteen_twelve : z=14 → w=12 → y≤16

/-- One actual five-cell partial edge supplies all five implications.
The fourth9 branch in the lower8 bound retains its actual high inlet0. -/
theorem phase42_fifth_bounds (a b d e c z w y : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,z,w,y] c=true) :
    FifthBounds z w y := by
  have h4 : (e+c)/10≤1 := by omega
  have h3 : (d+(e+c)/10)/10≤1 := by omega
  have h2 : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  have hb4 : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
  have hb3 : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
  have hb2 : (b+(d+(e+c)/10)/10)/10=0 ∨
      (b+(d+(e+c)/10)/10)/10=1 := by omega
  have hb1 : (a+(b+(d+(e+c)/10)/10)/10)/10=0 ∨
      (a+(b+(d+(e+c)/10)/10)/10)/10=1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,z,w,y] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change z=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change w=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change y=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by
    rcases hb2 with hn | hn <;> rcases hb1 with hm | hm <;> rw [hm] at e1
    all_goals rw [hn] at hm
    all_goals omega
  have third10 : z=10 → b=2 ∨ b=11 := by
    intro hz
    rw [hz] at e2
    rcases ha' with rfl | rfl <;> rcases hb3 with hn | hn <;>
      rcases hb2 with hm | hm <;> simp [hm] at e2
    all_goals rw [hn] at hm
    all_goals omega
  have third14 : z=14 → b=6 ∨ b=15 := by
    intro hz
    rw [hz] at e2
    rcases ha' with rfl | rfl <;> rcases hb3 with hn | hn <;>
      rcases hb2 with hm | hm <;> simp [hm] at e2
    all_goals rw [hn] at hm
    all_goals omega
  have hlo : (e+(d+(b+a/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro hz hw
    have hb' := third10 hz
    have hd' : d=3 ∨ d=12 := by
      rw [hw] at e3
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;>
        simp [hm] at e3
      all_goals rw [hn] at hm
      all_goals omega
    have hhi : 2≤(d+(e+c)/10)%10 := by
      rcases hd' with rfl | rfl <;> omega
    omega
  · intro hz hw
    have hb' := third14 hz
    have hd' : d=4 ∨ d=13 := by
      rw [hw] at e3
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;>
        simp [hm] at e3
      all_goals rw [hn] at hm
      all_goals omega
    have hhi : (d+(e+c)/10)%10≤5 := by
      rcases hd' with rfl | rfl <;> omega
    omega
  · intro hz hw
    have hb' := third14 hz
    have hd' : (d=9 ∧ (e+c)/10=0) ∨ d=18 := by
      rw [hw] at e3
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;>
        simp [hm] at e3
      all_goals rw [hn] at hm
      all_goals omega
    have hhi : 8≤(d+(e+c)/10)%10 := by
      rcases hd' with ⟨rfl,hn⟩ | rfl
      · rw [hn]
        omega
      · omega
    omega
  · intro hz hw
    have hb' := third10 hz
    have hd' : d=5 ∨ d=14 := by
      rw [hw] at e3
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;>
        simp [hm] at e3
      all_goals rw [hn] at hm
      all_goals omega
    have hhi : 4≤(d+(e+c)/10)%10 := by
      rcases hd' with rfl | rfl <;> omega
    omega
  · intro hz hw
    have hb' := third14 hz
    have hd' : d=6 ∨ d=15 := by
      rw [hw] at e3
      rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
        rcases hb4 with hn | hn <;> rcases hb3 with hm | hm <;>
        simp [hm] at e3
      all_goals rw [hn] at hm
      all_goals omega
    have hhi : (d+(e+c)/10)%10≤7 := by
      rcases hd' with rfl | rfl <;> omega
    omega

private theorem partial_bounds (t : Nat) (Q Z : List Nat) (c : Nat)
    (he : partialEdgeB t Q Z c=true) :
    (∀ x∈Q,x≤18) ∧ c≤1 := by
  simp only [partialEdgeB,Bool.and_eq_true,decide_eq_true_eq] at he
  refine ⟨?_,he.1.1.2⟩
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp he.1.1.1.1.2 x hx)

private theorem take_succ_getD (Q : List Nat) (n : Nat) (hn : n<Q.length) :
    Q.take (n+1)=Q.take n ++ [Q.getD n 0] := by
  have hg : Q.getD n 0=Q[n]'hn := by
    simp only [List.getD_eq_getElem?_getD,List.getD_getElem?,dif_pos hn]
  simpa only [hg] using List.take_succ_eq_append_getElem hn

private theorem five_prefix (Q : List Nat) (hQ : 5≤Q.length) :
    Q.take 5=[Q.getD 0 0,Q.getD 1 0,Q.getD 2 0,Q.getD 3 0,Q.getD 4 0] := by
  have h1 := take_succ_getD Q 0 (by omega)
  have h2 := take_succ_getD Q 1 (by omega)
  have h3 := take_succ_getD Q 2 (by omega)
  have h4 := take_succ_getD Q 3 (by omega)
  have h5 := take_succ_getD Q 4 (by omega)
  rw [h5,h4,h3,h2,h1] <;> rfl

/-- The five bounds hold for the actual row43 fifth coefficient whenever
its first two coefficients are11,12. Each original lap is independent. -/
theorem caps_phase43_fifth_bounds
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 2=[11,12]) :
    FifthBounds ((rows.getD (b+43) []).getD 2 0)
      ((rows.getD (b+43) []).getD 3 0)
      ((rows.getD (b+43) []).getD 4 0) := by
  let Q := rows.getD (b+42) []
  let R := rows.getD (b+43) []
  have hw5 := caps_width_five width rows hc
  have hlenQ : Q.length=width :=
    (caps_head_data width rows hc (b+42) (by omega)).source_length
  have hlenR : R.length=width :=
    (caps_head_data width rows hc (b+43) (by omega)).source_length
  have p42 := five_prefix Q (by omega)
  have p43 : R.take 5=[11,12,R.getD 2 0,R.getD 3 0,R.getD 4 0] := by
    change R.take 2=[11,12] at h43
    rw [take_succ_getD R 4 (by omega),take_succ_getD R 3 (by omega),
      take_succ_getD R 2 (by omega),h43] <;> rfl
  have hhead : Q.getD 0 0=4 := by
    have h := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
    have hp : (leftRow (b+42)).getD (cut (b+42)%20) 0=4 := by
      rcases hb with rfl | rfl | rfl <;> decide +kernel
    simpa only [headDigit,Q,hp] using h
  have he := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 (Q.take 5) (R.take 5)
    (highCarry (b+42) Q 5)=true at he
  rw [p42,hhead,p43] at he
  have hg := partial_bounds 42 _ _ _ he
  exact phase42_fifth_bounds
    (Q.getD 1 0) (Q.getD 2 0) (Q.getD 3 0) (Q.getD 4 0)
    (highCarry (b+42) Q 5) (R.getD 2 0) (R.getD 3 0) (R.getD 4 0)
    (hg.1 _ (by simp)) (hg.1 _ (by simp)) (hg.1 _ (by simp))
    (hg.1 _ (by simp)) hg.2 he

#print axioms phase42_fifth_bounds
#print axioms caps_phase43_fifth_bounds
end W20ScalarT240.Terminal42FifthBounds
