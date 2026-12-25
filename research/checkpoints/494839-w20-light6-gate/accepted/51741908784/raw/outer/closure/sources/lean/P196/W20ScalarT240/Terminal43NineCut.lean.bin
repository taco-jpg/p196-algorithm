import P196.W20ScalarT240.JointPhysical
import P196.W20ScalarT240.StationaryNineTail
import P196.W20ScalarT240.PrefixWindowCaps
import P196.W20ScalarT240.WidthFive

/-! The original42 predecessor of [11,12,10,5,2] has a forced nine
at its fifth cell with low carry1 and high carry0. The existing stationary
nine-tail theorem excludes target inlet0 on the SAME original edge.
Structural helpers are attributed copies from Head9Third43Cut and
Terminal48B14Head. SOURCE ONLY: compilation/replay/axiom audit pending. -/
namespace W20ScalarT240.Terminal43NineCut
open ExceptionalPrefix PrefixWindow45 JointChargeSupport
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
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


/-- No tail parameter is invented: c is the original42 omitted-suffix carry. -/
theorem phase42_ten_five_two_forces_nine (a b d e c : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (he : e≤18) (hc : c≤1)
    (hedge : partialEdgeB 42 [4,a,b,d,e] [11,12,10,5,2] c=true) :
    d=12 ∧ e=9 ∧ c=0 := by
  have h4 : (e+c)/10≤1 := by omega
  have h3 : (d+(e+c)/10)/10≤1 := by omega
  have h2 : (b+(d+(e+c)/10)/10)/10≤1 := by omega
  have h1 : (a+(b+(d+(e+c)/10)/10)/10)/10≤1 := by omega
  obtain ⟨e1,e2,e3,e4⟩ := coordinates42 a b d e c [11,12,10,5,2] hedge
  change 12=a%10+(4+(a+(b+(d+(e+c)/10)/10)/10)/10)%10 at e1
  change 10=(b+a/10)%10+(a+(b+(d+(e+c)/10)/10)/10)%10 at e2
  change 5=(d+(b+a/10)/10)%10+(b+(d+(e+c)/10)/10)%10 at e3
  change 2=(e+(d+(b+a/10)/10)/10)%10+(d+(e+c)/10)%10 at e4
  have ha' : a=8 ∨ a=17 := by
    have hbit : (a+(b+(d+(e+c)/10)/10)/10)/10=0 ∨
        (a+(b+(d+(e+c)/10)/10)/10)/10=1 := by omega
    rcases hbit with hbit | hbit <;> simp [hbit] at e1 <;> omega
  have hb' : b=2 ∨ b=11 := by
    have hbit : (b+(d+(e+c)/10)/10)/10=0 ∨
        (b+(d+(e+c)/10)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e2 <;> omega
  have hd' : d=3 ∨ d=12 := by
    have hbit : (d+(e+c)/10)/10=0 ∨ (d+(e+c)/10)/10=1 := by omega
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl <;>
      rcases hbit with hbit | hbit <;> simp [hbit] at e3 <;> omega
  rcases hd' with rfl | rfl
  · omega
  · have hlow2 : a/10≤1 := by omega
    have hlow3 : (b+a/10)/10≤1 := by omega
    have hlow4 : (12+(b+a/10)/10)/10=1 := by omega
    rw [hlow4] at e4
    have hbit : (e+c)/10=0 ∨ (e+c)/10=1 := by omega
    have htail : e=9 ∧ c=0 := by
      rcases hbit with hbit | hbit <;> simp only [hbit] at e4 <;> omega
    exact ⟨rfl,htail⟩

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


private theorem caps_edge_at (width : Nat) (rows : List (List Nat))
    (hc : capsB width rows=true) (t : Nat) (ht : t<240) :
    edgeB width t (rows.getD t []) (rows.getD ((t+1)%240) [])=true := by
  have hh := hc
  simp only [capsB,Bool.and_eq_true,decide_eq_true_eq] at hh
  exact List.all_eq_true.mp hh.2 t (List.mem_range.mpr ht)

/-- This original43 prefix cannot have actual suffix inlet0. The conclusion
uses the existing whole-tail theorem and includes the endpoint width5. -/
theorem caps_phase43_ten_five_two_zero_inlet_excluded
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h43 : (rows.getD (b+43) []).take 5=[11,12,10,5,2])
    (hzero : highCarry (b+43) (rows.getD (b+43) []) 5=0) : False := by
  let Q := rows.getD (b+42) []
  let Z := rows.getD (b+43) []
  let a := Q.getD 1 0
  let v := Q.getD 2 0
  let d := Q.getD 3 0
  let e := Q.getD 4 0
  let c := highCarry (b+42) Q 5
  have hw5 := caps_width_five width rows hc
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+42) (by omega)).source_length
  have head := caps_head_bulk_except45 width rows hc (b+42) (by omega) (by omega)
  have ports :
      (leftRow (b+42)).getD (cut (b+42)%20) 0=4 ∧
      clock (b+42)=1 ∧ advance (b+42)=0 ∧
      leftLow (b+42) (cut (b+42))=0 := by
    rcases hb with rfl | rfl | rfl <;> decide +kernel
  have hhead : Q.getD 0 0=4 := head.trans ports.1
  have p42 : Q.take 5=[4,a,v,d,e] := by
    have hp := five_prefix Q (by omega)
    change Q.take 5=[Q.getD 0 0,a,v,d,e] at hp
    rw [hhead] at hp
    exact hp
  have edge := caps_window_partial_edge width rows hc b hb
    42 (by decide) 5 (by decide) hw5
  change partialEdgeB 42 (Q.take 5) (Z.take 5) c=true at edge
  change Z.take 5=[11,12,10,5,2] at h43
  rw [p42,h43] at edge
  have bounds := partial_bounds 42 _ _ _ edge
  have ha : a≤18 := bounds.1 _ (by simp)
  have hv : v≤18 := bounds.1 _ (by simp)
  have hd : d≤18 := bounds.1 _ (by simp)
  have he : e≤18 := bounds.1 _ (by simp)
  obtain ⟨hd12,he9,hc0⟩ :=
    phase42_ten_five_two_forces_nine a v d e c ha hv hd he bounds.2 edge
  have low : lowCarry (b+42) Q 5=1 := by
    unfold lowCarry
    rw [p42,ports.2.2.2,hd12,he9]
    change (9+(12+(v+a/10)/10)/10)/10=1
    have hlo2 : a/10≤1 := by omega
    have hlo3 : (v+a/10)/10≤1 := by omega
    have hlo4 : (12+(v+a/10)/10)/10=1 := by omega
    rw [hlo4]
  have full := caps_edge_at width rows hc (b+42) (by omega)
  have hindex : (b+42+1)%240=b+43 := by omega
  rw [hindex] at full
  change edgeB width (b+42) Q Z=true at full
  exact StationaryNineTail.stationary_nine_tail_impossible
    width (b+42) (b+43) Q Z 5 full ports.2.1 ports.2.2.1
    (by decide) hw5 he9 low hc0 hzero

#print axioms phase42_ten_five_two_forces_nine
#print axioms caps_phase43_ten_five_two_zero_inlet_excluded
end W20ScalarT240.Terminal43NineCut
