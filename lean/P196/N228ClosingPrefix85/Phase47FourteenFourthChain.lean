import P196.N228ClosingPrefix85.Phase44NoSeventeenPairs
import P196.N228ClosingPrefix85.Phase50FourteenFourthSources

/-! The last c14 branch, with all four actual edges and complete tails.

The first namespace is the exact body of the previously checked
C14LastFourthScalarDiagnostic01.lean, with only its import moved to the
single dependency above. Its scalar checks are not rerun here.

The original-Q theorem below additionally uses the pending
Phase50FourteenFourthSources module. This source is a prospective
necessary-condition theorem, not a compiled acceptance or an existence
claim. Every frame uses the same Q and the same independent Fin3 lap. -/

namespace N228ClosingPrefix85.C14LastFourthDiagnostic
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

#check "D64B_C14_LAST_FOURTH_SCALAR01_BEGIN"

private theorem prefix1515_sources
    (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+k)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=15) :
    (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) := by
  have hq : (b+k)/10≤1 := by omega
  have hqc : (b+k)/10=0 ∨ (b+k)/10=1 := by omega
  have hac : a=8 ∨ a=17 := by
    clear h1
    have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    have hr : (a+(b+k)/10)/10=0 ∨ (a+(b+k)/10)/10=1 := by omega
    have da := Nat.mod_add_div (a+1) 10
    have ea := Nat.mod_add_div (a+(b+k)/10) 10
    rcases hl with hl|hl <;> rcases hr with hr|hr
    all_goals rw [hl] at da
    all_goals rw [hr] at h0 ea
    all_goals omega
  refine ⟨hac,?_⟩
  rcases hac with rfl|rfl
  · have he : b%10+8+(b+k)/10=15 := by
      rcases hqc with hqc|hqc
      all_goals simpa [hqc,Nat.add_assoc] using h1
    have db := Nat.mod_add_div b 10
    have eb := Nat.mod_add_div (b+k) 10
    have hbl : b/10=0 ∨ b/10=1 := by omega
    rcases hbl with hbl|hbl
    all_goals rw [hbl] at db
    all_goals omega
  · have he : (b+1)%10+7+(b+k)/10=15 := by
      rcases hqc with hqc|hqc
      all_goals simpa [hqc,Nat.add_assoc] using h1
    have db := Nat.mod_add_div (b+1) 10
    have eb := Nat.mod_add_div (b+k) 10
    have hbl : (b+1)/10=0 ∨ (b+1)/10=1 := by omega
    rcases hbl with hbl|hbl
    all_goals rw [hbl] at db
    all_goals omega

#check "D64B_C14_LAST_FOURTH_SCALAR01_PAIR_COMPLETE"

private theorem third_sixteen_sources
    (b l c q : Nat) (hc : c≤18) (hq : q≤1)
    (hbl : (b=7 ∧ l=0) ∨ (b=16 ∧ l=1))
    (he : (c+l)%10+(b+(c+q)/10)%10=16) :
    (c=9 ∧ q=0) ∨ c=18 := by
  have hr : (c+q)/10≤1 := by omega
  have hrc : (c+q)/10=0 ∨ (c+q)/10=1 := by omega
  rcases hbl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have ht : c%10+7+(c+q)/10=16 := by
      rcases hrc with hrc|hrc
      all_goals simpa [hrc,Nat.add_assoc] using he
    have dc := Nat.mod_add_div c 10
    have ec := Nat.mod_add_div (c+q) 10
    have hcl : c/10=0 ∨ c/10=1 := by omega
    rcases hcl with hcl|hcl
    all_goals rw [hcl] at dc
    all_goals omega
  · have ht : (c+1)%10+6+(c+q)/10=16 := by
      rcases hrc with hrc|hrc
      all_goals simpa [hrc,Nat.add_assoc] using he
    have dc := Nat.mod_add_div (c+1) 10
    have ec := Nat.mod_add_div (c+q) 10
    have hcl : (c+1)/10=0 ∨ (c+1)/10=1 := by omega
    rcases hcl with hcl|hcl
    all_goals rw [hcl] at dc
    all_goals omega

#check "D64B_C14_LAST_FOURTH_SCALAR01_THIRD_COMPLETE"

/-- The four actual scalar equations of closing46 with target prefix
15,15,16 force the next target coefficient to be at least8. -/
theorem phase46_prefix151516_fourth_lower_scalar
    (a b c d k z : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+(d+k)/10)/10)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=15)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=16)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=z) :
    8≤z := by
  have hqd : (d+k)/10≤1 := by omega
  have hqc : (c+(d+k)/10)/10≤1 := by omega
  obtain ⟨hac,hbc⟩ := prefix1515_sources a b ((c+(d+k)/10)/10)
    ha hb hqc h0 h1
  have hbl : (b=7 ∧ (b+(a+1)/10)/10=0) ∨
      (b=16 ∧ (b+(a+1)/10)/10=1) := by
    rcases hac with rfl|rfl <;> rcases hbc with rfl|rfl
    all_goals simp
  have hs := third_sixteen_sources b ((b+(a+1)/10)/10)
    c ((d+k)/10) hc hqd hbl h2
  rcases hs with ⟨rfl,hq0⟩|rfl
  · simp [hq0] at h3
    omega
  · have hqd_cases : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
    rcases hqd_cases with hqd_cases|hqd_cases
    all_goals simp [hqd_cases] at h3
    all_goals omega

#print axioms phase46_prefix151516_fourth_lower_scalar
#check "D64B_C14_LAST_FOURTH_SCALAR01_LOWER_COMPLETE"

/-- Combine the last c14 predecessor's aligned fourth cell with the
following shifted edge and the already identified future fourth cases.
This is a scalar implication; full original-Q lifting is separate. -/
theorem last_c14_fourth_chain_scalar
    (p a b kP kA : Nat)
    (hp : 8≤p) (hsmall : p+kP<10) (hkP : kP≤1) (hkA : kA≤1)
    (h47 : a=(p+1)%10+p+kP)
    (h48 : b=(a+1)%10+3+(a+kA)/10)
    (hb : b=4 ∨ b=5 ∨ b=6) :
    p=9 ∧ kP=0 ∧ a=9 ∧ b=4 ∧ kA=1 := by
  have hp_cases : p=8 ∨ p=9 := by omega
  rcases hp_cases with rfl|rfl
  · have hkP_cases : kP=0 ∨ kP=1 := by omega
    rcases hkP_cases with rfl|rfl
    all_goals simp at h47
    all_goals subst a
    all_goals simp at h48
    all_goals omega
  · have hkP0 : kP=0 := by omega
    subst kP
    have ha9 : a=9 := by simpa using h47
    subst a
    have hbform : b=3+(9+kA)/10 := by simpa using h48
    omega

#print axioms last_c14_fourth_chain_scalar
#check "D64B_C14_LAST_FOURTH_SCALAR01_COMPLETE"

/-- The target fourth coefficient9 also restricts the source cells. -/
theorem phase46_prefix1515169_source_cases_scalar
    (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+6+(a+(b+(c+(d+k)/10)/10)/10)/10=15)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=15)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=16)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=9) :
    (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
    ((b=7 ∧ c=9 ∧ d=0) ∨
      (c=18 ∧ (d=0 ∨ (d=9 ∧ k=1)))) := by
  have hqd : (d+k)/10≤1 := by omega
  have hqc : (c+(d+k)/10)/10≤1 := by omega
  obtain ⟨hac,hbc⟩ := prefix1515_sources a b ((c+(d+k)/10)/10)
    ha hb hqc h0 h1
  have hbl : (b=7 ∧ (b+(a+1)/10)/10=0) ∨
      (b=16 ∧ (b+(a+1)/10)/10=1) := by
    rcases hac with rfl|rfl <;> rcases hbc with rfl|rfl
    all_goals simp
  have hs := third_sixteen_sources b ((b+(a+1)/10)/10)
    c ((d+k)/10) hc hqd hbl h2
  refine ⟨hac,hbc,?_⟩
  rcases hs with ⟨rfl,hq0⟩|rfl
  · rcases hbl with ⟨hb7,hl0⟩|⟨hb16,hl1⟩
    · have hsmall : d+k<10 := Nat.lt_of_div_eq_zero (by decide) hq0
      have hdsmall : d<10 :=
        Nat.lt_of_le_of_lt (Nat.le_add_right d k) hsmall
      have hz : d=0 := by
        simpa [hl0,hq0,Nat.mod_eq_of_lt hdsmall] using h3
      exact Or.inl ⟨hb7,rfl,hz⟩
    · rw [hl1,hq0,hb16] at h2
      simp at h2
  · have hl : (18+(b+(a+1)/10)/10)/10=1 := by
      rcases hbl with ⟨_,h⟩|⟨_,h⟩ <;> simp [h]
    rw [hl] at h3
    clear h0 h1 h2 ha hb hqc hac hbc hbl
    have hqd_cases : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
    refine Or.inr ⟨rfl,?_⟩
    rcases hqd_cases with hq0|hq1
    · have hsmall : d+k<10 := Nat.lt_of_div_eq_zero (by decide) hq0
      have hz : (d+1)%10=1 := by simpa [hq0] using h3
      left
      omega
    · have hz : (d+1)%10=0 := by simpa [hq1] using h3
      right
      omega

#print axioms phase46_prefix1515169_source_cases_scalar

end N228ClosingPrefix85.C14LastFourthDiagnostic

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

-- These three extraction helpers are name-only copies from the exact
-- pending Phase50FourteenFourthSources source.
private theorem last14_prefix_three
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::A) (x::y::z::B)) :
    prefixFrame f [a,b,c] (exitCarry A.reverse f.highIn)=[x,y,z] := by
  have hp := take_window_prefix f [a,b,c] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c]++A)=f.targetLeft++(x::y::z::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem last14_prefix_four
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d x y z w : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::A) (x::y::z::w::B)) :
    prefixFrame f [a,b,c,d] (exitCarry A.reverse f.highIn)=[x,y,z,w] := by
  have hp := take_window_prefix f [a,b,c,d] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d]++A)=f.targetLeft++(x::y::z::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem last14_predecessor_fourth
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c x y z w : Nat) (A B : List Nat) (hg : Geometry f)
    (h : Accept f (a::b::c::A) (x::y::z::w::B)) :
    ∃ d D, A=d::D := by
  have hn := accepted_length f (a::b::c::A) (x::y::z::w::B) hg h
  cases A with
  | nil =>
    simp only [List.length_cons,List.length_nil] at hn
    omega
  | cons d D => exact ⟨d,D,rfl⟩

private theorem last14_four_source
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (U T : List Nat) (x y z w : Nat) (hg : Geometry f)
    (h : Accept f U (x::y::z::w::T)) :
    ∃ a b c d A, U=a::b::c::d::A := by
  have hn := accepted_length f U (x::y::z::w::T) hg h
  cases U with
  | nil => simp at hn
  | cons a U =>
    cases U with
    | nil => simp at hn
    | cons b U =>
      cases U with
      | nil => simp at hn
      | cons c U =>
        cases U with
        | nil => simp at hn
        | cons d A => exact ⟨a,b,c,d,A,rfl⟩

private theorem last14_aligned_twelve_inverse
    (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hhi : (a+k)/10=1)
    (he : (a+1)%10+(a+k)%10=12) :
    a=15 ∧ k=1 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+k) 10
  have dm : (a+1)%10<10 := Nat.mod_lt _ (by decide)
  have em : (a+k)%10<10 := Nat.mod_lt _ (by decide)
  rw [hhi] at ea
  rcases hl with hl|hl
  all_goals rw [hl] at da
  all_goals omega

private theorem last14_aligned_thirteen_inverse
    (a k : Nat) (ha : a≤18) (hk : k≤1)
    (hhi : (a+k)/10=1)
    (he : (a+1)%10+(a+k)%10=13) :
    a=16 ∧ k=0 := by
  have hl : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
  have da := Nat.mod_add_div (a+1) 10
  have ea := Nat.mod_add_div (a+k) 10
  have dm : (a+1)%10<10 := Nat.mod_lt _ (by decide)
  have em : (a+k)%10<10 := Nat.mod_lt _ (by decide)
  rw [hhi] at ea
  rcases hl with hl|hl
  all_goals rw [hl] at da
  all_goals omega

/-- The full guarded closing47 inverse fixes all three leading source
cells. The fourth source and its actual reverse tail carry are retained. -/
private theorem last14_phase47_prefix121213_source
    (V A : List Nat) (a4 : Nat)
    (h47 : Accept closing47 V (12::12::13::a4::A)) :
    ∃ p P, V=15::15::16::p::P ∧ bounded P ∧
      p+exitCarry P.reverse 0<10 ∧
      a4=(p+1)%10+p+exitCarry P.reverse 0 := by
  obtain ⟨a,b,c,p,P,rfl⟩ :=
    last14_four_source closing47 V A 12 12 13 a4 (by decide) h47
  have ha : a≤18 := h47.1 a (by simp)
  have hb : b≤18 := h47.1 b (by simp)
  have hc : c≤18 := h47.1 c (by simp)
  have bP : bounded P := fun x hx => h47.1 x (by simp [hx])
  have bPP : bounded (p::P) := fun x hx => h47.1 x (by simp [hx])
  have hk : exitCarry (p::P).reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bPP x (List.mem_reverse.mp hx))
  have hqC : (c+exitCarry (p::P).reverse 0)/10≤1 := by omega
  have hqB : (b+(c+exitCarry (p::P).reverse 0)/10)/10≤1 := by omega
  have h47f : Accept f1 (a::b::c::p::P) (12::12::13::a4::A) := by
    simpa only [closing47] using h47
  have hguard := ((accept1 _ _).mp h47f).2.1
  have hhi :
      (a+(b+(c+exitCarry (p::P).reverse 0)/10)/10)/10=1 := by
    simpa only [high_cons] using hguard
  have hp := last14_prefix_three closing47
    a b c 12 12 13 (p::P) (a4::A) rfl h47
  have hp1 :
      [(a+1)%10+(a+(b+(c+exitCarry (p::P).reverse 0)/10)/10)%10,
       (b+(a+1)/10)%10+(b+(c+exitCarry (p::P).reverse 0)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(c+exitCarry (p::P).reverse 0)%10]
        =[12,12,13] := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hp
  simp only [List.cons.injEq] at hp1
  obtain ⟨rfl,hqB1⟩ := last14_aligned_twelve_inverse
    a ((b+(c+exitCarry (p::P).reverse 0)/10)/10) ha hqB hhi hp1.1
  have hb12 :
      (b+1)%10+(b+(c+exitCarry (p::P).reverse 0)/10)%10=12 := by
    simpa using hp1.2.1
  obtain ⟨rfl,hqC1⟩ := last14_aligned_twelve_inverse
    b ((c+exitCarry (p::P).reverse 0)/10) hb hqC hqB1 hb12
  have hc13 :
      (c+1)%10+(c+exitCarry (p::P).reverse 0)%10=13 := by
    simpa using hp1.2.2.1
  obtain ⟨rfl,hk0⟩ := last14_aligned_thirteen_inverse
    c (exitCarry (p::P).reverse 0) hc hk hqC1 hc13
  have hsmall : p+exitCarry P.reverse 0<10 := by
    have hz : (p+exitCarry P.reverse 0)/10=0 := by
      simpa only [high_cons] using hk0
    omega
  have hp4 := last14_prefix_four closing47
    15 15 16 p 12 12 13 a4 P A rfl h47
  have hd := congrArg (List.drop 3) hp4
  have he : (p+1)%10+(p+exitCarry P.reverse 0)%10=a4 := by
    simpa [prefixFrame,closing47,f1,digits,exitCarry] using hd
  rw [Nat.mod_eq_of_lt hsmall] at he
  exact ⟨p,P,rfl,bP,hsmall,by omega⟩

private theorem last14_phase48_fourth
    (a b : Nat) (A B : List Nat)
    (h48 : Accept closing48 (12::12::13::a::A) (5::6::7::b::B)) :
    b=(a+1)%10+3+(a+exitCarry A.reverse 1)/10 := by
  have ha : a≤18 := h48.1 a (by simp)
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hk : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have hq : (a+exitCarry A.reverse 1)/10=0 ∨
      (a+exitCarry A.reverse 1)/10=1 := by omega
  have hp := last14_prefix_four closing48
    12 12 13 a 5 6 7 b A B rfl h48
  have hd := congrArg (List.drop 3) hp
  have he : (a+1)%10+3+(a+exitCarry A.reverse 1)/10=b := by
    rcases hq with hq|hq
    all_goals
      simpa [prefixFrame,closing48,digits,exitCarry,hq,Nat.add_assoc] using hd
  exact he.symm

private theorem last14_odd_complete
    (U V : List Nat)
    (hw : window U 1 0 [5+exitCarry U 1] [] [5]=V++[10]) :
    aligned U 1 0=V ∧ exitCarry U 1=0 := by
  rw [odd_window] at hw
  simp only [List.zipWith_cons_cons,List.zipWith_nil_left] at hw
  have hlast := congrArg (fun L : List Nat => L.getLastD 0) hw
  simp at hlast
  have hz : exitCarry U 1=0 := by omega
  refine ⟨?_,hz⟩
  have he : aligned U 1 0++[10]=V++[10] := by simpa [hz] using hw
  exact List.append_cancel_right he

/-- Every actual closing46 edge with target prefix15,15,16 and a
fourth cell has that fourth cell at least8. No tail is enumerated. -/
theorem phase46_prefix151516_fourth_lower
    (U P : List Nat) (p : Nat)
    (h46 : Accept closing46 U (15::15::16::p::P)) :
    8≤p := by
  obtain ⟨a,b,c,d,A,rfl⟩ :=
    last14_four_source closing46 U P 15 15 16 p (by decide) h46
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have hd : d≤18 := h46.1 d (by simp)
  have bA : bounded A := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry A.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have qD : (d+exitCarry A.reverse 0)/10≤1 := by omega
  have qC : (c+(d+exitCarry A.reverse 0)/10)/10≤1 := by omega
  have qB : (b+(c+(d+exitCarry A.reverse 0)/10)/10)/10≤1 := by omega
  have qA :
      (a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_four closing46
    a b c d 15 15 16 p A P rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry A.reverse 0)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry A.reverse 0)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry A.reverse 0)/10)%10]
        =[15,15,16,p] := by
    rcases qA with qA|qA
    all_goals
      simpa [prefixFrame,closing46,digits,exitCarry,qA,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact C14LastFourthDiagnostic.phase46_prefix151516_fourth_lower_scalar
    a b c d (exitCarry A.reverse 0) p ha hb hc hd hk
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1

/-- Three actual preceding edges select the only fourth-cell branch
compatible with the already established phase49 fourth alternatives.
All source cells and both reverse tail carries refer to these same words. -/
theorem phases46_48_prefix121213_fourth_chain
    (U V : List Nat) (a b : Nat) (A B : List Nat)
    (h46 : Accept closing46 U V)
    (h47 : Accept closing47 V (12::12::13::a::A))
    (h48 : Accept closing48 (12::12::13::a::A) (5::6::7::b::B))
    (hb : b=4 ∨ b=5 ∨ b=6) :
    ∃ P, bounded P ∧ V=15::15::16::9::P ∧ a=9 ∧ b=4 ∧
      exitCarry P.reverse 0=0 ∧ exitCarry A.reverse 1=1 := by
  obtain ⟨p,P,rfl,bP,hsmall,he47⟩ :=
    last14_phase47_prefix121213_source V A a h47
  have hp := phase46_prefix151516_fourth_lower U P p h46
  have he48 := last14_phase48_fourth a b A B h48
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hkP : exitCarry P.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bP x (List.mem_reverse.mp hx))
  have hkA : exitCarry A.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bA x (List.mem_reverse.mp hx))
  have result := C14LastFourthDiagnostic.last_c14_fourth_chain_scalar
    p a b (exitCarry P.reverse 0) (exitCarry A.reverse 1)
    hp hsmall hkP hkA he47 he48 hb
  rcases result with ⟨rfl,hP,rfl,rfl,hA⟩
  exact ⟨P,bP,rfl,rfl,rfl,hP,hA⟩

/-- These are complete finite-tail equations, including both odd terminal
borders and the shifted closing48 terminal border. They are not a prefix
projection or a fresh choice of carry bits. -/
private theorem last14_full_tail_conditions
    (P A B C : List Nat)
    (hP : exitCarry P.reverse 0=0)
    (hA : exitCarry A.reverse 1=1)
    (hB : exitCarry B.reverse 0=1)
    (h47 : Accept closing47 (15::15::16::9::P) (12::12::13::9::A))
    (h48 : Accept closing48 (12::12::13::9::A) (5::6::7::4::B))
    (h49 : Accept closing49 (5::6::7::4::B) (11::12::14::9::C)) :
    exitCarry P 1=0 ∧ A=aligned P 1 0 ∧
      window A 1 1 [exitCarry A 1] [0] []=B++[5] ∧
      exitCarry B 0=0 ∧ C=aligned B 0 0 ∧
      P.length=A.length ∧ A.length=B.length ∧ B.length=C.length := by
  have h47f : Accept f1 (15::15::16::9::P) (12::12::13::9::A) := by
    simpa only [closing47] using h47
  obtain ⟨he47,hl47⟩ := last14_odd_complete _ _ ((accept1 _ _).mp h47f).2.2
  have hPlo : exitCarry P 1=0 := by
    simpa [exitCarry] using hl47
  have hPA : A=aligned P 1 0 := by
    have hd := congrArg (List.drop 4) he47
    simpa [aligned_cons,high_cons,hP] using hd.symm
  have h49f : Accept f5 (5::6::7::4::B) (11::12::14::9::C) := by
    simpa only [closing49] using h49
  obtain ⟨he49,hl49⟩ := last14_odd_complete _ _ ((accept5 _ _).mp h49f).2.2
  have hBlo : exitCarry B 0=0 := by
    simpa [exitCarry] using hl49
  have hBC : C=aligned B 0 0 := by
    have hd := congrArg (List.drop 4) he49
    simpa [aligned_cons,high_cons,hB] using hd.symm
  have bA : bounded A := fun x hx => h48.1 x (by simp [hx])
  have hlBound : exitCarry A 1≤1 := exit_bound A 1 (by decide) bA
  have hlCases : exitCarry A 1=0 ∨ exitCarry A 1=1 := by omega
  have hw0 := h48.2.2.1
  have hw :
      window (12::12::13::9::A) 1 1 [exitCarry A 1] [2] []=
        (5::6::7::4::B)++[5] := by
    rcases hlCases with hl|hl
    all_goals
      simpa [frameWindow,closing48,high_cons,hA,exitCarry,hl] using hw0
  have hAB : window A 1 1 [exitCarry A 1] [0] []=B++[5] := by
    have hd := congrArg (List.drop 4) hw
    simpa [window_cons,high_cons,hA] using hd
  have hn47 := accepted_length closing47
    (15::15::16::9::P) (12::12::13::9::A) (by decide) h47
  have hn48 := accepted_length closing48
    (12::12::13::9::A) (5::6::7::4::B) (by decide) h48
  have hn49 := accepted_length closing49
    (5::6::7::4::B) (11::12::14::9::C) (by decide) h49
  simp only [List.length_cons] at hn47 hn48 hn49
  exact ⟨hPlo,hPA,hAB,hBlo,hBC,by omega,by omega,by omega⟩

/-- On each independent original Fin3 lap, the simultaneous phase59
9,11 route, phase50 11,12,14 route and phase48 12,12,13 route force
the correlated fourth cells9,9,4,9. The complete words, four actual
edges, reverse tail carries0,1,1 and full terminal-tail equations remain
in the conclusion. No leading85 or additional width premise is used. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ P A B C, bounded P ∧ bounded A ∧ bounded B ∧ bounded C ∧
      Q ((76*k.val+199)%228)=15::15::16::9::P ∧
      Q ((76*k.val+200)%228)=12::12::13::9::A ∧
      Q ((76*k.val+201)%228)=5::6::7::4::B ∧
      Q ((76*k.val+202)%228)=11::12::14::9::C ∧
      S=9::A ∧ R=9::C ∧
      exitCarry P.reverse 0=0 ∧ exitCarry A.reverse 1=1 ∧
      exitCarry B.reverse 0=1 ∧
      Accept closing46 (Q ((76*k.val+198)%228)) (15::15::16::9::P) ∧
      Accept closing47 (15::15::16::9::P) (12::12::13::9::A) ∧
      Accept closing48 (12::12::13::9::A) (5::6::7::4::B) ∧
      Accept closing49 (5::6::7::4::B) (11::12::14::9::C) ∧
      exitCarry P 1=0 ∧ A=aligned P 1 0 ∧
      window A 1 1 [exitCarry A 1] [0] []=B++[5] ∧
      exitCarry B 0=0 ∧ C=aligned B 0 0 ∧
      P.length=A.length ∧ A.length=B.length ∧ B.length=C.length := by
  obtain ⟨b,c,B,C,bB,bC,h49word,h50full,hR,hcases⟩ :=
    first228_phase59_prefix911_prefix111214_fourth_sources
      Q h k T R h59 h50word
  let s : Nat := (76*k.val+198)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hs2 : s+2<228 := by dsimp [s]; omega
  have hs3 : s+3<228 := by dsimp [s]; omega
  have hs4 : s+4<228 := by dsimp [s]; omega
  have hm0 : s%76=46 := by dsimp [s]; omega
  have hm1 : (s+1)%76=47 := by dsimp [s]; omega
  have hm2 : (s+2)%76=48 := by dsimp [s]; omega
  have hm3 : (s+3)%76=49 := by dsimp [s]; omega
  have hr1 : (76*k.val+199)%228=s+1 := by dsimp [s]; omega
  have hr2 : (76*k.val+200)%228=s+2 := by dsimp [s]; omega
  have hr3 : (76*k.val+201)%228=s+3 := by dsimp [s]; omega
  have hr4 : (76*k.val+202)%228=s+4 := by dsimp [s]; omega
  have hn1 : s+1+1=s+2 := by omega
  have hn2 : s+2+1=s+3 := by omega
  have hn3 : s+3+1=s+4 := by omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he46 : Accept closing46 (Q s) (Q (s+1)) := by
    simpa only [hm0,table46,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  have he47 : Accept closing47 (Q (s+1)) (Q (s+2)) := by
    simpa only [hm1,table47,hn1,Nat.mod_eq_of_lt hs1,Nat.mod_eq_of_lt hs2]
      using hl (s+1) hs1
  have he48 : Accept closing48 (Q (s+2)) (Q (s+3)) := by
    simpa only [hm2,table48,hn2,Nat.mod_eq_of_lt hs2,Nat.mod_eq_of_lt hs3]
      using hl (s+2) hs2
  have he49 : Accept closing49 (Q (s+3)) (Q (s+4)) := by
    simpa only [hm3,table49,hn3,Nat.mod_eq_of_lt hs3,Nat.mod_eq_of_lt hs4]
      using hl (s+3) hs3
  have ht48 : Q (s+2)=12::12::13::S := by
    simpa only [hr2] using h48word
  have ht49 : Q (s+3)=5::6::7::b::B := by
    simpa only [hr3] using h49word
  have ht50 : Q (s+4)=11::12::14::c::C := by
    simpa only [hr4] using h50full
  have e48 : Accept closing48 (12::12::13::S) (5::6::7::b::B) := by
    simpa only [ht48,ht49] using he48
  obtain ⟨a,A,rfl⟩ := last14_predecessor_fourth
    closing48 12 12 13 5 6 7 b S B (by decide) e48
  have e47 : Accept closing47 (Q (s+1)) (12::12::13::a::A) := by
    simpa only [ht48] using he47
  have hbCases : b=4 ∨ b=5 ∨ b=6 := by omega
  obtain ⟨P,bP,h47full,ha,hb,hP,hA⟩ :=
    phases46_48_prefix121213_fourth_chain
      (Q s) (Q (s+1)) a b A B he46 e47 e48 hbCases
  rcases ha with rfl
  rcases hb with rfl
  have hBc : exitCarry B.reverse 0=1 ∧ c=9 := by omega
  rcases hBc with ⟨hB,rfl⟩
  have bA : bounded A := fun x hx => e48.1 x (by simp [hx])
  have e46full : Accept closing46 (Q s) (15::15::16::9::P) := by
    simpa only [h47full] using he46
  have e47full : Accept closing47 (15::15::16::9::P) (12::12::13::9::A) := by
    simpa only [h47full] using e47
  have e49full : Accept closing49 (5::6::7::4::B) (11::12::14::9::C) := by
    simpa only [ht49,ht50] using he49
  have h47word : Q ((76*k.val+199)%228)=15::15::16::9::P := by
    simpa only [hr1] using h47full
  have htail := last14_full_tail_conditions P A B C hP hA hB
    e47full e48 e49full
  exact ⟨P,A,B,C,bP,bA,bB,bC,h47word,h48word,h49word,h50full,rfl,hR,
    hP,hA,hB,e46full,e47full,e48,e49full,htail⟩

/-- The actual closing46 preimage of prefix15,15,16,9 has four bounded
source cells. Its fourth-cell alternatives retain the reverse carry of
the same arbitrary tail; the complete edge and tail length remain. -/
theorem phase46_prefix1515169_sources
    (U P : List Nat)
    (h46 : Accept closing46 U (15::15::16::9::P)) :
    ∃ a b c d D, bounded D ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ U=a::b::c::d::D ∧
      exitCarry D.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ exitCarry D.reverse 0=1)))) ∧
      Accept closing46 (a::b::c::d::D) (15::15::16::9::P) ∧
      D.length=P.length := by
  obtain ⟨a,b,c,d,D,rfl⟩ :=
    last14_four_source closing46 U P 15 15 16 9 (by decide) h46
  have ha : a≤18 := h46.1 a (by simp)
  have hb : b≤18 := h46.1 b (by simp)
  have hc : c≤18 := h46.1 c (by simp)
  have hd : d≤18 := h46.1 d (by simp)
  have bD : bounded D := fun x hx => h46.1 x (by simp [hx])
  have hk : exitCarry D.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bD x (List.mem_reverse.mp hx))
  have qD : (d+exitCarry D.reverse 0)/10≤1 := by omega
  have qC : (c+(d+exitCarry D.reverse 0)/10)/10≤1 := by omega
  have qB : (b+(c+(d+exitCarry D.reverse 0)/10)/10)/10≤1 := by omega
  have qA :
      (a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)/10=0 ∨
      (a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_four closing46
    a b c d 15 15 16 9 D P rfl h46
  have hp1 :
      [(a+1)%10+6+(a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry D.reverse 0)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry D.reverse 0)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry D.reverse 0)/10)%10]
        =[15,15,16,9] := by
    rcases qA with qA|qA
    all_goals
      simpa [prefixFrame,closing46,digits,exitCarry,qA,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  have result := C14LastFourthDiagnostic.phase46_prefix1515169_source_cases_scalar
    a b c d (exitCarry D.reverse 0) ha hb hc hd hk
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1
  have hn := accepted_length closing46
    (a::b::c::d::D) (15::15::16::9::P) (by decide) h46
  simp only [List.length_cons] at hn
  exact ⟨a,b,c,d,D,bD,ha,hb,hc,hd,rfl,hk,
    result.1,result.2.1,result.2.2,h46,by omega⟩

/-- The same original-Q c14 route also restricts its actual phase46
source. The inherited four-edge chain and complete tail equations are
retained, together with the bounded source tail and its own reverse carry.
These are necessary alternatives, not assertions of realizability. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_phase46_sources
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d D P A B C,
      bounded D ∧ bounded P ∧ bounded A ∧ bounded B ∧ bounded C ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧
      Q ((76*k.val+198)%228)=a::b::c::d::D ∧
      Q ((76*k.val+199)%228)=15::15::16::9::P ∧
      Q ((76*k.val+200)%228)=12::12::13::9::A ∧
      Q ((76*k.val+201)%228)=5::6::7::4::B ∧
      Q ((76*k.val+202)%228)=11::12::14::9::C ∧
      S=9::A ∧ R=9::C ∧
      exitCarry D.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ exitCarry D.reverse 0=1)))) ∧
      exitCarry P.reverse 0=0 ∧ exitCarry A.reverse 1=1 ∧
      exitCarry B.reverse 0=1 ∧
      Accept closing46 (a::b::c::d::D) (15::15::16::9::P) ∧
      Accept closing47 (15::15::16::9::P) (12::12::13::9::A) ∧
      Accept closing48 (12::12::13::9::A) (5::6::7::4::B) ∧
      Accept closing49 (5::6::7::4::B) (11::12::14::9::C) ∧
      exitCarry P 1=0 ∧ A=aligned P 1 0 ∧
      window A 1 1 [exitCarry A 1] [0] []=B++[5] ∧
      exitCarry B 0=0 ∧ C=aligned B 0 0 ∧
      D.length=P.length ∧ P.length=A.length ∧
      A.length=B.length ∧ B.length=C.length := by
  obtain ⟨P,A,B,C,bP,bA,bB,bC,h47word,h48full,h49word,h50full,
    hS,hR,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,
    hnPA,hnAB,hnBC⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
      Q h k T R S h59 h50word h48word
  obtain ⟨a,b,c,d,D,bD,ha,hb,hc,hd,h46word,hk,hac,hbc,hcases,
    e46full,hnDP⟩ :=
    phase46_prefix1515169_sources (Q ((76*k.val+198)%228)) P e46
  exact ⟨a,b,c,d,D,P,A,B,C,bD,bP,bA,bB,bC,ha,hb,hc,hd,
    h46word,h47word,h48full,h49word,h50full,hS,hR,hk,hac,hbc,hcases,
    hP,hA,hB,e46full,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,
    hnDP,hnPA,hnAB,hnBC⟩

#print axioms phase46_prefix1515169_sources
#print axioms first228_phase59_prefix911_prefix111214_prefix121213_phase46_sources

#print axioms phase46_prefix151516_fourth_lower
#print axioms phases46_48_prefix121213_fourth_chain
#print axioms first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
end N228ClosingPrefix85

/-! Additive fifth-cell lift. The preceding20 declarations remain exact.
The following three namespaces retain the checked generic/scalar bodies,
with only their leading imports relocated to the existing dependency.
The new original-Q linkage below is uncompiled and its imported source17
still requires exact artifact acceptance. All finite tails are retained. -/

namespace N228ClosingPrefix85.C14FifthTail
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.NeutralEvenBarrier
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

/-- The first coefficients of the three remaining tails are forced by
their actual aligned/shifted equations and reverse carry exits. -/
theorem fifth_cell_scalar
    (p a b kP kA kB : Nat)
    (ha : a≤18) (hkP : kP≤1) (hkA : kA≤1) (hkB : kB≤1)
    (hP : p+kP<10) (hA : 10≤a+kA) (hB : 10≤b+kB)
    (ea : a=(p+1)%10+p+kP)
    (eb : b=(a+1)%10) :
    p=8 ∧ kP=1 ∧ a=18 ∧ b=9 ∧ kB=1 := by
  have hbsmall : b<10 := by
    rw [eb]
    exact Nat.mod_lt _ (by decide)
  have hb9 : b=9 := by omega
  have hkB1 : kB=1 := by omega
  have ha18 : a=18 := by
    have dec := Nat.mod_add_div (a+1) 10
    have hq : (a+1)/10=0 ∨ (a+1)/10=1 := by omega
    rcases hq with hq|hq
    all_goals rw [hq] at dec
    all_goals omega
  have hp8 : p=8 := by
    have dec := Nat.mod_add_div (p+1) 10
    have hq : (p+1)/10=0 ∨ (p+1)/10=1 := by omega
    rcases hq with hq|hq
    all_goals rw [hq] at dec
    all_goals omega
  have hkP1 : kP=1 := by
    have ep : 18=17+kP := by simpa [hp8,ha18] using ea
    omega
  exact ⟨hp8,hkP1,ha18,hb9,hkB1⟩

#print axioms fifth_cell_scalar
#check "D64B_C14_FIFTH_TAIL02_SCALAR_COMPLETE"

/-- An exact conditional tail implication. Both remaining source and
target tails retain forward carry0 and reverse carry1; all complete
window equations and arbitrary finite tails are preserved. -/
theorem full_tail_heads
    (P A B C : List Nat)
    (bP : ∀ x ∈ P, x≤18) (bA : ∀ x ∈ A, x≤18)
    (bB : ∀ x ∈ B, x≤18)
    (hP : exitCarry P.reverse 0=0)
    (hA : exitCarry A.reverse 1=1)
    (hB : exitCarry B.reverse 0=1)
    (lP : exitCarry P 1=0)
    (lB : exitCarry B 0=0)
    (ha : A=aligned P 1 0)
    (hw : window A 1 1 [exitCarry A 1] [0] []=B++[5])
    (hc : C=aligned B 0 0)
    (lenPA : P.length=A.length) (lenAB : A.length=B.length) :
    ∃ X Y Z W,
      P=8::X ∧ A=18::Y ∧ B=9::Z ∧ C=9::W ∧
      (∀ x ∈ X, x≤18) ∧ (∀ x ∈ Y, x≤18) ∧ (∀ x ∈ Z, x≤18) ∧
      exitCarry X 0=0 ∧ exitCarry X.reverse 0=1 ∧
      exitCarry Z 0=0 ∧ exitCarry Z.reverse 0=1 ∧
      Y=aligned X 0 0 ∧ W=aligned Z 0 0 ∧
      window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] ∧
      X.length=Y.length ∧ Y.length=Z.length ∧ Z.length=W.length := by
  have bnon : B≠[] := by
    intro e
    simp [e,exitCarry] at hB
  have pnon : P≠[] := by
    intro e
    have eb : B.length=0 := by simp [e] at lenPA; omega
    exact bnon (List.length_eq_zero.mp eb)
  have anon : A≠[] := by
    intro e
    have eb : B.length=0 := by simp [e] at lenAB; omega
    exact bnon (List.length_eq_zero.mp eb)
  cases P with
  | nil => exact False.elim (pnon rfl)
  | cons p X =>
    cases A with
    | nil => exact False.elim (anon rfl)
    | cons a Y =>
      cases B with
      | nil => exact False.elim (bnon rfl)
      | cons b Z =>
        have bX : ∀ x ∈ X, x≤18 := fun x hx => bP x (by simp [hx])
        have bY : ∀ x ∈ Y, x≤18 := fun x hx => bA x (by simp [hx])
        have bZ : ∀ x ∈ Z, x≤18 := fun x hx => bB x (by simp [hx])
        have ba : a≤18 := bA a (by simp)
        have kp : exitCarry X.reverse 0≤1 :=
          exit_bound _ 0 (by decide) (fun x hx => bX x (List.mem_reverse.mp hx))
        have ka : exitCarry Y.reverse 1≤1 :=
          exit_bound _ 1 (by decide) (fun x hx => bY x (List.mem_reverse.mp hx))
        have kb : exitCarry Z.reverse 0≤1 :=
          exit_bound _ 0 (by decide) (fun x hx => bZ x (List.mem_reverse.mp hx))
        have ep : (p+exitCarry X.reverse 0)/10=0 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hP
        have ea : (a+exitCarry Y.reverse 1)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hA
        have eb : (b+exitCarry Z.reverse 0)/10=1 := by
          simpa only [List.reverse_cons,exit_append,exitCarry] using hB
        have sp : p+exitCarry X.reverse 0<10 :=
          Nat.lt_of_div_eq_zero (by decide) ep
        have sa : 10≤a+exitCarry Y.reverse 1 := by omega
        have sb : 10≤b+exitCarry Z.reverse 0 := by omega
        have eahead : a=(p+1)%10+p+exitCarry X.reverse 0 := by
          have eh := congrArg (fun L : List Nat => L.headD 0) ha
          simpa [aligned_cons,Nat.mod_eq_of_lt sp,Nat.add_assoc] using eh
        have ebhead : b=(a+1)%10 := by
          have eh := congrArg (fun L : List Nat => L.headD 0) hw
          simpa [window_cons] using eh.symm
        obtain ⟨rfl,kp1,rfl,rfl,kb1⟩ :=
          fifth_cell_scalar p a b
            (exitCarry X.reverse 0) (exitCarry Y.reverse 1) (exitCarry Z.reverse 0)
            ba kp ka kb sp sa sb eahead ebhead
        have eloX : exitCarry X 0=0 := by simpa [exitCarry] using lP
        have eloZ : exitCarry Z 0=0 := by simpa [exitCarry] using lB
        have hXY : Y=aligned X 0 0 := by
          have et := congrArg List.tail ha
          simpa [aligned_cons] using et
        have hCZ : C=9::aligned Z 0 0 := by
          simpa [aligned_cons,kb1] using hc
        have hwindow :
            window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] := by
          have et := congrArg List.tail hw
          have casesKA : exitCarry Y.reverse 1=0 ∨ exitCarry Y.reverse 1=1 := by omega
          rcases casesKA with he|he
          all_goals simpa [window_cons,exitCarry,he] using et
        refine ⟨X,Y,Z,aligned Z 0 0,rfl,rfl,rfl,hCZ,bX,bY,bZ,
          eloX,kp1,eloZ,kb1,hXY,rfl,hwindow,?_,?_,?_⟩
        · simpa using lenPA
        · simpa using lenAB
        · simp [NeutralRunInverse.aligned,digits_length]

#print axioms full_tail_heads
#check "D64B_C14_FIFTH_TAIL02_COMPLETE"
end N228ClosingPrefix85.C14FifthTail

namespace N228ClosingPrefix85.C14PreviousFifth
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem digit_plus_carry_eight
    (e k : Nat) (he : e≤18) (hk : k≤1)
    (h : e%10+(e+k)/10=8) :
    (e=8 ∧ (e+k)/10=0) ∨ (e=17 ∧ (e+k)/10=1) := by
  have de := Nat.mod_add_div e 10
  have qe : e/10=0 ∨ e/10=1 := by omega
  have qk : (e+k)/10=0 ∨ (e+k)/10=1 := by omega
  rcases qe with qe|qe <;> rcases qk with qk|qk
  all_goals rw [qe] at de
  all_goals rw [qk] at h
  all_goals omega

private theorem next_digit_eight_high
    (e k : Nat) (he : e≤18) (hk : k≤1)
    (hq : (e+k)/10=1) (h : (e+1)%10=8) : e=17 := by
  have de := Nat.mod_add_div (e+1) 10
  have qe : (e+1)/10=0 ∨ (e+1)/10=1 := by omega
  rcases qe with qe|qe
  all_goals rw [qe] at de
  all_goals omega

/-- The fifth closing46 target cell8 restricts the fourth/fifth
source pair to (0,8), (0,17), or (9,17). The carry of the actual
remaining source tail is retained in every branch. -/
theorem phase46_prefix15151698_fifth_sources
    (a b c d e k : Nat) (he : e≤18) (hk : k≤1)
    (ha : a=8 ∨ a=17) (hb : b=7 ∨ b=16)
    (hcases :
      (b=7 ∧ c=9 ∧ d=0) ∨
      (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+k)/10=1))))
    (h5 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+k)/10)%10=8) :
    (d=0 ∧ e=8 ∧ (e+k)/10=0) ∨
      (d=0 ∧ e=17 ∧ (e+k)/10=1) ∨
      (d=9 ∧ e=17 ∧ (e+k)/10=1) := by
  have qsmall : (e+k)/10<10 := by omega
  have qmod : ((e+k)/10)%10=(e+k)/10 := Nat.mod_eq_of_lt qsmall
  rcases hcases with ⟨rfl,rfl,rfl⟩|⟨rfl,hd⟩
  · have h : e%10+(e+k)/10=8 := by
      rcases ha with rfl|rfl
      all_goals simpa [qmod] using h5
    rcases digit_plus_carry_eight e k he hk h with ⟨he8,hq⟩|⟨he17,hq⟩
    · exact Or.inl ⟨rfl,he8,hq⟩
    · exact Or.inr (Or.inl ⟨rfl,he17,hq⟩)
  · rcases hd with rfl|⟨rfl,hq⟩
    · have h : e%10+(e+k)/10=8 := by
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        all_goals simpa [qmod] using h5
      rcases digit_plus_carry_eight e k he hk h with ⟨he8,hq⟩|⟨he17,hq⟩
      · exact Or.inl ⟨rfl,he8,hq⟩
      · exact Or.inr (Or.inl ⟨rfl,he17,hq⟩)
    · have h : (e+1)%10=8 := by
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
        all_goals simpa [hq] using h5
      exact Or.inr (Or.inr ⟨rfl,next_digit_eight_high e k he hk hq h,hq⟩)

#print axioms phase46_prefix15151698_fifth_sources
#check "D64B_C14_PREVIOUS_FIFTH01_COMPLETE"
end N228ClosingPrefix85.C14PreviousFifth

namespace N228ClosingPrefix85.C14PreviousAligned
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem low_zero_cell (x k t : Nat) (hk : k≤1)
    (hq : (x+k)/10=0)
    (he : x%10+(x+k)%10=t) :
    2*x+k=t ∧ x<10 := by
  have hs : x+k<10 := Nat.lt_of_div_eq_zero (by decide) hq
  have hx : x<10 := by omega
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hs] at he
  omega

private theorem high_one_seven (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1)
    (he : x%10+(x+k)%10=7) : x=13 ∧ k=1 := by
  have d := Nat.mod_add_div x 10
  have e := Nat.mod_add_div (x+k) 10
  have q : x/10=0 ∨ x/10=1 := by omega
  rw [hq] at e
  rcases q with q|q
  all_goals rw [q] at d
  all_goals omega

private theorem high_one_nine (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1)
    (he : (x+1)%10+(x+k)%10=9) : x=14 ∧ k=0 := by
  have d := Nat.mod_add_div (x+1) 10
  have e := Nat.mod_add_div (x+k) 10
  have q : (x+1)/10=0 ∨ (x+1)/10=1 := by omega
  rw [hq] at e
  rcases q with q|q
  all_goals rw [q] at d
  all_goals omega

private theorem high_one_not_eighteen (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1)
    (he : x%10+(x+k)%10=18) : False := by
  have d := Nat.mod_add_div x 10
  have e := Nat.mod_add_div (x+k) 10
  have q : x/10=0 ∨ x/10=1 := by omega
  rw [hq] at e
  rcases q with q|q
  all_goals rw [q] at d
  all_goals omega

private theorem high_zero_not_zero (x k : Nat)
    (hq : (x+k)/10=0)
    (he : (x+1)%10+(x+k)%10=0) : False := by
  have hs : x+k<10 := Nat.lt_of_div_eq_zero (by decide) hq
  rw [Nat.mod_eq_of_lt hs] at he
  have hx : x=0 := by omega
  have hk : k=0 := by omega
  subst x
  subst k
  simp at he

/-- Four exact aligned outputs16,8,7,18 cannot occur with initial
low carry0 and final reverse carry0. The suffix carry k remains
independent but bounded; no full-word width bound is assumed. -/
theorem aligned_no_16_8_7_18_scalar
    (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+k)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+k)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+k)/10)/10)%10=8)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+k)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+k)%10=18) : False := by
  have kd : (d+k)/10≤1 := by omega
  have kc : (c+(d+k)/10)/10≤1 := by omega
  have kb : (b+(c+(d+k)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+k)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+k)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+k)/10)/10)%10=8 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+k)/10)/10) 8 kc qb0 h1'
  have hb4 : b=4 := by omega
  have qc0 : (c+(d+k)/10)/10=0 := by omega
  subst b
  have h2' : c%10+(c+(d+k)/10)%10=7 := by simpa using h2
  have r2 := low_zero_cell c ((d+k)/10) 7 kd qc0 h2'
  have hc3 : c=3 := by omega
  have qd1 : (d+k)/10=1 := by omega
  subst c
  have h3' : d%10+(d+k)%10=18 := by simpa using h3
  exact high_one_not_eighteen d k hd hk qd1 h3'

/-- Five exact aligned outputs16,17,7,9,0 are likewise impossible.
The proof propagates the same four carries through all five cells. -/
theorem aligned_no_16_17_7_9_0_scalar
    (a b c d e k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=17)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=9)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=0) : False := by
  have ke : (e+k)/10≤1 := by omega
  have kd : (d+(e+k)/10)/10≤1 := by omega
  have kc : (c+(d+(e+k)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+k)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+k)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+k)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+k)/10)/10)/10)%10=17 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+k)/10)/10)/10) 17 kc qb0 h1'
  have hb8 : b=8 := by omega
  have qc1 : (c+(d+(e+k)/10)/10)/10=1 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+k)/10)/10)%10=7 := by simpa using h2
  obtain ⟨rfl,qd1⟩ := high_one_seven c ((d+(e+k)/10)/10) hc kd qc1 h2'
  have h3' : (d+1)%10+(d+(e+k)/10)%10=9 := by simpa using h3
  obtain ⟨rfl,qe0⟩ := high_one_nine d ((e+k)/10) hd ke qd1 h3'
  have h4' : (e+1)%10+(e+k)%10=0 := by simpa using h4
  exact high_zero_not_zero e k qe0 h4'

#print axioms aligned_no_16_8_7_18_scalar
#print axioms aligned_no_16_17_7_9_0_scalar
#check "D64B_C14_PREVIOUS_ALIGNED01_COMPLETE"
end N228ClosingPrefix85.C14PreviousAligned

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem last14_prefix_five
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d e x y z w v : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::e::A) (x::y::z::w::v::B)) :
    prefixFrame f [a,b,c,d,e] (exitCarry A.reverse f.highIn)=[x,y,z,w,v] := by
  have hp := take_window_prefix f [a,b,c,d,e] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d,e]++A)=f.targetLeft++(x::y::z::w::v::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

/-- The actual fifth target coefficient8 refines the same closing46
source. The two carry expressions refer to the same remaining tail E:
its reverse exit and the reverse exit after its actual first cell e. -/
theorem phase46_prefix15151698_sources
    (U X : List Nat)
    (h46 : Accept closing46 U (15::15::16::9::8::X)) :
    ∃ a b c d e E, bounded E ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧
      U=a::b::c::d::e::E ∧ exitCarry E.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧ (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1)))) ∧
      ((d=0 ∧ e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (d=0 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1) ∨
       (d=9 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      Accept closing46 (a::b::c::d::e::E) (15::15::16::9::8::X) ∧
      E.length=X.length := by
  obtain ⟨a,b,c,d,D,bD,ha,hb,hc,hd,hU,hDcarry,hac,hbc,hcases,
      e46,hnDX⟩ := phase46_prefix1515169_sources U (8::X) h46
  obtain ⟨e,E,rfl⟩ : ∃ e E, D=e::E := by
    cases D with
    | nil => simp at hnDX
    | cons e E => exact ⟨e,E,rfl⟩
  have he : e≤18 := bD e (by simp)
  have bE : bounded E := fun x hx => bD x (by simp [hx])
  have hk : exitCarry E.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bE x (List.mem_reverse.mp hx))
  have hcases' :
      (b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1))) := by
    simpa only [high_cons] using hcases
  have hp := last14_prefix_five closing46
    a b c d e 15 15 16 9 8 E X rfl e46
  have hp5 := congrArg (List.drop 4) hp
  have he5 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+exitCarry E.reverse 0)/10)%10=8 := by
    by_cases hq : (a+(b+(c+(d+(e+exitCarry E.reverse 0)/10)/10)/10)/10)/10=0
    all_goals simpa [prefixFrame,closing46,digits,exitCarry,hq] using hp5
  have hfifth := C14PreviousFifth.phase46_prefix15151698_fifth_sources
    a b c d e (exitCarry E.reverse 0) he hk hac hbc hcases' he5
  have hn : E.length=X.length := by
    simpa using hnDX
  exact ⟨a,b,c,d,e,E,bE,ha,hb,hc,hd,he,hU,hk,hac,hbc,hcases',hfifth,e46,hn⟩

#print axioms phase46_prefix15151698_sources

/-- The same original-Q route fixes five complete cells in phases47--50.
The actual phase46 fifth source and both of its nested carry expressions
are retained. All four full edges, terminal-tail equations, mixed residual
ports and bounded arbitrary finite tails remain in the conclusion. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_fifth_chain
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d e E X Y Z W,
      bounded E ∧
      bounded X ∧
      bounded Y ∧
      bounded Z ∧
      bounded W ∧
      a≤18 ∧
      b≤18 ∧
      c≤18 ∧
      d≤18 ∧
      e≤18 ∧
      Q ((76*k.val+198)%228)=a::b::c::d::e::E ∧
      Q ((76*k.val+199)%228)=15::15::16::9::8::X ∧
      Q ((76*k.val+200)%228)=12::12::13::9::18::Y ∧
      Q ((76*k.val+201)%228)=5::6::7::4::9::Z ∧
      Q ((76*k.val+202)%228)=11::12::14::9::9::W ∧
      S=9::18::Y ∧
      R=9::9::W ∧
      exitCarry E.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧
      (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1)))) ∧
      ((d=0 ∧ e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (d=0 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1) ∨
       (d=9 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      exitCarry (8::X).reverse 0=0 ∧
      exitCarry (18::Y).reverse 1=1 ∧
      exitCarry (9::Z).reverse 0=1 ∧
      Accept closing46 (a::b::c::d::e::E) (15::15::16::9::8::X) ∧
      Accept closing47 (15::15::16::9::8::X) (12::12::13::9::18::Y) ∧
      Accept closing48 (12::12::13::9::18::Y) (5::6::7::4::9::Z) ∧
      Accept closing49 (5::6::7::4::9::Z) (11::12::14::9::9::W) ∧
      exitCarry (8::X) 1=0 ∧
      18::Y=aligned (8::X) 1 0 ∧
      window (18::Y) 1 1 [exitCarry (18::Y) 1] [0] []=(9::Z)++[5] ∧
      exitCarry (9::Z) 0=0 ∧
      9::W=aligned (9::Z) 0 0 ∧
      exitCarry X 0=0 ∧
      exitCarry X.reverse 0=1 ∧
      exitCarry Z 0=0 ∧
      exitCarry Z.reverse 0=1 ∧
      Y=aligned X 0 0 ∧
      W=aligned Z 0 0 ∧
      window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] ∧
      E.length=X.length ∧
      X.length=Y.length ∧
      Y.length=Z.length ∧
      Z.length=W.length := by
  obtain ⟨P,A,B,C,bP,bA,bB,bC,h47word,h48full,h49word,h50full,
      hS,hR,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,
      hnPA,hnAB,hnBC⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_fourth_chain
      Q h k T R S h59 h50word h48word
  obtain ⟨X,Y,Z,W,hPX,hAY,hBZ,hCW,bX,bY,bZ,lX,hX,lZ,hZ,
      hYX,hWZ,hnewWindow,hnXY,hnYZ,hnZW⟩ :=
    C14FifthTail.full_tail_heads P A B C bP bA bB hP hA hB
      hPlo hBlo hPA hAB hBC hnPA hnAB
  have bW : bounded W := fun x hx => bC x (by simp [hCW,hx])
  have e46five : Accept closing46
      (Q ((76*k.val+198)%228)) (15::15::16::9::8::X) := by
    simpa only [hPX] using e46
  obtain ⟨a,b,c,d,e,E,bE,ha,hb,hc,hd,he,h46word,hEcarry,
      hac,hbc,hcases,hfifth,e46full,hnEX⟩ :=
    phase46_prefix15151698_sources (Q ((76*k.val+198)%228)) X e46five
  exact ⟨a,b,c,d,e,E,X,Y,Z,W,
    bE,
    bX,
    bY,
    bZ,
    bW,
    ha,
    hb,
    hc,
    hd,
    he,
    h46word,
    (by simpa only [hPX] using h47word),
    (by simpa only [hAY] using h48full),
    (by simpa only [hBZ] using h49word),
    (by simpa only [hCW] using h50full),
    (by simpa only [hAY] using hS),
    (by simpa only [hCW] using hR),
    hEcarry,
    hac,
    hbc,
    hcases,
    hfifth,
    (by simpa only [hPX] using hP),
    (by simpa only [hAY] using hA),
    (by simpa only [hBZ] using hB),
    e46full,
    (by simpa only [hPX,hAY] using e47),
    (by simpa only [hAY,hBZ] using e48),
    (by simpa only [hBZ,hCW] using e49),
    (by simpa only [hPX] using hPlo),
    (by simpa only [hPX,hAY] using hPA),
    (by simpa only [hAY,hBZ] using hAB),
    (by simpa only [hBZ] using hBlo),
    (by simpa only [hBZ,hCW] using hBC),
    lX,
    hX,
    lZ,
    hZ,
    hYX,
    hWZ,
    hnewWindow,
    hnEX,
    hnXY,
    hnYZ,
    hnZW⟩

#print axioms first228_phase59_prefix911_prefix111214_prefix121213_fifth_chain

/-- Four target cells supply the source width needed to retain the
closing45 left border16 and the following three target cells. -/
theorem phase45_no_prefix8718_with_fourth
    (U T : List Nat) (t : Nat)
    (h45 : Accept closing45 U (8::7::18::t::T)) : False := by
  obtain ⟨a,b,c,d,F,rfl⟩ :=
    last14_four_source closing45 U T 8 7 18 t (by decide) h45
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have hd : d≤18 := h45.1 d (by simp)
  have bF : bounded F := fun x hx => h45.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::F).reverse 0=0
    · exact hz
    · have hg := h45.2.1
      change (if exitCarry (a::b::c::d::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+(d+exitCarry F.reverse 0)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d] F
  have hw := h45.2.2.1
  change frameWindow closing45 ([a,b,c,d]++F)=[16]++(8::7::18::t::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c,d] (exitCarry F.reverse 0)=[16,8,7,18] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+exitCarry F.reverse 0)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+exitCarry F.reverse 0)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+exitCarry F.reverse 0)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+exitCarry F.reverse 0)%10]
        =[16,8,7,18] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact C14PreviousAligned.aligned_no_16_8_7_18_scalar
    a b c d (exitCarry F.reverse 0) ha hb hc hd hk hq
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1

private theorem last14_five_source
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (U T : List Nat) (x y z w v : Nat) (hg : Geometry f)
    (h : Accept f U (x::y::z::w::v::T)) :
    ∃ a b c d e A, U=a::b::c::d::e::A := by
  have hn := accepted_length f U (x::y::z::w::v::T) hg h
  cases U with
  | nil => simp at hn
  | cons a U =>
    cases U with
    | nil => simp at hn
    | cons b U =>
      cases U with
      | nil => simp at hn
      | cons c U =>
        cases U with
        | nil => simp at hn
        | cons d U =>
          cases U with
          | nil => simp at hn
          | cons e A => exact ⟨a,b,c,d,e,A,rfl⟩

/-- Five target cells supply the source width for the exact left border
16 and the forbidden following four cells17,7,9,0. -/
theorem phase45_no_prefix17790_with_fifth
    (U T : List Nat) (t : Nat)
    (h45 : Accept closing45 U (17::7::9::0::t::T)) : False := by
  obtain ⟨a,b,c,d,e,F,rfl⟩ :=
    last14_five_source closing45 U T 17 7 9 0 t (by decide) h45
  have ha : a≤18 := h45.1 a (by simp)
  have hb : b≤18 := h45.1 b (by simp)
  have hc : c≤18 := h45.1 c (by simp)
  have hd : d≤18 := h45.1 d (by simp)
  have he : e≤18 := h45.1 e (by simp)
  have bF : bounded F := fun x hx => h45.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::e::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::e::F).reverse 0=0
    · exact hz
    · have hg := h45.2.1
      change (if exitCarry (a::b::c::d::e::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq :
      (a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d,e] F
  have hw := h45.2.2.1
  change frameWindow closing45 ([a,b,c,d,e]++F)=[16]++(17::7::9::0::t::T)++[] at hw
  rw [hw] at hp
  have hp0 :
      prefixFrame closing45 [a,b,c,d,e] (exitCarry F.reverse 0)=[16,17,7,9,0] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+(e+exitCarry F.reverse 0)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+(e+exitCarry F.reverse 0)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+exitCarry F.reverse 0)%10]
        =[16,17,7,9,0] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact C14PreviousAligned.aligned_no_16_17_7_9_0_scalar
    a b c d e (exitCarry F.reverse 0) ha hb hc hd he hk hq
    hp1.1 hp1.2.1 hp1.2.2.1 hp1.2.2.2.1 hp1.2.2.2.2.1

private theorem last14_original_closing45
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3) :
    Accept closing45 (Q ((76*k.val+197)%228)) (Q ((76*k.val+198)%228)) := by
  let s : Nat := (76*k.val+197)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=45 := by dsimp [s]; omega
  have hr : (76*k.val+198)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing45 (Q s) (Q (s+1)) := by
    simpa only [hm,table45,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  change Accept closing45 (Q s) (Q ((76*k.val+198)%228))
  rw [hr]
  exact he

#print axioms phase45_no_prefix8718_with_fourth
#print axioms phase45_no_prefix17790_with_fifth

/-- The same original-Q fifth-cell chain excludes two actual phase46
source prefixes through its complete preceding closing45 edge. No new
width premise is imposed: the already retained five cells provide it.
All original edges, arbitrary tails and mixed carry equations remain. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_phase46_fifth_restrictions
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d e E X Y Z W,
      bounded E ∧
      bounded X ∧
      bounded Y ∧
      bounded Z ∧
      bounded W ∧
      a≤18 ∧
      b≤18 ∧
      c≤18 ∧
      d≤18 ∧
      e≤18 ∧
      Q ((76*k.val+198)%228)=a::b::c::d::e::E ∧
      Q ((76*k.val+199)%228)=15::15::16::9::8::X ∧
      Q ((76*k.val+200)%228)=12::12::13::9::18::Y ∧
      Q ((76*k.val+201)%228)=5::6::7::4::9::Z ∧
      Q ((76*k.val+202)%228)=11::12::14::9::9::W ∧
      S=9::18::Y ∧
      R=9::9::W ∧
      exitCarry E.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧
      (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1)))) ∧
      ((d=0 ∧ e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (d=0 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1) ∨
       (d=9 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      exitCarry (8::X).reverse 0=0 ∧
      exitCarry (18::Y).reverse 1=1 ∧
      exitCarry (9::Z).reverse 0=1 ∧
      Accept closing46 (a::b::c::d::e::E) (15::15::16::9::8::X) ∧
      Accept closing47 (15::15::16::9::8::X) (12::12::13::9::18::Y) ∧
      Accept closing48 (12::12::13::9::18::Y) (5::6::7::4::9::Z) ∧
      Accept closing49 (5::6::7::4::9::Z) (11::12::14::9::9::W) ∧
      exitCarry (8::X) 1=0 ∧
      18::Y=aligned (8::X) 1 0 ∧
      window (18::Y) 1 1 [exitCarry (18::Y) 1] [0] []=(9::Z)++[5] ∧
      exitCarry (9::Z) 0=0 ∧
      9::W=aligned (9::Z) 0 0 ∧
      exitCarry X 0=0 ∧
      exitCarry X.reverse 0=1 ∧
      exitCarry Z 0=0 ∧
      exitCarry Z.reverse 0=1 ∧
      Y=aligned X 0 0 ∧
      W=aligned Z 0 0 ∧
      window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] ∧
      E.length=X.length ∧
      X.length=Y.length ∧
      Y.length=Z.length ∧
      Z.length=W.length ∧
      Accept closing45 (Q ((76*k.val+197)%228)) (a::b::c::d::e::E) ∧
      ¬(a=8 ∧ b=7 ∧ c=18) ∧
      ¬(a=17 ∧ b=7 ∧ c=9 ∧ d=0) := by
  obtain ⟨a,b,c,d,e,E,X,Y,Z,W,
      bE,bX,bY,bZ,bW,ha,hb,hc,hd,he,h46word,h47word,h48full,h49word,h50full,hS,hR,hEcarry,hac,hbc,hcases,hfifth,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,lX,hX,lZ,hZ,hYX,hWZ,hnewWindow,hnEX,hnXY,hnYZ,hnZW⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_fifth_chain
      Q h k T R S h59 h50word h48word
  have e45 : Accept closing45 (Q ((76*k.val+197)%228))
      (a::b::c::d::e::E) := by
    simpa only [h46word] using last14_original_closing45 Q h k
  have hnot8718 : ¬(a=8 ∧ b=7 ∧ c=18) := by
    rintro ⟨ha8,hb7,hc18⟩
    have hb45 : Accept closing45 (Q ((76*k.val+197)%228))
        (8::7::18::d::e::E) := by
      simpa only [ha8,hb7,hc18] using e45
    exact phase45_no_prefix8718_with_fourth
      (Q ((76*k.val+197)%228)) (e::E) d hb45
  have hnot17790 : ¬(a=17 ∧ b=7 ∧ c=9 ∧ d=0) := by
    rintro ⟨ha17,hb7,hc9,hd0⟩
    have hb45 : Accept closing45 (Q ((76*k.val+197)%228))
        (17::7::9::0::e::E) := by
      simpa only [ha17,hb7,hc9,hd0] using e45
    exact phase45_no_prefix17790_with_fifth
      (Q ((76*k.val+197)%228)) E e hb45
  exact ⟨a,b,c,d,e,E,X,Y,Z,W,
    bE,
    bX,
    bY,
    bZ,
    bW,
    ha,
    hb,
    hc,
    hd,
    he,
    h46word,
    h47word,
    h48full,
    h49word,
    h50full,
    hS,
    hR,
    hEcarry,
    hac,
    hbc,
    hcases,
    hfifth,
    hP,
    hA,
    hB,
    e46,
    e47,
    e48,
    e49,
    hPlo,
    hPA,
    hAB,
    hBlo,
    hBC,
    lX,
    hX,
    lZ,
    hZ,
    hYX,
    hWZ,
    hnewWindow,
    hnEX,
    hnXY,
    hnYZ,
    hnZW,
    e45,
    hnot8718,
    hnot17790⟩

#print axioms first228_phase59_prefix911_prefix111214_prefix121213_phase46_fifth_restrictions
end N228ClosingPrefix85

/-! Additive preceding44/45 restrictions. All preceding40 declarations
remain exact. The added accepted no17-pairs import supplies the same-Q
17,16 exclusion; the checked scalar additions are copied without changing
their statements or proofs. The original-Q linkage below is uncompiled. -/

namespace N228ClosingPrefix85.C14PreviousAligned
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem input_one_cases (x k : Nat) (hx : x≤18) (hk : k≤1) :
    let q := (x+k)/10
    let y := (x+1)%10+(x+k)%10
    (q=1 →
      (y=0 → x=9 ∧ k=1) ∧
      (y=8 → x=13 ∧ k=1) ∧
      (y=17 → x=18 ∧ k=0) ∧
      (y=18 → x=18 ∧ k=1)) ∧
    (q=0 → y=17 → x=8 ∧ k=0) := by
  have hf : ∀ x : Fin 19, ∀ k : Fin 2,
      let q := (x.val+k.val)/10
      let y := (x.val+1)%10+(x.val+k.val)%10
      (q=1 →
        (y=0 → x.val=9 ∧ k.val=1) ∧
        (y=8 → x.val=13 ∧ k.val=1) ∧
        (y=17 → x.val=18 ∧ k.val=0) ∧
        (y=18 → x.val=18 ∧ k.val=1)) ∧
      (q=0 → y=17 → x.val=8 ∧ k.val=0) := by
    decide +kernel
  exact hf ⟨x,by omega⟩ ⟨k,by omega⟩

/-- The full six-cell inverse in the remaining target-head17 route.
Its source begins8,8,13,18. The last two source cells are either
9 followed by13/18, or14 followed by8, with all target correlations
and the actual remaining suffix carry retained. -/
theorem aligned_prefix1617718_six_source_cases
    (a b c d e f k u v : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=17)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f+k)/10)/10)%10=18)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f+k)/10)%10=u)
    (h5 : (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f+k)%10=v)
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) :
    a=8 ∧ b=8 ∧ c=13 ∧ d=18 ∧
      ((u=0 ∧ e=9 ∧
          ((v=8 ∧ f=13 ∧ k=1) ∨ (v=17 ∧ f=18 ∧ k=0))) ∨
       (u=9 ∧ v=17 ∧ e=14 ∧ f=8 ∧ k=0)) := by
  have kf : (f+k)/10≤1 := by omega
  have ke : (e+(f+k)/10)/10≤1 := by omega
  have kd : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have kc : (c+(d+(e+(f+k)/10)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=17 := by
    simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+(f+k)/10)/10)/10)/10) 17 kc qb0 h1'
  have hb8 : b=8 := by omega
  have qc1 : (c+(d+(e+(f+k)/10)/10)/10)/10=1 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+(f+k)/10)/10)/10)%10=7 := by simpa using h2
  obtain ⟨rfl,qd1⟩ :=
    high_one_seven c ((d+(e+(f+k)/10)/10)/10) hc kd qc1 h2'
  have h3' : (d+1)%10+(d+(e+(f+k)/10)/10)%10=18 := by simpa using h3
  obtain ⟨rfl,qe1⟩ :=
    ((input_one_cases d ((e+(f+k)/10)/10) hd ke).1 qd1).2.2.2 h3'
  have h4' : (e+1)%10+(e+(f+k)/10)%10=u := by simpa using h4
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rcases huv with ⟨rfl,hv⟩|⟨rfl,rfl⟩
  · obtain ⟨rfl,qf1⟩ := ((input_one_cases e ((f+k)/10) he kf).1 qe1).1 h4'
    have h5' : (f+1)%10+(f+k)%10=v := by simpa using h5
    rcases hv with rfl|rfl
    · obtain ⟨rfl,rfl⟩ := ((input_one_cases f k hf hk).1 qf1).2.1 h5'
      exact Or.inl ⟨rfl,rfl,Or.inl ⟨rfl,rfl,rfl⟩⟩
    · obtain ⟨rfl,rfl⟩ := ((input_one_cases f k hf hk).1 qf1).2.2.1 h5'
      exact Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,rfl,rfl⟩⟩
  · obtain ⟨rfl,qf0⟩ := high_one_nine e ((f+k)/10) he kf qe1 h4'
    have h5' : (f+1)%10+(f+k)%10=17 := by simpa using h5
    obtain ⟨rfl,rfl⟩ := (input_one_cases f k hf hk).2 qf0 h5'
    exact Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms aligned_prefix1617718_six_source_cases
#check "D64B_C14_PREVIOUS_ALIGNED02_COMPLETE"


private theorem input_zero_high_cases (x k : Nat) (hx : x≤18) (hk : k≤1)
    (hq : (x+k)/10=1) :
    (x%10+(x+k)%10=0 → x=10 ∧ k=0) ∧
    (x%10+(x+k)%10=9 → (x=9 ∨ x=14) ∧ k=1) ∧
    (x%10+(x+k)%10=17 → x=18 ∧ k=1) := by
  have hf : ∀ x : Fin 19, ∀ k : Fin 2,
      (x.val+k.val)/10=1 →
      (x.val%10+(x.val+k.val)%10=0 → x.val=10 ∧ k.val=0) ∧
      (x.val%10+(x.val+k.val)%10=9 → (x.val=9 ∨ x.val=14) ∧ k.val=1) ∧
      (x.val%10+(x.val+k.val)%10=17 → x.val=18 ∧ k.val=1) := by decide +kernel
  exact hf ⟨x,by omega⟩ ⟨k,by omega⟩ hq

/-- The exact five-cell inverse of16,8,7,9,0 has only two
source forms. The source with fourth cell14 can be compared to
the preceding shifted bound, retaining the same suffix carry. -/
theorem aligned_prefix168790_five_source_cases
    (a b c d e k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+k)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+k)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+k)/10)/10)/10)%10=8)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+k)/10)/10)%10=7)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10=9)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+k)%10=0) :
    a=8 ∧ b=4 ∧ c=3 ∧
      ((d=9 ∧ e=10 ∧ k=0) ∨ (d=14 ∧ e=9 ∧ k=1)) := by
  have ke : (e+k)/10≤1 := by omega
  have kd : (d+(e+k)/10)/10≤1 := by omega
  have kc : (c+(d+(e+k)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+k)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+k)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+k)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+k)/10)/10)/10)%10=8 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+k)/10)/10)/10) 8 kc qb0 h1'
  have hb4 : b=4 := by omega
  have qc0 : (c+(d+(e+k)/10)/10)/10=0 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+k)/10)/10)%10=7 := by simpa using h2
  have r2 := low_zero_cell c ((d+(e+k)/10)/10) 7 kd qc0 h2'
  have hc3 : c=3 := by omega
  have qd1 : (d+(e+k)/10)/10=1 := by omega
  subst c
  have h3' : d%10+(d+(e+k)/10)%10=9 := by simpa using h3
  obtain ⟨dd,qe1⟩ := (input_zero_high_cases d ((e+k)/10) hd ke qd1).2.1 h3'
  refine ⟨rfl,rfl,rfl,?_⟩
  rcases dd with rfl|rfl
  · have h4' : e%10+(e+k)%10=0 := by simpa using h4
    obtain ⟨rfl,rfl⟩ := (input_zero_high_cases e k he hk qe1).1 h4'
    exact Or.inl ⟨rfl,rfl,rfl⟩
  · have h4' : (e+1)%10+(e+k)%10=0 := by simpa using h4
    obtain ⟨rfl,rfl⟩ := ((input_one_cases e k he hk).1 qe1).1 h4'
    exact Or.inr ⟨rfl,rfl,rfl⟩

#print axioms aligned_prefix168790_five_source_cases
#check "D64B_C14_PREVIOUS_ALIGNED03_COMPLETE"


/-- Exact six-cell source alternatives for aligned16,8,16,18,u,v.
The fifth source is0, or is4 followed by18, so the complete
preceding shifted edge can rule out both alternatives. -/
theorem aligned_prefix1681618_six_source_cases
    (a b c d e f k u v : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18)
    (he : e≤18) (hf : f≤18) (hk : k≤1)
    (hq : (a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)/10=0)
    (h0 : a%10+(a+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10)%10=16)
    (h1 : (b+a/10)%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=8)
    (h2 : (c+(b+a/10)/10)%10+(c+(d+(e+(f+k)/10)/10)/10)%10=16)
    (h3 : (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f+k)/10)/10)%10=18)
    (h4 : (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f+k)/10)%10=u)
    (h5 : (f+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f+k)%10=v)
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) :
    a=8 ∧ b=4 ∧ c=8 ∧ d=9 ∧
      ((u=0 ∧ e=0 ∧
         ((v=8 ∧ f=4 ∧ k=0) ∨ (v=17 ∧ f=8 ∧ k=1))) ∨
       (u=9 ∧ v=17 ∧ e=4 ∧ f=18 ∧ k=1)) := by
  have kf : (f+k)/10≤1 := by omega
  have ke : (e+(f+k)/10)/10≤1 := by omega
  have kd : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  have kc : (c+(d+(e+(f+k)/10)/10)/10)/10≤1 := by omega
  have kb : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10≤1 := by omega
  have r0 := low_zero_cell a ((b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10) 16 kb hq h0
  have ha8 : a=8 := by omega
  have qb0 : (b+(c+(d+(e+(f+k)/10)/10)/10)/10)/10=0 := by omega
  subst a
  have h1' : b%10+(b+(c+(d+(e+(f+k)/10)/10)/10)/10)%10=8 := by simpa using h1
  have r1 := low_zero_cell b ((c+(d+(e+(f+k)/10)/10)/10)/10) 8 kc qb0 h1'
  have hb4 : b=4 := by omega
  have qc0 : (c+(d+(e+(f+k)/10)/10)/10)/10=0 := by omega
  subst b
  have h2' : c%10+(c+(d+(e+(f+k)/10)/10)/10)%10=16 := by simpa using h2
  have r2 := low_zero_cell c ((d+(e+(f+k)/10)/10)/10) 16 kd qc0 h2'
  have hc8 : c=8 := by omega
  have qd0 : (d+(e+(f+k)/10)/10)/10=0 := by omega
  subst c
  have h3' : d%10+(d+(e+(f+k)/10)/10)%10=18 := by simpa using h3
  have r3 := low_zero_cell d ((e+(f+k)/10)/10) 18 ke qd0 h3'
  have hd9 : d=9 := by omega
  have qe0 : (e+(f+k)/10)/10=0 := by omega
  subst d
  have h4' : e%10+(e+(f+k)/10)%10=u := by simpa using h4
  have r4 := low_zero_cell e ((f+k)/10) u kf qe0 h4'
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rcases huv with ⟨rfl,hv⟩|⟨rfl,rfl⟩
  · have he0 : e=0 := by omega
    have qf0 : (f+k)/10=0 := by omega
    subst e
    have h5' : f%10+(f+k)%10=v := by simpa using h5
    have r5 := low_zero_cell f k v hk qf0 h5'
    rcases hv with rfl|rfl
    · have ff : f=4 ∧ k=0 := by omega
      exact Or.inl ⟨rfl,rfl,Or.inl ⟨rfl,ff.1,ff.2⟩⟩
    · have ff : f=8 ∧ k=1 := by omega
      exact Or.inl ⟨rfl,rfl,Or.inr ⟨rfl,ff.1,ff.2⟩⟩
  · have he4 : e=4 := by omega
    have qf1 : (f+k)/10=1 := by omega
    subst e
    have h5' : f%10+(f+k)%10=17 := by simpa using h5
    obtain ⟨rfl,rfl⟩ := (input_zero_high_cases f k hf hk qf1).2.2 h5'
    exact Or.inr ⟨rfl,rfl,rfl,rfl,rfl⟩

#print axioms aligned_prefix1681618_six_source_cases
#check "D64B_C14_PREVIOUS_ALIGNED04_COMPLETE"

end N228ClosingPrefix85.C14PreviousAligned

namespace N228ClosingPrefix85.C14EarlierShifted
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem head88 (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+k)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=8) :
    (a=3 ∨ a=12) ∧ (b=5 ∨ b=14) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+4+(a.val+(b.val+k.val)/10)/10=8 →
      (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=8 →
      (a.val=3 ∨ a.val=12) ∧ (b.val=5 ∨ b.val=14) := by
    decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem third_small (c k : Nat) (hc : c≤18) (hk : k≤1)
    (h : c%10+(5+(c+k)/10)%10=13) : c=8 ∨ c=17 := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      c.val%10+(5+(c.val+k.val)/10)%10=13 →
      c.val=8 ∨ c.val=17 := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩ h

private theorem third_large (c k : Nat) (hc : c≤18) (hk : k≤1)
    (h : (c+1)%10+(14+(c+k)/10)%10=13) : c=8 ∨ c=17 := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      (c.val+1)%10+(14+(c.val+k.val)/10)%10=13 →
      c.val=8 ∨ c.val=17 := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩ h

/-- The first three actual shifted outputs8,8,13 constrain
the same three source cells, leaving the actual suffix carry free. -/
theorem phase44_prefix8813_source_heads
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+k)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=8)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=13) :
    (a=3 ∨ a=12) ∧ (b=5 ∨ b=14) ∧ (c=8 ∨ c=17) := by
  have kk : (c+k)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head88 a b ((c+k)/10) ha hb kk h0 h1
  refine ⟨aa,bb,?_⟩
  rcases bb with rfl|rfl
  · apply third_small c k hc hk
    rcases aa with rfl|rfl
    all_goals simpa using h2
  · apply third_large c k hc hk
    rcases aa with rfl|rfl
    all_goals simpa using h2

/-- After shifted outputs8,8,13,18, the next output is at most9.
If that output is9, the following output is also at most9.
Both inequalities use the same intermediate carry exits. -/
theorem phase44_prefix881318_next_bounds
    (a b c d e f k j z : Nat)
    (ha : a=3 ∨ a=12) (hb : b=5 ∨ b=14) (hc : c=8 ∨ c=17)
    (hd : d≤18) (he : e≤18) (hf : f≤18) (hk : k≤1)
    (h3 :
      (d+(c+(b+(a+1)/10)/10)/10)%10+
        (c+(d+(e+(f+k)/10)/10)/10)%10=18)
    (h4 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+(f+k)/10)/10)%10=j)
    (h5 :
      (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+
        (e+(f+k)/10)%10=z) :
    j≤9 ∧ (j=9 → z≤9) := by
  have rf : (f+k)/10≤1 := by omega
  have re : (e+(f+k)/10)/10≤1 := by omega
  have rd : (d+(e+(f+k)/10)/10)/10≤1 := by omega
  rcases hc with rfl|rfl
  · have h3' : d%10+(8+(d+(e+(f+k)/10)/10)/10)%10=18 := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa using h3
    have rdCases : (d+(e+(f+k)/10)/10)/10=0 ∨
        (d+(e+(f+k)/10)/10)/10=1 := by omega
    have hsum : d%10+8+(d+(e+(f+k)/10)/10)/10=18 := by
      rcases rdCases with hh|hh
      all_goals simpa [hh,Nat.add_assoc] using h3'
    have dm : d%10<10 := Nat.mod_lt _ (by decide)
    have rd1 : (d+(e+(f+k)/10)/10)/10=1 := by omega
    have d9 : d=9 := by
      have dec := Nat.mod_add_div d 10
      have q : d/10=0 ∨ d/10=1 := by omega
      rcases q with q|q
      all_goals rw [q] at dec
      all_goals omega
    subst d
    have re1 : (e+(f+k)/10)/10=1 := by omega
    have h4' : e%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa [re1] using h4
    have em : e%10<10 := Nat.mod_lt _ (by decide)
    refine ⟨by omega,?_⟩
    intro hj9
    have e9 : e=9 := by
      have dec := Nat.mod_add_div e 10
      have q : e/10=0 ∨ e/10=1 := by omega
      rcases q with q|q
      all_goals rw [q] at dec
      all_goals omega
    subst e
    have rf1 : (f+k)/10=1 := by omega
    have h5' : f%10=z := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa [rf1] using h5
    have fm : f%10<10 := Nat.mod_lt _ (by decide)
    omega
  · have h3' : (d+1)%10+(17+(d+(e+(f+k)/10)/10)/10)%10=18 := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
      all_goals simpa using h3
    have dm : (d+1)%10<10 := Nat.mod_lt _ (by decide)
    have rdCases : (d+(e+(f+k)/10)/10)/10=0 ∨
        (d+(e+(f+k)/10)/10)/10=1 := by omega
    rcases rdCases with hh|hh
    all_goals simp only [hh] at h3'
    all_goals omega

#print axioms phase44_prefix8813_source_heads
#print axioms phase44_prefix881318_next_bounds
#check "D64B_C14_EARLIER_SHIFTED01_COMPLETE"

private theorem head84 (a b k : Nat) (ha : a≤18) (hb : b≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+k)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+k)/10)%10=4) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) := by
  have hf : ∀ a b : Fin 19, ∀ k : Fin 2,
      (a.val+1)%10+4+(a.val+(b.val+k.val)/10)/10=8 →
      (b.val+(a.val+1)/10)%10+(a.val+(b.val+k.val)/10)%10=4 →
      (a.val=3 ∨ a.val=12) ∧ (b.val=1 ∨ b.val=10) := by decide +kernel
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨k,by omega⟩ h0 h1

private theorem third84_cases (c k : Nat) (hc : c≤18) (hk : k≤1) :
    let q := (c+k)/10
    (c%10+(1+q)%10=8 → c=7 ∨ c=16) ∧
    ((c+1)%10+(10+q)%10=8 → c=7 ∨ c=16) ∧
    (c%10+(1+q)%10=3 → c=2 ∨ c=11) ∧
    ((c+1)%10+(10+q)%10=3 → c=2 ∨ c=11) := by
  have hf : ∀ c : Fin 19, ∀ k : Fin 2,
      let q := (c.val+k.val)/10
      (c.val%10+(1+q)%10=8 → c.val=7 ∨ c.val=16) ∧
      ((c.val+1)%10+(10+q)%10=8 → c.val=7 ∨ c.val=16) ∧
      (c.val%10+(1+q)%10=3 → c.val=2 ∨ c.val=11) ∧
      ((c.val+1)%10+(10+q)%10=3 → c.val=2 ∨ c.val=11) := by decide +kernel
  exact hf ⟨c,by omega⟩ ⟨k,by omega⟩

private theorem follow9_cases (d k : Nat) (hd : d≤18) (hk : k≤1) :
    (d%10+(7+(d+k)/10)%10=9 → d=2 ∨ d=11) ∧
    ((d+1)%10+(16+(d+k)/10)%10=9 → d=2 ∨ d=11) := by
  have hf : ∀ d : Fin 19, ∀ k : Fin 2,
      (d.val%10+(7+(d.val+k.val)/10)%10=9 → d.val=2 ∨ d.val=11) ∧
      ((d.val+1)%10+(16+(d.val+k.val)/10)%10=9 → d.val=2 ∨ d.val=11) := by decide +kernel
  exact hf ⟨d,by omega⟩ ⟨k,by omega⟩

private theorem follow4_cases (e k : Nat) (he : e≤18) (hk : k≤1) :
    (e%10+(2+(e+k)/10)%10=4 → e=2 ∨ e=11) ∧
    ((e+1)%10+(11+(e+k)/10)%10=4 → e=2 ∨ e=11) := by
  have hf : ∀ e : Fin 19, ∀ k : Fin 2,
      (e.val%10+(2+(e.val+k.val)/10)%10=4 → e.val=2 ∨ e.val=11) ∧
      ((e.val+1)%10+(11+(e.val+k.val)/10)%10=4 → e.val=2 ∨ e.val=11) := by decide +kernel
  exact hf ⟨e,by omega⟩ ⟨k,by omega⟩

/-- Exact source heads for the competing shifted prefix8,4,8,9. -/
theorem phase44_prefix8489_source_heads
    (a b c d k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hd : d≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+(d+k)/10)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+(d+k)/10)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+(d+k)/10)/10)%10=8)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=9) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧
      (c=7 ∨ c=16) ∧ (d=2 ∨ d=11) := by
  have kd : (d+k)/10≤1 := by omega
  have kc : (c+(d+k)/10)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head84 a b ((c+(d+k)/10)/10) ha hb kc h0 h1
  have cc : c=7 ∨ c=16 := by
    rcases bb with rfl|rfl
    · apply (third84_cases c ((d+k)/10) hc kd).1
      rcases aa with rfl|rfl
      all_goals simpa using h2
    · apply (third84_cases c ((d+k)/10) hc kd).2.1
      rcases aa with rfl|rfl
      all_goals simpa using h2
  refine ⟨aa,bb,cc,?_⟩
  rcases cc with rfl|rfl
  · apply (follow9_cases d k hd hk).1
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
    all_goals simpa using h3
  · apply (follow9_cases d k hd hk).2
    rcases aa with rfl|rfl <;> rcases bb with rfl|rfl
    all_goals simpa using h3

/-- After shifted prefix8,4,8,9 the next output is positive.
When it is4, the following output is at most12. -/
theorem phase44_prefix8489_next_bounds
    (a b c d e f k j z : Nat)
    (ha : a=3 ∨ a=12) (hb : b=1 ∨ b=10)
    (hc : c=7 ∨ c=16) (hd : d=2 ∨ d=11)
    (he : e≤18) (hf : f≤18) (hk : k≤1)
    (h4 :
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+
        (d+(e+(f+k)/10)/10)%10=j)
    (h5 :
      (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+
        (e+(f+k)/10)%10=z) :
    1≤j ∧ (j=4 → z≤12) := by
  have rf : (f+k)/10≤1 := by omega
  have re : (e+(f+k)/10)/10≤1 := by omega
  have rfCases : (f+k)/10=0 ∨ (f+k)/10=1 := by omega
  have reCases : (e+(f+k)/10)/10=0 ∨ (e+(f+k)/10)/10=1 := by omega
  have z_of_e : (e=2 ∨ e=11) → z≤12 := by
    intro ee
    have hm : (f+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10<10 :=
      Nat.mod_lt _ (by decide)
    have hh : (e+(f+k)/10)%10≤3 := by
      rcases ee with rfl|rfl <;> rcases rfCases with h|h
      all_goals simp [h]
    omega
  rcases hd with rfl|rfl
  · have h4' : e%10+(2+(e+(f+k)/10)/10)%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
      all_goals simpa using h4
    have hh : 1≤(2+(e+(f+k)/10)/10)%10 := by
      rcases reCases with h|h
      all_goals simp [h]
    refine ⟨by omega,?_⟩
    intro hj
    apply z_of_e
    apply (follow4_cases e ((f+k)/10) he rf).1
    simpa [hj] using h4'
  · have h4' : (e+1)%10+(11+(e+(f+k)/10)/10)%10=j := by
      rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> rcases hc with rfl|rfl
      all_goals simpa using h4
    have hh : 1≤(11+(e+(f+k)/10)/10)%10 := by
      rcases reCases with h|h
      all_goals simp [h]
    refine ⟨by omega,?_⟩
    intro hj
    apply z_of_e
    apply (follow4_cases e ((f+k)/10) he rf).2
    simpa [hj] using h4'

/-- The other possible shifted prefix8,4,3 has third source2 or11. -/
theorem phase44_prefix843_source_heads
    (a b c k : Nat) (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1)
    (h0 : (a+1)%10+4+(a+(b+(c+k)/10)/10)/10=8)
    (h1 : (b+(a+1)/10)%10+(a+(b+(c+k)/10)/10)%10=4)
    (h2 : (c+(b+(a+1)/10)/10)%10+(b+(c+k)/10)%10=3) :
    (a=3 ∨ a=12) ∧ (b=1 ∨ b=10) ∧ (c=2 ∨ c=11) := by
  have kk : (c+k)/10≤1 := by omega
  obtain ⟨aa,bb⟩ := head84 a b ((c+k)/10) ha hb kk h0 h1
  refine ⟨aa,bb,?_⟩
  rcases bb with rfl|rfl
  · apply (third84_cases c k hc hk).2.2.1
    rcases aa with rfl|rfl
    all_goals simpa using h2
  · apply (third84_cases c k hc hk).2.2.2
    rcases aa with rfl|rfl
    all_goals simpa using h2

/-- Such a third source bounds the fourth output by12. -/
theorem phase44_prefix843_fourth_upper
    (a b c d k j : Nat)
    (hc : c=2 ∨ c=11) (hd : d≤18) (hk : k≤1)
    (h3 : (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+k)/10)%10=j) :
    j≤12 := by
  have q : (d+k)/10=0 ∨ (d+k)/10=1 := by omega
  have hm : (d+(c+(b+(a+1)/10)/10)/10)%10<10 := Nat.mod_lt _ (by decide)
  have hh : (c+(d+k)/10)%10≤3 := by
    rcases hc with rfl|rfl <;> rcases q with h|h
    all_goals simp [h]
  omega

#print axioms phase44_prefix8489_source_heads
#print axioms phase44_prefix8489_next_bounds
#print axioms phase44_prefix843_source_heads
#print axioms phase44_prefix843_fourth_upper
#check "D64B_C14_EARLIER_SHIFTED02_COMPLETE"

end N228ClosingPrefix85.C14EarlierShifted

namespace N228ClosingPrefix85
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

private theorem last14_six_source
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (U T : List Nat) (x y z u v w : Nat) (hg : Geometry f)
    (h : Accept f U (x::y::z::u::v::w::T)) :
    ∃ a b c d e f0 F, U=a::b::c::d::e::f0::F := by
  have hn := accepted_length f U (x::y::z::u::v::w::T) hg h
  cases U with
  | nil => simp at hn
  | cons a U =>
    cases U with
    | nil => simp at hn
    | cons b U =>
      cases U with
      | nil => simp at hn
      | cons c U =>
        cases U with
        | nil => simp at hn
        | cons d U =>
          cases U with
          | nil => simp at hn
          | cons e U =>
            cases U with
            | nil => simp at hn
            | cons f0 F => exact ⟨a,b,c,d,e,f0,F,rfl⟩

private theorem last14_prefix_six
    (f : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame)
    (a b c d e f0 x y z u v w : Nat) (A B : List Nat) (ht : f.targetLeft=[])
    (h : Accept f (a::b::c::d::e::f0::A) (x::y::z::u::v::w::B)) :
    prefixFrame f [a,b,c,d,e,f0] (exitCarry A.reverse f.highIn)=[x,y,z,u,v,w] := by
  have hp := take_window_prefix f [a,b,c,d,e,f0] A
  have hw := h.2.2.1
  change frameWindow f ([a,b,c,d,e,f0]++A)=f.targetLeft++(x::y::z::u::v::w::B)++f.targetRight at hw
  rw [hw] at hp
  simpa [ht] using hp.symm

private theorem last14_phase45_six_data
    (U T : List Nat) (x y z u v w : Nat)
    (h : Accept closing45 U (x::y::z::u::v::w::T)) :
    ∃ a b c d e f0 F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧ f0≤18 ∧
      U=a::b::c::d::e::f0::F ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)%10=16 ∧
      (b+a/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)%10=x ∧
      (c+(b+a/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)%10=y ∧
      (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)%10=z ∧
      (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 0)/10)%10=u ∧
      (f0+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f0+exitCarry F.reverse 0)%10=v := by
  obtain ⟨a,b,c,d,e,f0,F,rfl⟩ :=
    last14_six_source closing45 U T x y z u v w (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have he : e≤18 := h.1 e (by simp)
  have hf0 : f0≤18 := h.1 f0 (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::e::f0::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::e::f0::F).reverse 0=0
    · exact hz
    · have hg := h.2.1
      change (if exitCarry (a::b::c::d::e::f0::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d,e,f0] F
  have hw := h.2.2.1
  change frameWindow closing45 ([a,b,c,d,e,f0]++F)=[16]++(x::y::z::u::v::w::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c,d,e,f0] (exitCarry F.reverse 0)=[16,x,y,z,u,v] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 0)/10)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 0)/10)%10,
       (f0+(e+(d+(c+(b+a/10)/10)/10)/10)/10)%10+(f0+exitCarry F.reverse 0)%10]=[16,x,y,z,u,v] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,e,f0,F,bF,ha,hb,hc,hd,he,hf0,rfl,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1,hp1.2.2.2.2.1,hp1.2.2.2.2.2.1⟩

private theorem last14_phase45_five_data
    (U T : List Nat) (x y z u v : Nat)
    (h : Accept closing45 U (x::y::z::u::v::T)) :
    ∃ a b c d e F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧
      U=a::b::c::d::e::F ∧ exitCarry F.reverse 0≤1 ∧
      (a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)/10=0 ∧
      a%10+(a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)%10=16 ∧
      (b+a/10)%10+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)%10=x ∧
      (c+(b+a/10)/10)%10+(c+(d+(e+exitCarry F.reverse 0)/10)/10)%10=y ∧
      (d+(c+(b+a/10)/10)/10)%10+(d+(e+exitCarry F.reverse 0)/10)%10=z ∧
      (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+exitCarry F.reverse 0)%10=u := by
  obtain ⟨a,b,c,d,e,F,rfl⟩ :=
    last14_five_source closing45 U T x y z u v (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have he : e≤18 := h.1 e (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 0≤1 :=
    exit_bound _ 0 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have hhi : exitCarry (a::b::c::d::e::F).reverse 0=0 := by
    by_cases hz : exitCarry (a::b::c::d::e::F).reverse 0=0
    · exact hz
    · have hg := h.2.1
      change (if exitCarry (a::b::c::d::e::F).reverse 0=0 then true else false)=true at hg
      rw [if_neg hz] at hg
      cases hg
  have hq : (a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)/10=0 := by
    simpa only [high_cons] using hhi
  have hp := take_window_prefix closing45 [a,b,c,d,e] F
  have hw := h.2.2.1
  change frameWindow closing45 ([a,b,c,d,e]++F)=[16]++(x::y::z::u::v::T)++[] at hw
  rw [hw] at hp
  have hp0 : prefixFrame closing45 [a,b,c,d,e] (exitCarry F.reverse 0)=[16,x,y,z,u] := by
    simpa [closing45] using hp.symm
  have hp1 :
      [a%10+(a+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)/10)%10,
       (b+a/10)%10+(b+(c+(d+(e+exitCarry F.reverse 0)/10)/10)/10)%10,
       (c+(b+a/10)/10)%10+(c+(d+(e+exitCarry F.reverse 0)/10)/10)%10,
       (d+(c+(b+a/10)/10)/10)%10+(d+(e+exitCarry F.reverse 0)/10)%10,
       (e+(d+(c+(b+a/10)/10)/10)/10)%10+(e+exitCarry F.reverse 0)%10]=[16,x,y,z,u] := by
    simpa [prefixFrame,closing45,digits,exitCarry] using hp0
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,e,F,bF,ha,hb,hc,hd,he,rfl,hk,hq,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1,hp1.2.2.2.2.1⟩

private theorem last14_phase44_six_data
    (U T : List Nat) (x y z u v w : Nat)
    (h : Accept closing44 U (x::y::z::u::v::w::T)) :
    ∃ a b c d e f0 F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧ e≤18 ∧ f0≤18 ∧
      U=a::b::c::d::e::f0::F ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+4+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10=x ∧
      (b+(a+1)/10)%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)%10=y ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)%10=z ∧
      (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)%10=u ∧
      (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)%10=v ∧
      (f0+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 1)/10)%10=w := by
  obtain ⟨a,b,c,d,e,f0,F,rfl⟩ :=
    last14_six_source closing44 U T x y z u v w (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have he : e≤18 := h.1 e (by simp)
  have hf0 : f0≤18 := h.1 f0 (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have q5 : (f0+exitCarry F.reverse 1)/10≤1 := by omega
  have q4 : (e+(f0+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have q3 : (d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have q2 : (c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10≤1 := by omega
  have q1 : (b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10≤1 := by omega
  have q0 : (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10=0 ∨ (a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_six closing44
    a b c d e f0 x y z u v w F T rfl h
  have hp1 :
      [(a+1)%10+4+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)/10)%10,
       (e+(d+(c+(b+(a+1)/10)/10)/10)/10)%10+(d+(e+(f0+exitCarry F.reverse 1)/10)/10)%10,
       (f0+(e+(d+(c+(b+(a+1)/10)/10)/10)/10)/10)%10+(e+(f0+exitCarry F.reverse 1)/10)%10]=[x,y,z,u,v,w] := by
    rcases q0 with q0|q0
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,q0,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,e,f0,F,bF,ha,hb,hc,hd,he,hf0,rfl,hk,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1,hp1.2.2.2.2.1,hp1.2.2.2.2.2.1⟩

private theorem last14_phase44_four_data
    (U T : List Nat) (x y z u : Nat)
    (h : Accept closing44 U (x::y::z::u::T)) :
    ∃ a b c d F, bounded F ∧
      a≤18 ∧ b≤18 ∧ c≤18 ∧ d≤18 ∧
      U=a::b::c::d::F ∧ exitCarry F.reverse 1≤1 ∧
      (a+1)%10+4+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=x ∧
      (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)%10=y ∧
      (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry F.reverse 1)/10)/10)%10=z ∧
      (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry F.reverse 1)/10)%10=u := by
  obtain ⟨a,b,c,d,F,rfl⟩ :=
    last14_four_source closing44 U T x y z u (by decide) h
  have ha : a≤18 := h.1 a (by simp)
  have hb : b≤18 := h.1 b (by simp)
  have hc : c≤18 := h.1 c (by simp)
  have hd : d≤18 := h.1 d (by simp)
  have bF : bounded F := fun x hx => h.1 x (by simp [hx])
  have hk : exitCarry F.reverse 1≤1 :=
    exit_bound _ 1 (by decide) (fun x hx => bF x (List.mem_reverse.mp hx))
  have q3 : (d+exitCarry F.reverse 1)/10≤1 := by omega
  have q2 : (c+(d+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have q1 : (b+(c+(d+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have q0 : (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=0 ∨ (a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10=1 := by omega
  have hp := last14_prefix_four closing44
    a b c d x y z u F T rfl h
  have hp1 :
      [(a+1)%10+4+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)/10,
       (b+(a+1)/10)%10+(a+(b+(c+(d+exitCarry F.reverse 1)/10)/10)/10)%10,
       (c+(b+(a+1)/10)/10)%10+(b+(c+(d+exitCarry F.reverse 1)/10)/10)%10,
       (d+(c+(b+(a+1)/10)/10)/10)%10+(c+(d+exitCarry F.reverse 1)/10)%10]=[x,y,z,u] := by
    rcases q0 with q0|q0
    all_goals simpa [prefixFrame,closing44,digits,exitCarry,q0,Nat.add_assoc] using hp
  simp only [List.cons.injEq] at hp1
  exact ⟨a,b,c,d,F,bF,ha,hb,hc,hd,rfl,hk,hp1.1,hp1.2.1,hp1.2.2.1,hp1.2.2.2.1⟩


/-- A complete closing44 edge retains the fifth/sixth output bounds
for the actual prefix8,8,13,18 and its same bounded source tail. -/
theorem phase44_prefix881318_next_bounds
    (U T : List Nat) (j z : Nat)
    (h44 : Accept closing44 U (8::8::13::18::j::z::T)) :
    j≤9 ∧ (j=9 → z≤9) := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,rfl,hk,
      h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase44_six_data U T 8 8 13 18 j z h44
  have qf : (f+exitCarry F.reverse 1)/10≤1 := by omega
  have qe : (e+(f+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have qd : (d+(e+(f+exitCarry F.reverse 1)/10)/10)/10≤1 := by omega
  have hh := C14EarlierShifted.phase44_prefix8813_source_heads
    a b c ((d+(e+(f+exitCarry F.reverse 1)/10)/10)/10)
    ha hb hc qd h0 h1 h2
  exact C14EarlierShifted.phase44_prefix881318_next_bounds
    a b c d e f (exitCarry F.reverse 1) j z
    hh.1 hh.2.1 hh.2.2 hd he hf hk h3 h4 h5

/-- The same complete closing44 prefix8,4,8,9 has a positive fifth
coefficient; if that coefficient is4, its sixth is at most12. -/
theorem phase44_prefix8489_next_bounds
    (U T : List Nat) (j z : Nat)
    (h44 : Accept closing44 U (8::4::8::9::j::z::T)) :
    1≤j ∧ (j=4 → z≤12) := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,rfl,hk,
      h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase44_six_data U T 8 4 8 9 j z h44
  have qf : (f+exitCarry F.reverse 1)/10≤1 := by omega
  have qe : (e+(f+exitCarry F.reverse 1)/10)/10≤1 := by omega
  have hh := C14EarlierShifted.phase44_prefix8489_source_heads
    a b c d ((e+(f+exitCarry F.reverse 1)/10)/10)
    ha hb hc hd qe h0 h1 h2 h3
  exact C14EarlierShifted.phase44_prefix8489_next_bounds
    a b c d e f (exitCarry F.reverse 1) j z
    hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 he hf hk h4 h5

/-- A complete closing44 output beginning8,4,3 has fourth at most12.
The actual fourth source cell and its residual carry are retained. -/
theorem phase44_prefix843_fourth_upper
    (U T : List Nat) (j : Nat)
    (h44 : Accept closing44 U (8::4::3::j::T)) : j≤12 := by
  obtain ⟨a,b,c,d,F,bF,ha,hb,hc,hd,rfl,hk,h0,h1,h2,h3⟩ :=
    last14_phase44_four_data U T 8 4 3 j h44
  have qd : (d+exitCarry F.reverse 1)/10≤1 := by omega
  have hh := C14EarlierShifted.phase44_prefix843_source_heads
    a b c ((d+exitCarry F.reverse 1)/10) ha hb hc qd h0 h1 h2
  exact C14EarlierShifted.phase44_prefix843_fourth_upper
    a b c d (exitCarry F.reverse 1) j hh.2.2 hd hk h3

#print axioms phase44_prefix881318_next_bounds
#print axioms phase44_prefix8489_next_bounds
#print axioms phase44_prefix843_fourth_upper

/-- The checked six-cell aligned inverse and the same preceding
closing44 edge exclude17,7,18 with each retained fourth/fifth pair.
The explicit sixth target cell supplies the necessary source width. -/
theorem phases44_45_no_prefix17718_fifth
    (U V T : List Nat) (u v w : Nat)
    (h44 : Accept closing44 U V)
    (h45 : Accept closing45 V (17::7::18::u::v::w::T))
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) : False := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,hV,hk,
      hq,h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase45_six_data V T 17 7 18 u v w h45
  obtain ⟨rfl,rfl,rfl,rfl,hcases⟩ :=
    C14PreviousAligned.aligned_prefix1617718_six_source_cases
      a b c d e f (exitCarry F.reverse 0) u v
      ha hb hc hd he hf hk hq h0 h1 h2 h3 h4 h5 huv
  have e44 : Accept closing44 U (8::8::13::18::e::f::F) := by
    simpa only [hV] using h44
  have hbnd := phase44_prefix881318_next_bounds U F e f e44
  rcases hcases with ⟨hu,he9,hvs⟩|⟨hu,hv,he14,hf8,hk0⟩
  · have hfle : f≤9 := hbnd.2 he9
    rcases hvs with ⟨hv8,hf13,hk1⟩|⟨hv17,hf18,hk0⟩
    · have hbad : 13≤9 := by simpa only [hf13] using hfle
      exact (by decide : ¬(13≤9)) hbad
    · have hbad : 18≤9 := by simpa only [hf18] using hfle
      exact (by decide : ¬(18≤9)) hbad
  · have hbad : 14≤9 := by simpa only [he14] using hbnd.1
    exact (by decide : ¬(14≤9)) hbad

/-- The alternative8,16,18 is incompatible with its same actual
preceding closing44 edge for all retained fourth/fifth pairs. -/
theorem phases44_45_no_prefix81618_fifth
    (U V T : List Nat) (u v w : Nat)
    (h44 : Accept closing44 U V)
    (h45 : Accept closing45 V (8::16::18::u::v::w::T))
    (huv : (u=0 ∧ (v=8 ∨ v=17)) ∨ (u=9 ∧ v=17)) : False := by
  obtain ⟨a,b,c,d,e,f,F,bF,ha,hb,hc,hd,he,hf,hV,hk,
      hq,h0,h1,h2,h3,h4,h5⟩ :=
    last14_phase45_six_data V T 8 16 18 u v w h45
  obtain ⟨rfl,rfl,rfl,rfl,hcases⟩ :=
    C14PreviousAligned.aligned_prefix1681618_six_source_cases
      a b c d e f (exitCarry F.reverse 0) u v
      ha hb hc hd he hf hk hq h0 h1 h2 h3 h4 h5 huv
  have e44 : Accept closing44 U (8::4::8::9::e::f::F) := by
    simpa only [hV] using h44
  have hbnd := phase44_prefix8489_next_bounds U F e f e44
  rcases hcases with ⟨hu,he0,hvs⟩|⟨hu,hv,he4,hf18,hk1⟩
  · have hbad : 1≤0 := by simpa only [he0] using hbnd.1
    exact (by decide : ¬(1≤0)) hbad
  · have hfle : f≤12 := hbnd.2 he4
    have hbad : 18≤12 := by simpa only [hf18] using hfle
    exact (by decide : ¬(18≤12)) hbad

/-- The surviving8,7,9,0 route has the actual preceding source
8,4,3,9,10, with reverse exit0 on the same arbitrary suffix. -/
theorem phases44_45_prefix8790_source
    (U V E : List Nat) (v : Nat)
    (h44 : Accept closing44 U V)
    (h45 : Accept closing45 V (8::7::9::0::v::E)) :
    ∃ F, bounded F ∧ V=8::4::3::9::10::F ∧
      exitCarry F.reverse 0=0 ∧
      Accept closing45 (8::4::3::9::10::F) (8::7::9::0::v::E) ∧
      F.length=E.length := by
  obtain ⟨a,b,c,d,e,F,bF,ha,hb,hc,hd,he,hV,hk,hq,h0,h1,h2,h3,h4⟩ :=
    last14_phase45_five_data V E 8 7 9 0 v h45
  obtain ⟨rfl,rfl,rfl,hcases⟩ :=
    C14PreviousAligned.aligned_prefix168790_five_source_cases
      a b c d e (exitCarry F.reverse 0)
      ha hb hc hd he hk hq h0 h1 h2 h3 h4
  have e44 : Accept closing44 U (8::4::3::d::e::F) := by
    simpa only [hV] using h44
  have hbnd := phase44_prefix843_fourth_upper U (e::F) d e44
  rcases hcases with ⟨hd9,he10,hk0⟩|⟨hd14,he9,hk1⟩
  · have hVfull : V=8::4::3::9::10::F := by
      simpa only [hd9,he10] using hV
    have e45 : Accept closing45
        (8::4::3::9::10::F) (8::7::9::0::v::E) := by
      simpa only [hVfull] using h45
    have hn := accepted_length closing45
      (8::4::3::9::10::F) (8::7::9::0::v::E) (by decide) e45
    have hFE : F.length=E.length := by simpa using hn.symm
    exact ⟨F,bF,hVfull,hk0,e45,hFE⟩
  · have hbad : 14≤12 := by simpa only [hd14] using hbnd
    exact False.elim ((by decide : ¬(14≤12)) hbad)

private theorem last14_original_closing44
    (Q : Nat → List Nat) (h : N228Construction.First228 Q) (k : Fin 3) :
    Accept closing44 (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) := by
  let s : Nat := (76*k.val+196)%228
  have hk : k.val<3 := k.isLt
  have hs : s<228 := Nat.mod_lt _ (by decide)
  have hs1 : s+1<228 := by dsimp [s]; omega
  have hm : s%76=44 := by dsimp [s]; omega
  have hr : (76*k.val+197)%228=s+1 := by dsimp [s]; omega
  have hl := (literal_first228_iff_original Q).mpr h
  have he : Accept closing44 (Q s) (Q (s+1)) := by
    simpa only [hm,table44,Nat.mod_eq_of_lt hs,Nat.mod_eq_of_lt hs1]
      using hl s hs
  change Accept closing44 (Q s) (Q ((76*k.val+197)%228))
  rw [hr]
  exact he

#print axioms phases44_45_no_prefix17718_fifth
#print axioms phases44_45_no_prefix81618_fifth
#print axioms phases44_45_prefix8790_source

/-- The same original-Q c14 route has actual phase46 source8,7,9,0,e
with e8 or17 and its correlated reverse carry. Its actual phase45 source
is8,4,3,9,10 with reverse exit0 on the retained arbitrary suffix.
Every earlier fifth-chain conclusion is retained, including all later
whole words, five preceding edges, residual windows and independent Fin3.
The accepted original-Q no17,16 theorem is used with this same Q and k. -/
theorem first228_phase59_prefix911_prefix111214_prefix121213_phase45_fifth_source
    (Q : Nat → List Nat) (h : N228Construction.First228 Q)
    (k : Fin 3) (T R S : List Nat)
    (h59 : Q ((76*k.val+211)%228)=9::11::T)
    (h50word : Q ((76*k.val+202)%228)=11::12::14::R)
    (h48word : Q ((76*k.val+200)%228)=12::12::13::S) :
    ∃ a b c d e E X Y Z W F,
      bounded E ∧
      bounded X ∧
      bounded Y ∧
      bounded Z ∧
      bounded W ∧
      a≤18 ∧
      b≤18 ∧
      c≤18 ∧
      d≤18 ∧
      e≤18 ∧
      Q ((76*k.val+198)%228)=a::b::c::d::e::E ∧
      Q ((76*k.val+199)%228)=15::15::16::9::8::X ∧
      Q ((76*k.val+200)%228)=12::12::13::9::18::Y ∧
      Q ((76*k.val+201)%228)=5::6::7::4::9::Z ∧
      Q ((76*k.val+202)%228)=11::12::14::9::9::W ∧
      S=9::18::Y ∧
      R=9::9::W ∧
      exitCarry E.reverse 0≤1 ∧
      (a=8 ∨ a=17) ∧
      (b=7 ∨ b=16) ∧
      ((b=7 ∧ c=9 ∧ d=0) ∨
        (c=18 ∧ (d=0 ∨ (d=9 ∧ (e+exitCarry E.reverse 0)/10=1)))) ∧
      ((d=0 ∧ e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (d=0 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1) ∨
       (d=9 ∧ e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      exitCarry (8::X).reverse 0=0 ∧
      exitCarry (18::Y).reverse 1=1 ∧
      exitCarry (9::Z).reverse 0=1 ∧
      Accept closing46 (a::b::c::d::e::E) (15::15::16::9::8::X) ∧
      Accept closing47 (15::15::16::9::8::X) (12::12::13::9::18::Y) ∧
      Accept closing48 (12::12::13::9::18::Y) (5::6::7::4::9::Z) ∧
      Accept closing49 (5::6::7::4::9::Z) (11::12::14::9::9::W) ∧
      exitCarry (8::X) 1=0 ∧
      18::Y=aligned (8::X) 1 0 ∧
      window (18::Y) 1 1 [exitCarry (18::Y) 1] [0] []=(9::Z)++[5] ∧
      exitCarry (9::Z) 0=0 ∧
      9::W=aligned (9::Z) 0 0 ∧
      exitCarry X 0=0 ∧
      exitCarry X.reverse 0=1 ∧
      exitCarry Z 0=0 ∧
      exitCarry Z.reverse 0=1 ∧
      Y=aligned X 0 0 ∧
      W=aligned Z 0 0 ∧
      window Y 1 1 [exitCarry Y 1] [8+exitCarry Y.reverse 1] []=Z++[5] ∧
      E.length=X.length ∧
      X.length=Y.length ∧
      Y.length=Z.length ∧
      Z.length=W.length ∧
      Accept closing45 (Q ((76*k.val+197)%228)) (a::b::c::d::e::E) ∧
      ¬(a=8 ∧ b=7 ∧ c=18) ∧
      ¬(a=17 ∧ b=7 ∧ c=9 ∧ d=0) ∧
      a=8 ∧
      b=7 ∧
      c=9 ∧
      d=0 ∧
      ((e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
       (e=17 ∧ (e+exitCarry E.reverse 0)/10=1)) ∧
      bounded F ∧
      Q ((76*k.val+197)%228)=8::4::3::9::10::F ∧
      Q ((76*k.val+198)%228)=8::7::9::0::e::E ∧
      exitCarry F.reverse 0=0 ∧
      Accept closing44 (Q ((76*k.val+196)%228)) (8::4::3::9::10::F) ∧
      Accept closing45 (8::4::3::9::10::F) (8::7::9::0::e::E) ∧
      F.length=E.length ∧
      E≠[] ∧
      F≠[] ∧
      X≠[] := by
  obtain ⟨a,b,c,d,e,E,X,Y,Z,W,
      bE,bX,bY,bZ,bW,ha,hb,hc,hd,he,h46word,h47word,h48full,h49word,h50full,hS,hR,hEcarry,hac,hbc,hcases,hfifth,hP,hA,hB,e46,e47,e48,e49,hPlo,hPA,hAB,hBlo,hBC,lX,hX,lZ,hZ,hYX,hWZ,hnewWindow,hnEX,hnXY,hnYZ,hnZW,e45,hnot8718,hnot17790⟩ :=
    first228_phase59_prefix911_prefix111214_prefix121213_phase46_fifth_restrictions
      Q h k T R S h59 h50word h48word
  have e44 := last14_original_closing44 Q h k
  have hXne : X≠[] := by
    intro hx
    simp [hx,exitCarry] at hX
  have hEne : E≠[] := by
    intro he0
    have hxlen : X.length=0 := by simpa [he0] using hnEX.symm
    exact hXne (List.length_eq_zero.mp hxlen)
  obtain ⟨t,Et,hEt⟩ : ∃ t Et, E=t::Et := by
    cases E with
    | nil => exact False.elim (hEne rfl)
    | cons t Et => exact ⟨t,Et,rfl⟩
  have hdve : (d=0 ∧ (e=8 ∨ e=17)) ∨ (d=9 ∧ e=17) := by
    rcases hfifth with ⟨hd0,he8,hq0⟩|⟨hd0,he17,hq1⟩|⟨hd9,he17,hq1⟩
    · exact Or.inl ⟨hd0,Or.inl he8⟩
    · exact Or.inl ⟨hd0,Or.inr he17⟩
    · exact Or.inr ⟨hd9,he17⟩
  have ha8 : a=8 := by
    rcases hac with ha8|ha17
    · exact ha8
    · rcases hbc with hb7|hb16
      · rcases hcases with ⟨hb7',hc9,hd0⟩|⟨hc18,hds⟩
        · exact False.elim (hnot17790 ⟨ha17,hb7,hc9,hd0⟩)
        · have e45bad : Accept closing45 (Q ((76*k.val+197)%228))
              (17::7::18::d::e::t::Et) := by
            simpa only [ha17,hb7,hc18,hEt] using e45
          exact False.elim (phases44_45_no_prefix17718_fifth
            (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) Et
            d e t e44 e45bad hdve)
      · have hbadword : Q ((76*k.val+198)%228)=17::16::c::d::e::E := by
          simpa only [ha17,hb16] using h46word
        exact False.elim (first228_phase46_no_prefix17_twelve_or_sixteen
          Q h k (d::e::E) 16 c hbadword (Or.inr rfl))
  have hb7 : b=7 := by
    rcases hbc with hb7|hb16
    · exact hb7
    · rcases hcases with ⟨hb7,hc9,hd0⟩|⟨hc18,hds⟩
      · exact hb7
      · have e45bad : Accept closing45 (Q ((76*k.val+197)%228))
            (8::16::18::d::e::t::Et) := by
          simpa only [ha8,hb16,hc18,hEt] using e45
        exact False.elim (phases44_45_no_prefix81618_fifth
          (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) Et
          d e t e44 e45bad hdve)
  have hcd : c=9 ∧ d=0 := by
    rcases hcases with ⟨hb7',hc9,hd0⟩|⟨hc18,hds⟩
    · exact ⟨hc9,hd0⟩
    · exact False.elim (hnot8718 ⟨ha8,hb7,hc18⟩)
  obtain ⟨hc9,hd0⟩ := hcd
  have hecarry :
      (e=8 ∧ (e+exitCarry E.reverse 0)/10=0) ∨
      (e=17 ∧ (e+exitCarry E.reverse 0)/10=1) := by
    rcases hfifth with ⟨hd0',he8,hq0⟩|⟨hd0',he17,hq1⟩|⟨hd9,he17,hq1⟩
    · exact Or.inl ⟨he8,hq0⟩
    · exact Or.inr ⟨he17,hq1⟩
    · exact Or.inr ⟨he17,hq1⟩
  have e45fixed : Accept closing45 (Q ((76*k.val+197)%228))
      (8::7::9::0::e::E) := by
    simpa only [ha8,hb7,hc9,hd0] using e45
  obtain ⟨F,bF,h45word,hFcarry,e45full,hnFE⟩ :=
    phases44_45_prefix8790_source
      (Q ((76*k.val+196)%228)) (Q ((76*k.val+197)%228)) E e e44 e45fixed
  have h46fixed : Q ((76*k.val+198)%228)=8::7::9::0::e::E := by
    simpa only [ha8,hb7,hc9,hd0] using h46word
  have e44full : Accept closing44
      (Q ((76*k.val+196)%228)) (8::4::3::9::10::F) := by
    simpa only [h45word] using e44
  have hFne : F≠[] := by
    intro hf0
    have helen : E.length=0 := by simpa [hf0] using hnFE.symm
    exact hEne (List.length_eq_zero.mp helen)
  exact ⟨a,b,c,d,e,E,X,Y,Z,W,F,
    bE,
    bX,
    bY,
    bZ,
    bW,
    ha,
    hb,
    hc,
    hd,
    he,
    h46word,
    h47word,
    h48full,
    h49word,
    h50full,
    hS,
    hR,
    hEcarry,
    hac,
    hbc,
    hcases,
    hfifth,
    hP,
    hA,
    hB,
    e46,
    e47,
    e48,
    e49,
    hPlo,
    hPA,
    hAB,
    hBlo,
    hBC,
    lX,
    hX,
    lZ,
    hZ,
    hYX,
    hWZ,
    hnewWindow,
    hnEX,
    hnXY,
    hnYZ,
    hnZW,
    e45,
    hnot8718,
    hnot17790,
    ha8,
    hb7,
    hc9,
    hd0,
    hecarry,
    bF,
    h45word,
    h46fixed,
    hFcarry,
    e44full,
    e45full,
    hnFE,
    hEne,
    hFne,
    hXne⟩

#print axioms first228_phase59_prefix911_prefix111214_prefix121213_phase45_fifth_source
end N228ClosingPrefix85
