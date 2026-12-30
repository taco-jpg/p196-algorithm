import P196.ThreeLapSeamCycles.ClosingRootPrefixes.Prefix8_7.Scalars
import P196.ThreeLapSeamCycles.ClosingRootPrefixes.ClosingPair.Core

namespace N228ClosingPrefix87
open N152CarrySeparation NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N228ClosingPrefix
open N228ClosingPrefix844.Finite
set_option Elab.async false
set_option maxHeartbeats 1000000

private theorem three_formula (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,d] k =
      [a%10+(5+(a+(b+(d+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(d+k)/10)/10)%10,
       (d+(b+a/10)/10)%10+(b+(d+k)/10)%10] := by
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  have h3 : (a+(b+(d+k)/10)/10)/10≤1 := by omega
  have ht : (a+(b+(d+k)/10)/10)/10=0 ∨ (a+(b+(d+k)/10)/10)/10=1 := by omega
  rcases ht with hz | hz <;> simp [prefixFrame,closingEven,digits,exitCarry,hz]

theorem prefix643_preimage (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (hp : prefixFrame closingEven [a,b,d] k = [6,4,3]) :
    d=0 ∨ (d=9 ∧ k=1) := by
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  rw [three_formula a b d k ha hb hd hk] at hp
  simp only [List.cons.injEq] at hp
  have haa : a=1 ∨ a=10 := head_checked ⟨a,by omega⟩ ⟨(b+(d+k)/10)/10,by omega⟩ hp.1
  rcases haa with rfl | rfl
  · have hbb : b=3 ∨ b=12 := second_checked ⟨0,by decide⟩ ⟨b,by omega⟩
      ⟨(d+k)/10,by omega⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact Finite.third_three_checked ⟨0,by decide⟩ ⟨0,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
    · exact Finite.third_three_checked ⟨0,by decide⟩ ⟨1,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
  · have hbb : b=3 ∨ b=12 := second_checked ⟨1,by decide⟩ ⟨b,by omega⟩
      ⟨(d+k)/10,by omega⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact Finite.third_three_checked ⟨1,by decide⟩ ⟨0,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
    · exact Finite.third_three_checked ⟨1,by decide⟩ ⟨1,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1

theorem phase74_prefix643_structure (P T : List Nat)
    (h : Accept closingEven P (6::4::3::T)) :
    ∃ a b d A, P=a::b::d::A ∧ (d=0 ∨ (d=9 ∧ exitCarry A.reverse 1=1)) := by
  have hlen := accepted_length closingEven P (6::4::3::T) (by decide) h
  cases P with
  | nil => simp at hlen
  | cons a P =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp at hlen
      | cons d A =>
        have ha := h.1 a (by simp)
        have hb := h.1 b (by simp)
        have hd := h.1 d (by simp)
        have hk : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
          (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp := take_window_prefix closingEven [a,b,d] A
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,d]++A) = []++(6::4::3::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) = [6,4,3] := by
          simpa [closingEven] using hp.symm
        exact ⟨a,b,d,A,rfl,prefix643_preimage a b d _ ha hb hd hk hp'⟩

private theorem last4_formula (a b d e k : Nat) :
    (prefixFrame closingEven [a,b,d,e] k).getLastD 0 =
      (e+(d+(b+a/10)/10)/10)%10+(d+(e+k)/10)%10 := by
  by_cases hg : (a+(b+(d+(e+k)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

private theorem last5_formula (a b d e f k : Nat) :
    (prefixFrame closingEven [a,b,d,e,f] k).getLastD 0 =
      (f+(e+(d+(b+a/10)/10)/10)/10)%10+(e+(f+k)/10)%10 := by
  by_cases hg : (a+(b+(d+(e+(f+k)/10)/10)/10)/10)/10=0
  all_goals simp [prefixFrame,closingEven,digits,exitCarry,hg]

theorem phase74_prefix643_fourth_le_ten (P T : List Nat) (z : Nat)
    (h : Accept closingEven P (6::4::3::z::T)) : z≤10 := by
  obtain ⟨a,b,d,A,rfl,hd⟩ := phase74_prefix643_structure P (z::T) h
  have hlen := accepted_length closingEven (a::b::d::A) (6::4::3::z::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons e E =>
    have ha := h.1 a (by simp)
    have hb := h.1 b (by simp)
    have he := h.1 e (by simp)
    have hk : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
    have hl : (b+a/10)/10≤1 := by omega
    have hp := take_window_prefix closingEven [a,b,d,e] E
    have hw := h.2.2.1
    change frameWindow closingEven ([a,b,d,e]++E) = []++(6::4::3::z::T)++[2] at hw
    rw [hw] at hp
    have hp' : prefixFrame closingEven [a,b,d,e] (exitCarry E.reverse 1) = [6,4,3,z] := by
      simpa [closingEven] using hp.symm
    have hz := congrArg (fun L : List Nat => L.getLastD 0) hp'
    dsimp only at hz
    rw [last4_formula] at hz
    simp only [List.getLastD_cons,List.getLastD_nil] at hz
    rcases hd with hd | ⟨hd,hk'⟩
    · subst d
      have hh : (e+exitCarry E.reverse 1)/10≤1 := by omega
      have hl0 : ((b+a/10)/10)/10=0 := by omega
      have hm : (e+exitCarry E.reverse 1)/10<10 := by omega
      simp only [Nat.zero_add,hl0,Nat.add_zero,Nat.mod_eq_of_lt hm] at hz
      omega
    · subst d
      rw [high_cons] at hk'
      omega

theorem phase74_prefix643_ten_next_le_nine (P T : List Nat) (z : Nat)
    (h : Accept closingEven P (6::4::3::10::z::T)) : z≤9 := by
  obtain ⟨a,b,d,A,rfl,hd⟩ := phase74_prefix643_structure P (10::z::T) h
  have hlen := accepted_length closingEven (a::b::d::A) (6::4::3::10::z::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons e E =>
    have ha := h.1 a (by simp)
    have hb := h.1 b (by simp)
    have he := h.1 e (by simp)
    have hk : exitCarry E.reverse 1≤1 := exit_bound E.reverse 1 (by decide)
      (fun x hx => h.1 x (by simp [List.mem_reverse.mp hx]))
    have hl : (b+a/10)/10≤1 := by omega
    have hp := take_window_prefix closingEven [a,b,d,e] E
    have hw := h.2.2.1
    change frameWindow closingEven ([a,b,d,e]++E) = []++(6::4::3::10::z::T)++[2] at hw
    rw [hw] at hp
    have hp' : prefixFrame closingEven [a,b,d,e] (exitCarry E.reverse 1) = [6,4,3,10] := by
      simpa [closingEven] using hp.symm
    have hten := congrArg (fun L : List Nat => L.getLastD 0) hp'
    dsimp only at hten
    rw [last4_formula] at hten
    simp only [List.getLastD_cons,List.getLastD_nil] at hten
    have hd0 : d=0 := by
      rcases hd with hd | ⟨hd,hk'⟩
      · exact hd
      · subst d
        rw [high_cons] at hk'
        omega
    subst d
    have hl0 : ((b+a/10)/10)/10=0 := by omega
    have hm : (e+exitCarry E.reverse 1)/10<10 := by omega
    simp only [Nat.zero_add,hl0,Nat.add_zero,Nat.mod_eq_of_lt hm] at hten
    have hq : (e+exitCarry E.reverse 1)/10≤1 := by omega
    have hemod : e%10=9 := by omega
    have he9 : e=9 := by omega
    have hE : exitCarry E.reverse 1=1 := by omega
    subst e
    cases E with
    | nil => simp at hlen
    | cons f F =>
      rw [high_cons] at hE
      have hp5 := take_window_prefix closingEven [a,b,0,9,f] F
      have hw5 := h.2.2.1
      change frameWindow closingEven ([a,b,0,9,f]++F) = []++(6::4::3::10::z::T)++[2] at hw5
      rw [hw5] at hp5
      have hp5' : prefixFrame closingEven [a,b,0,9,f] (exitCarry F.reverse 1) = [6,4,3,10,z] := by
        simpa [closingEven] using hp5.symm
      have hz := congrArg (fun L : List Nat => L.getLastD 0) hp5'
      dsimp only at hz
      rw [last5_formula] at hz
      simp only [List.getLastD_cons,List.getLastD_nil] at hz
      omega

theorem phase75_prefix87_structure (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::7::T)) :
    ∃ C, Z=6::4::3::C ∧ bounded C ∧ exitCarry C.reverse 0=1 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::7::T) h75
  cases A with
  | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons a A =>
    have ba := b a (by simp)
    have bA : bounded A := fun z hz => b z (by simp [hz])
    have hA := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using bA)
    rw [high_cons] at g
    rw [aligned_cons] at w
    simp only [List.cons_append,List.cons.injEq] at w
    have ha : a=4 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst a
    have wt : 7::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using w.2
    cases A with
    | nil => simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
    | cons c C =>
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      have hc : c=3 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      refine ⟨C,rfl,bC,hgC,?_⟩
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2

theorem phase75_prefix87_tail_length (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::7::T)) : 2≤T.length := by
  obtain ⟨C,_,_,hc,ht⟩ := phase75_prefix87_structure Z T h75
  cases C with
  | nil => simp [exitCarry] at hc
  | cons d D =>
    have hlen := congrArg List.length ht
    simp [NeutralRunInverse.aligned,digits_length] at hlen
    omega

/-- The actual two incoming frames restrict the next two returned coefficients
after8,7 to exactly the necessary37-member family used by the opening proof. -/
theorem literal_closing_prefix87_quartet (P Z T : List Nat) (z w : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (8::7::z::w::T)) :
    (z=0 ∧ 1≤w ∧ w≤18) ∨ (z=1 ∧ w=0) ∨ (z=9 ∧ w≤17) := by
  obtain ⟨C,rfl,b,hg,wt⟩ := phase75_prefix87_structure Z (z::w::T) h75
  cases C with
  | nil => simp [exitCarry] at hg
  | cons d D =>
    have bd := b d (by simp)
    have bD : bounded D := fun x hx => b x (by simp [hx])
    have hD := exit_bound D.reverse 0 (by decide) (by simpa [bounded] using bD)
    have hd := phase74_prefix643_fourth_le_ten P D d h74
    rw [high_cons] at hg
    rw [aligned_cons] at wt
    simp only [List.cons_append,List.cons.injEq] at wt
    have hdcase : d=9 ∨ d=10 := by omega
    rcases hdcase with rfl | rfl
    · have hD1 : exitCarry D.reverse 0=1 := by omega
      have hz : z=9 := by omega
      cases D with
      | nil => simp [exitCarry] at hD1
      | cons e E =>
        have be := bD e (by simp)
        have bE : bounded E := fun x hx => bD x (by simp [hx])
        have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
        rw [high_cons] at hD1
        have wd : w::T=NeutralRunInverse.aligned (e::E) 0 0++[4+exitCarry (e::E) 0] := by
          simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
        rw [aligned_cons] at wd
        simp only [List.cons_append,List.cons.injEq] at wd
        exact Or.inr (Or.inr ⟨hz,by omega⟩)
    · have hz : z=exitCarry D.reverse 0 := by omega
      cases D with
      | nil =>
        have hz0 : z=0 := by simpa [exitCarry] using hz
        have hw : w=5 := by
          have hh := congrArg (fun L : List Nat => L.head?) wt.2
          simpa [NeutralRunInverse.aligned,digits,exitCarry] using hh
        exact Or.inl ⟨hz0,by omega,by omega⟩
      | cons e E =>
        have he := phase74_prefix643_ten_next_le_nine P E e h74
        have bE : bounded E := fun x hx => bD x (by simp [hx])
        have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
        rw [high_cons] at hz
        have wd : w::T=NeutralRunInverse.aligned (e::E) 1 0++[4+exitCarry (e::E) 1] := by
          simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2
        rw [aligned_cons] at wd
        simp only [List.cons_append,List.cons.injEq] at wd
        have hc : (e+exitCarry E.reverse 0)/10=0 ∨ (e+exitCarry E.reverse 0)/10=1 := by omega
        rcases hc with hc | hc
        · exact Or.inl ⟨by omega,by omega,by omega⟩
        · exact Or.inr (Or.inl ⟨by omega,by omega⟩)

#print axioms phase74_prefix643_fourth_le_ten
#print axioms phase74_prefix643_ten_next_le_nine
#print axioms phase75_prefix87_tail_length
#print axioms literal_closing_prefix87_quartet
end N228ClosingPrefix87
