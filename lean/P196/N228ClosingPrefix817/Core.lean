import P196.N228ClosingPrefix817.Scalars
import P196.N228ClosingPrefix.Core

namespace N228ClosingPrefix817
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

theorem prefix648_preimage (a b d k : Nat)
    (ha : a≤18) (hb : b≤18) (hd : d≤18) (hk : k≤1)
    (hp : prefixFrame closingEven [a,b,d] k = [6,4,8]) :
    d=5 ∨ d=14 := by
  have h1 : (d+k)/10≤1 := by omega
  have h2 : (b+(d+k)/10)/10≤1 := by omega
  rw [three_formula a b d k ha hb hd hk] at hp
  simp only [List.cons.injEq] at hp
  have haa : a=1 ∨ a=10 := head_checked ⟨a,by omega⟩ ⟨(b+(d+k)/10)/10,by omega⟩ hp.1
  rcases haa with rfl | rfl
  · have hbb : b=3 ∨ b=12 := second_checked ⟨0,by decide⟩ ⟨b,by omega⟩
      ⟨(d+k)/10,by omega⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact Finite.third_eight_checked ⟨0,by decide⟩ ⟨0,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
    · exact Finite.third_eight_checked ⟨0,by decide⟩ ⟨1,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
  · have hbb : b=3 ∨ b=12 := second_checked ⟨1,by decide⟩ ⟨b,by omega⟩
      ⟨(d+k)/10,by omega⟩ hp.2.1
    rcases hbb with rfl | rfl
    · exact Finite.third_eight_checked ⟨1,by decide⟩ ⟨0,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1
    · exact Finite.third_eight_checked ⟨1,by decide⟩ ⟨1,by decide⟩
        ⟨d,by omega⟩ ⟨k,by omega⟩ hp.2.2.1

theorem phase74_prefix648_structure (P T : List Nat)
    (h : Accept closingEven P (6::4::8::T)) :
    ∃ a b d A, P=a::b::d::A ∧ (d=5 ∨ d=14) := by
  have hlen := accepted_length closingEven P (6::4::8::T) (by decide) h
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
        change frameWindow closingEven ([a,b,d]++A) = []++(6::4::8::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) = [6,4,8] := by
          simpa [closingEven] using hp.symm
        exact ⟨a,b,d,A,rfl,prefix648_preimage a b d _ ha hb hd hk hp'⟩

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

private theorem d_index (d : Nat) (h : d=5 ∨ d=14) :
    ∃ s : Fin 2, Finite.D s=d := by
  rcases h with rfl | rfl
  · exact ⟨⟨0,by decide⟩,rfl⟩
  · exact ⟨⟨1,by decide⟩,rfl⟩

theorem phase74_prefix648_fourth_le_fifteen (P T : List Nat) (z : Nat)
    (h : Accept closingEven P (6::4::8::z::T)) : z≤15 := by
  obtain ⟨a,b,d,A,rfl,hd⟩ := phase74_prefix648_structure P (z::T) h
  have hlen := accepted_length closingEven (a::b::d::A) (6::4::8::z::T) (by decide) h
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
    change frameWindow closingEven ([a,b,d,e]++E) = []++(6::4::8::z::T)++[2] at hw
    rw [hw] at hp
    have hp' : prefixFrame closingEven [a,b,d,e] (exitCarry E.reverse 1) = [6,4,8,z] := by
      simpa [closingEven] using hp.symm
    have hz := congrArg (fun L : List Nat => L.getLastD 0) hp'
    dsimp only at hz
    rw [last4_formula] at hz
    simp only [List.getLastD_cons,List.getLastD_nil] at hz
    change Finite.X d e ((b+a/10)/10) (exitCarry E.reverse 1)=z at hz
    obtain ⟨s,hs⟩ := d_index d hd
    have hh := Finite.fourth_bound_checked s ⟨(b+a/10)/10,by omega⟩
      ⟨e,by omega⟩ ⟨exitCarry E.reverse 1,by omega⟩
    simpa only [hs,hz] using hh

theorem phase74_prefix648_following (P T : List Nat) (x y : Nat)
    (h : Accept closingEven P (6::4::8::x::y::T)) :
    (x=15 → y≤9) ∧ (10≤x → x≤14 → x≤y+6 ∧ y≤x+5) := by
  obtain ⟨a,b,d,A,rfl,hd⟩ := phase74_prefix648_structure P (x::y::T) h
  have hlen := accepted_length closingEven (a::b::d::A) (6::4::8::x::y::T) (by decide) h
  cases A with
  | nil => simp at hlen
  | cons e E =>
    cases E with
    | nil => simp at hlen
    | cons f F =>
      have ha := h.1 a (by simp)
      have hb := h.1 b (by simp)
      have he := h.1 e (by simp)
      have hf := h.1 f (by simp)
      have hk : exitCarry F.reverse 1≤1 := exit_bound F.reverse 1 (by decide)
        (fun v hv => h.1 v (by simp [List.mem_reverse.mp hv]))
      have hl : (b+a/10)/10≤1 := by omega
      have hp4 := take_window_prefix closingEven [a,b,d,e] (f::F)
      have hw4 := h.2.2.1
      change frameWindow closingEven ([a,b,d,e]++(f::F)) = []++(6::4::8::x::y::T)++[2] at hw4
      rw [hw4] at hp4
      have hp4' : prefixFrame closingEven [a,b,d,e] (exitCarry (f::F).reverse 1) = [6,4,8,x] := by
        simpa [closingEven] using hp4.symm
      have hx := congrArg (fun L : List Nat => L.getLastD 0) hp4'
      dsimp only at hx
      rw [last4_formula] at hx
      simp only [List.getLastD_cons,List.getLastD_nil,high_cons] at hx
      change Finite.X d e ((b+a/10)/10) ((f+exitCarry F.reverse 1)/10)=x at hx
      have hp5 := take_window_prefix closingEven [a,b,d,e,f] F
      have hw5 := h.2.2.1
      change frameWindow closingEven ([a,b,d,e,f]++F) = []++(6::4::8::x::y::T)++[2] at hw5
      rw [hw5] at hp5
      have hp5' : prefixFrame closingEven [a,b,d,e,f] (exitCarry F.reverse 1) = [6,4,8,x,y] := by
        simpa [closingEven] using hp5.symm
      have hy := congrArg (fun L : List Nat => L.getLastD 0) hp5'
      dsimp only at hy
      rw [last5_formula] at hy
      simp only [List.getLastD_cons,List.getLastD_nil] at hy
      change Finite.Y d e f ((b+a/10)/10) (exitCarry F.reverse 1)=y at hy
      obtain ⟨s,hs⟩ := d_index d hd
      have hh := Finite.fourth_next_checked s ⟨(b+a/10)/10,by omega⟩
        ⟨e,by omega⟩ ⟨f,by omega⟩ ⟨exitCarry F.reverse 1,by omega⟩
      dsimp only at hh
      simpa only [hs,hx,hy] using hh


theorem phase75_prefix817_structure (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::17::T)) :
    ∃ C, Z=6::4::8::C ∧ bounded C ∧ exitCarry C.reverse 0=1 ∧
      T=NeutralRunInverse.aligned C 0 0++[4+exitCarry C 0] := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::17::T) h75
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
    have wt : 17::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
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
      have hc : c=8 := by omega
      have hgC : exitCarry C.reverse 0=1 := by omega
      subst c
      refine ⟨C,rfl,bC,hgC,?_⟩
      simpa only [exitCarry,Nat.reduceAdd,Nat.reduceDiv] using wt.2

theorem phase75_prefix817_tail_length (Z T : List Nat)
    (h75 : Accept closingOdd Z (8::17::T)) : 2≤T.length := by
  obtain ⟨C,_,_,hc,ht⟩ := phase75_prefix817_structure Z T h75
  cases C with
  | nil => simp [exitCarry] at hc
  | cons d D =>
    have hlen := congrArg List.length ht
    simp [NeutralRunInverse.aligned,digits_length] at hlen
    omega

/-- The actual incoming frames constrain every returned817 quartet, including
the exact-width-four boundary case, to the141-row opening certificate. -/
theorem literal_closing_prefix817_quartet (P Z T : List Nat) (z w : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (8::17::z::w::T)) : Finite.Allowed z w := by
  obtain ⟨C,rfl,b,hg,wt⟩ := phase75_prefix817_structure Z (z::w::T) h75
  cases C with
  | nil => simp [exitCarry] at hg
  | cons d D =>
    have bd := b d (by simp)
    have bD : bounded D := fun x hx => b x (by simp [hx])
    have hd := phase74_prefix648_fourth_le_fifteen P D d h74
    rw [high_cons] at hg
    rw [aligned_cons] at wt
    simp only [List.cons_append,List.cons.injEq] at wt
    cases D with
    | nil =>
      have hd1 : d/10=1 := by simpa only [exitCarry,Nat.add_zero] using hg
      have hz : z=d%10+d%10 := by
        simpa only [exitCarry,Nat.add_zero] using wt.1
      have hw : w=5 := by
        have hh := congrArg (fun L : List Nat => L.head?) wt.2
        simpa [NeutralRunInverse.aligned,digits,exitCarry,hd1] using hh
      have hc := Finite.short_family_checked ⟨d,by omega⟩ hd1
      simpa only [←hz,hw] using hc
    | cons e E =>
      have be := bD e (by simp)
      have bE : bounded E := fun x hx => bD x (by simp [hx])
      have hE := exit_bound E.reverse 0 (by decide) (by simpa [bounded] using bE)
      have hn := phase74_prefix648_following P E d e h74
      rw [high_cons] at hg
      have hz : z=d%10+(d+(e+exitCarry E.reverse 0)/10)%10 := by
        simpa only [Nat.add_zero,high_cons] using wt.1
      have wd : w::T=NeutralRunInverse.aligned (e::E) (d/10) 0++[4+exitCarry (e::E) (d/10)] := by
        simpa only [exitCarry,Nat.add_zero] using wt.2
      rw [aligned_cons] at wd
      simp only [List.cons_append,List.cons.injEq] at wd
      have hw : w=(e+d/10)%10+(e+exitCarry E.reverse 0)%10 := wd.1
      have hc := Finite.returned_family_checked ⟨d,by omega⟩ ⟨e,by omega⟩
        ⟨exitCarry E.reverse 0,by omega⟩ hg hn.1 hn.2
      simpa only [←hz,←hw] using hc

#print axioms phase74_prefix648_fourth_le_fifteen
#print axioms phase74_prefix648_following
#print axioms phase75_prefix817_tail_length
#print axioms literal_closing_prefix817_quartet
end N228ClosingPrefix817
