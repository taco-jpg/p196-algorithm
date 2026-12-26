import P196.Boundaries.Seam152.CarrySeparation.PhaseSevenCutJoin
import P196.Boundaries.Seam152.CarrySeparation.RenewalPrefixBarrier
import P196.Boundaries.Seam76.LiteralBridge.Adapter

namespace N228ClosingPrefix
open N152CarrySeparation NeutralRunInverse NeutralEvenBarrier TerminalPrefixProduct
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 8000000

def closingEven : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨0,1,0,[0],[5],[],true,true,[1],[6],[],true,true,[],[2]⟩
def closingOdd : N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.Frame :=
  ⟨1,0,1,[2],[],[2],true,true,[3],[],[2],false,true,[13],[]⟩

theorem table74 : tableFrame 74 = closingEven := rfl
theorem table75 : tableFrame 75 = closingOdd := rfl

theorem accept75 (Q Z : List Nat) : Accept closingOdd Q Z ↔
    bounded Q ∧ exitCarry Q.reverse 0=0 ∧
      window Q 1 0 [2+exitCarry Q 1] [] [2] = 13::Z := by
  by_cases b : bounded Q
  · have he := exit_bound Q 1 (by decide) b
    have hl : exitCarry Q 1=0 ∨ exitCarry Q 1=1 := by omega
    rcases hl with l|l <;> by_cases h : exitCarry Q.reverse 0=0 <;>
      simp [Accept,frameWindow,closingOdd,b,l,h]
  · simp [Accept,b]

/-- The last moving frame retains both actual normalization exits. -/
theorem phase75_exact_cut (Q Z : List Nat) (h : Accept closingOdd Q Z) :
    ∃ A : List Nat, Q=6::A ∧ bounded A ∧ exitCarry A.reverse 0=0 ∧
      Z=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
  obtain ⟨b,h,w⟩ := (accept75 Q Z).mp h
  cases Q with
  | nil => simp [odd_window,NeutralRunInverse.aligned,digits,exitCarry] at w
  | cons x A =>
    have bx := b x (by simp)
    have ba : bounded A := fun z hz => b z (by simp [hz])
    have g := exit_bound A.reverse 0 (by decide) (by simpa [bounded] using ba)
    rw [high_cons] at h
    rw [odd_window,aligned_cons] at w
    simp only [List.cons_append,List.zipWith_cons_cons,List.zipWith_nil_left,List.cons.injEq] at w
    have hx : x=6 := by omega
    have hg : exitCarry A.reverse 0=0 := by omega
    subst x
    refine ⟨A,rfl,ba,hg,?_⟩
    simpa [exitCarry,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using w.2.symm

private theorem first_two_arithmetic (a b e : Nat)
    (ha : a≤18) (hb : b≤18) (he : e≤1)
    (h0 : a%10+(5+(a+(b+e)/10)/10)=6)
    (h1 : (b+a/10)%10+(a+(b+e)/10)%10=4) :
    2≤(b+e)%10 := by
  have hf : ∀ a b : Fin 19, ∀ e : Fin 2,
      a.val%10+(5+(a.val+(b.val+e.val)/10)/10)=6 →
      (b.val+a.val/10)%10+(a.val+(b.val+e.val)/10)%10=4 →
      2≤(b.val+e.val)%10 := by decide
  exact hf ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨e,by omega⟩ h0 h1

private theorem prefix74_formula (a b c k : Nat)
    (ha : a≤18) (hb : b≤18) (hc : c≤18) (hk : k≤1) :
    prefixFrame closingEven [a,b,c] k =
      [a%10+(5+(a+(b+(c+k)/10)/10)/10),
       (b+a/10)%10+(a+(b+(c+k)/10)/10)%10,
       (c+(b+a/10)/10)%10+(b+(c+k)/10)%10] := by
  have h1 : (c+k)/10≤1 := by omega
  have h2 : (b+(c+k)/10)/10≤1 := by omega
  have h3 : (a+(b+(c+k)/10)/10)/10≤1 := by omega
  have h : (a+(b+(c+k)/10)/10)/10=0 ∨
      (a+(b+(c+k)/10)/10)/10=1 := by omega
  rcases h with hz|hz <;>
    simp [prefixFrame,closingEven,digits,exitCarry,hz]

/-- A predecessor of a phase-75 source beginning 6,4 has next
coefficient at least two. The untouched suffix contributes its actual carry. -/
theorem phase74_prefix64_next (P T : List Nat) (c : Nat)
    (h : Accept closingEven P (6::4::c::T)) : 2≤c := by
  have hlen := accepted_length closingEven P (6::4::c::T) (by decide) h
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
        have hk : exitCarry A.reverse 1≤1 :=
          exit_bound A.reverse 1 (by decide)
            (fun z hz => h.1 z (by simp [List.mem_reverse.mp hz]))
        have hp := take_window_prefix closingEven [a,b,d] A
        have hw := h.2.2.1
        change frameWindow closingEven ([a,b,d]++A) =
          []++(6::4::c::T)++[2] at hw
        rw [hw] at hp
        have hp' : prefixFrame closingEven [a,b,d] (exitCarry A.reverse 1) =
            [6,4,c] := by simpa [closingEven] using hp.symm
        rw [prefix74_formula a b d _ ha hb hd hk] at hp'
        simp only [List.cons.injEq] at hp'
        have he : (d+exitCarry A.reverse 1)/10≤1 := by omega
        have hn := first_two_arithmetic a b _ ha hb he hp'.1 hp'.2.1
        omega

/-- Every accepted closing pair whose returned word starts with eight
has second coefficient at least four, independently of its remaining word. -/
theorem literal_closing_head8_second (P Z T : List Nat) (y : Nat)
    (h74 : Accept closingEven P Z)
    (h75 : Accept closingOdd Z (8::y::T)) : 4≤y := by
  obtain ⟨A,rfl,b,g,w⟩ := phase75_exact_cut Z (8::y::T) h75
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
    have wt : y::T=NeutralRunInverse.aligned A 0 0++[4+exitCarry A 0] := by
      simpa only [exitCarry, Nat.reduceAdd, Nat.reduceDiv] using w.2
    cases A with
    | nil =>
      simp [NeutralRunInverse.aligned,digits,exitCarry] at wt
      omega
    | cons c C =>
      have hc := phase74_prefix64_next P C c h74
      have bc := bA c (by simp)
      have bC : bounded C := fun z hz => bA z (by simp [hz])
      have hC := exit_bound C.reverse 0 (by decide) (by simpa [bounded] using bC)
      rw [high_cons] at hg
      rw [aligned_cons] at wt
      simp only [List.cons_append,List.cons.injEq] at wt
      omega

#print axioms phase75_exact_cut
#print axioms phase74_prefix64_next
#print axioms literal_closing_head8_second
end N228ClosingPrefix
