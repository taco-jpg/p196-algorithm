import P196.Boundaries.UniformCaps.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenPhaseFortyTwoLower

/-! Exact phase42 preimages of the two surviving K7/head5 source heads.
All carries belong to the same C,N,L and their actual tails. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenPhaseFortyTwoLower
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

namespace PhaseFortyThreeSevenPhaseFortyTwoPreimages

def phase42AfterHead (n : Nat) (A : List Nat) : List Nat :=
  List.zipWith (·+·)
    (digits A ((n+1)/10)++[2+exitCarry A ((n+1)/10)])
    (((n+exitCarry A.reverse 0)%10)::(digits A.reverse 0).reverse)

def Phase42HeadRows (l c t n r : Nat) : Prop :=
  (l=7 ∧ c=0 ∧ t=1 ∧ n=1 ∧ r=0) ∨
  (l=7 ∧ c=5 ∧ t=0 ∧ n=10 ∧ r=1) ∨
  (l=8 ∧ c=1 ∧ t=0 ∧ n=2 ∧ r=0) ∨
  (l=8 ∧ c=5 ∧ t=1 ∧ n=11 ∧ r=1)

private theorem phase42_head_scalar (c t n v r l : Nat)
    (hc : c≤18) (ht : t≤1) (hv : v≤1)
    (hcr : (c+t)/10=0)
    (hn : n=c%10+(c+t)%10)
    (hr : r=(n+v)/10)
    (hhead : (n+1)%10+5+r=l)
    (hl : l=7 ∨ l=8) : Phase42HeadRows l c t n r := by
  have hc9 : c≤9 := by omega
  have hct9 : c+t≤9 := by omega
  have hcm : c%10=c := by omega
  have hctm : (c+t)%10=c+t := by omega
  have hlinear : n=c+c+t := by omega
  have hn18 : n≤18 := by omega
  have hr1 : r≤1 := by omega
  unfold Phase42HeadRows
  by_cases hnlow : n<9
  · have hr0 : r=0 := by omega
    have hnm : (n+1)%10=n+1 := by omega
    rcases hl with hl7 | hl8
    · have hn1 : n=1 := by omega
      have hc0 : c=0 := by omega
      have ht1 : t=1 := by omega
      exact Or.inl ⟨hl7,hc0,ht1,hn1,hr0⟩
    · have hn2 : n=2 := by omega
      have hc1 : c=1 := by omega
      have ht0 : t=0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨hl8,hc1,ht0,hn2,hr0⟩))
  · have hn10 : 10≤n := by
      by_cases h : 10≤n
      · exact h
      · have hn9 : n=9 := by omega
        have hh : 5+r=l := by
          simpa only [hn9,Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] using hhead
        omega
    have hrone : r=1 := by omega
    have hnm : (n+1)%10+10=n+1 := by omega
    rcases hl with hl7 | hl8
    · have hnval : n=10 := by omega
      have hc5 : c=5 := by omega
      have ht0 : t=0 := by omega
      exact Or.inr (Or.inl ⟨hl7,hc5,ht0,hnval,hrone⟩)
    · have hnval : n=11 := by omega
      have hc5 : c=5 := by omega
      have ht1 : t=1 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨hl8,hc5,ht1,hnval,hrone⟩))

/-- The terminal and both true inlets remain in the entire residual. -/
theorem phase42_after_fifteen_cons (n : Nat) (A : List Nat) :
    phase42AfterFifteen (n::A)=
      ((n+1)%10+5+(n+exitCarry A.reverse 0)/10)::
        phase42AfterHead n A := by
  unfold phase42AfterFifteen phase42AfterHead
  rw [ffba_twelve_nine_nine_reverse_digits_cons n A 0]
  simp only [digits,List.cons_append,List.zipWith_cons_cons,
    List.reverse_cons,exit_append,exitCarry,Nat.add_assoc]

abbrev Phase42PreimageTrace (C N L : List Nat) : Prop :=
  ∃ c D n A l R,
    C=c::D ∧ N=n::A ∧ L=l::R ∧
    bounded D ∧ bounded A ∧ bounded R ∧
    D≠[] ∧ A≠[] ∧ R≠[] ∧
    exitCarry D 0=1 ∧ A=aligned D 0 1 ∧
    A.length=D.length ∧ R.length=A.length ∧
    n=c+c+exitCarry D.reverse 1 ∧
    phase42AfterHead n A=R++[4] ∧
    Phase42HeadRows l c (exitCarry D.reverse 1) n (exitCarry N.reverse 0)

/-- Four necessary rows are obtained from the actual complete terminal4 map.
The same C,N,L and all of their actual suffix words remain available. -/
theorem phase42_seven_eight_complete (C N L : List Nat)
    (hC : bounded C) (hN : bounded N) (hL : bounded L)
    (hCf : exitCarry C 0=1) (hCr : exitCarry C.reverse 1=0)
    (hNdef : N=aligned C 0 1)
    (hmap : phase42AfterFifteen N=L++[4])
    (hheads : L.headD 0=7 ∨ L.headD 0=8) :
    Phase42PreimageTrace C N L := by
  cases C with
  | nil =>
    have hz : (0:Nat)=1 := by simpa only [exitCarry] using hCf
    omega
  | cons c D =>
    have hc : c≤18 := hC c List.mem_cons_self
    have hD : bounded D := by
      intro x hx
      exact hC x (List.mem_cons_of_mem c hx)
    have ht : exitCarry D.reverse 1≤1 :=
      exit_bound D.reverse 1 (by decide)
        (fun x hx => hD x (List.mem_reverse.mp hx))
    have hcr : (c+exitCarry D.reverse 1)/10=0 := by
      simpa only [List.reverse_cons,exit_append,exitCarry] using hCr
    have hc10 : c<10 := by omega
    have hcdiv : c/10=0 := by omega
    let n := c%10+(c+exitCarry D.reverse 1)%10
    let A := aligned D 0 1
    have hNword : N=n::A := by
      simpa only [Nat.add_zero,hcdiv,n,A] using
        hNdef.trans (aligned_cons c D 0 1)
    have hA : bounded A := by
      intro x hx
      apply hN x
      rw [hNword]
      exact List.mem_cons_of_mem n hx
    have hv : exitCarry A.reverse 0≤1 :=
      exit_bound A.reverse 0 (by decide)
        (fun x hx => hA x (List.mem_reverse.mp hx))
    have hNr : exitCarry N.reverse 0=
        (n+exitCarry A.reverse 0)/10 := by
      simp only [hNword,List.reverse_cons,exit_append,exitCarry]
    have hDf : exitCarry D 0=1 := by
      simpa only [exitCarry,Nat.add_zero,hcdiv] using hCf
    have hDne : D≠[] := by
      intro he
      have hz : (0:Nat)=1 := by simpa only [he,exitCarry] using hDf
      omega
    have hAlen : A.length=D.length := by
      simp only [A,N152CarrySeparation.NeutralRunInverse.aligned,List.length_zipWith,digits_length,
        List.length_reverse,Nat.min_self]
    have hAne : A≠[] := by
      intro he
      apply hDne
      apply List.length_eq_zero_iff.mp
      simpa only [he,List.length_nil] using hAlen.symm
    have hnlinear : n=c+c+exitCarry D.reverse 1 := by
      dsimp only [n]
      omega
    cases L with
    | nil =>
      simp only [List.headD_nil] at hheads
      omega
    | cons l R =>
      have hR : bounded R := by
        intro x hx
        exact hL x (List.mem_cons_of_mem l hx)
      have hcons :
          ((n+1)%10+5+(n+exitCarry A.reverse 0)/10)::
              phase42AfterHead n A = l::(R++[4]) :=
        (phase42_after_fifteen_cons n A).symm.trans
          (by simpa only [hNword,List.cons_append] using hmap)
      have hhead : (n+1)%10+5+exitCarry N.reverse 0=l := by
        simpa only [hNr] using (List.cons.inj hcons).1
      have hres : phase42AfterHead n A=R++[4] := (List.cons.inj hcons).2
      have hRlen : R.length=A.length := by
        have hh := congrArg List.length hres
        simp only [phase42AfterHead,List.length_zipWith,List.length_append,
          List.length_cons,List.length_nil,digits_length,List.length_reverse,
          Nat.add_assoc,Nat.reduceAdd,Nat.min_self] at hh
        omega
      have hRne : R≠[] := by
        intro he
        apply hAne
        apply List.length_eq_zero_iff.mp
        simpa only [he,List.length_nil] using hRlen.symm
      change l=7 ∨ l=8 at hheads
      have hrows := phase42_head_scalar c (exitCarry D.reverse 1) n
        (exitCarry A.reverse 0) (exitCarry N.reverse 0) l
        hc ht hv hcr rfl hNr hhead hheads
      exact ⟨c,D,n,A,l,R,rfl,hNword,rfl,hD,hA,hR,hDne,hAne,hRne,
        hDf,rfl,hAlen,hRlen,hnlinear,hres,hrows⟩

/-- An earlier bound on the same C head removes exactly its two small rows. -/
theorem phase42_head_rows_of_lower (l c t n r : Nat)
    (hrows : Phase42HeadRows l c t n r) (hc4 : 4≤c) :
    c=5 ∧ ((l=7 ∧ t=0 ∧ n=10 ∧ r=1) ∨
      (l=8 ∧ t=1 ∧ n=11 ∧ r=1)) := by
  unfold Phase42HeadRows at hrows
  rcases hrows with h | h | h | h
  · omega
  · exact ⟨h.2.1,Or.inl ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩
  · omega
  · exact ⟨h.2.1,Or.inr ⟨h.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩⟩

def phase42FiveResidual (A : List Nat) (t : Nat) : List Nat :=
  List.zipWith (·+·) (digits A 1++[2+exitCarry A 1])
    ((t+exitCarry A.reverse 0)::(digits A.reverse 0).reverse)

/-- In the head5 source rows, the true low inlet is1 and the whole reflected
padding is t plus the actual A reverse0 outlet. -/
theorem phase42_after_ten_plus (A : List Nat) (t : Nat)
    (hA : bounded A) (ht : t≤1) :
    phase42AfterHead (10+t) A=phase42FiveResidual A t := by
  have hv : exitCarry A.reverse 0≤1 :=
    exit_bound A.reverse 0 (by decide)
      (fun x hx => hA x (List.mem_reverse.mp hx))
  have hc : (10+t+1)/10=1 := by omega
  have hm : (10+t+exitCarry A.reverse 0)%10=t+exitCarry A.reverse 0 := by omega
  simp only [phase42AfterHead,phase42FiveResidual,hc,hm]

#print axioms phase42_after_fifteen_cons
#print axioms phase42_seven_eight_complete
#print axioms phase42_head_rows_of_lower
#print axioms phase42_after_ten_plus
end PhaseFortyThreeSevenPhaseFortyTwoPreimages
end UniformCapLeftTailDynamics
