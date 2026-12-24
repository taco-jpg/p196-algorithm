import P196.Boundaries.V3Junctions.ReturnContract.FourCuts
import P196.Boundaries.V3Junctions.ReturnContract.OriginalReturn

/-! Four original opposed moving cuts cannot return the integrated G5 cap
to any member of the complete gauge refill fibre. Complete raw equations,
actual outside-prefix carries, and physical cut ledgers are retained. -/
namespace V3ReturnContract.OriginalFourCuts
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup V3ReturnContract.OriginalReturn
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private theorem cap_port_length (t : Nat) (R : List Nat) (hn : R≠[]) :
    (capPort t R).length=3 := by
  by_cases ho : t%2=1
  · simp [capPort,ho,rightPort,norm_length,(background_sizes t).2]
  · cases hr : R.reverse with
    | nil =>
      have hR : R=[] := by simpa using congrArg List.reverse hr
      exact False.elim (hn hR)
    | cons x S =>
      simp [capPort,ho,hr,evenRightPort,norm_length,(background_sizes t).2]

private theorem even_cut (t n qnext j p : Nat) (P R Pnext Rnext : List Nat)
    (ht : t%2=0) (hn : R≠[]) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hop : lowCarry t P=1-rightCarry t)
    (hq : qnext=n+2*j) (hlen : Pnext.length+3=P.length+1+3*p)
    (hs : mwNextJ 10 (B t) (U t) (correlated P (n+1) R) (V t) (C t)=
      U (t+1) ++ (correlated Pnext qnext Rnext++rp (V (t+1)) p)) :
    capNext t R++capPort t R=
      List.replicate j 9++(Rnext++rp (V (t+1)) p) := by
  cases hr : R.reverse with
  | nil =>
    have hR0 : R=[] := by simpa using congrArg List.reverse hr
    exact False.elim (hn hR0)
  | cons x S =>
    have hform : R=S.reverse++[x] := by simpa using congrArg List.reverse hr
    have hraw := even_raw_correlated t n P S.reverse x ht hP
      (by simpa only [←hform] using hR) hop
    let A := evenPrefix t P S.reverse x
    have hA : A.length=P.length+1 := by
      simp [A,evenPrefix,norm_length,Nat.add_comm]
    have hraw' :
        mwNextJ 10 (B t) (U t) (correlated P (n+1) R) (V t) (C t)=
        U (t+1) ++ (word (A++dual (capNext t R)) n (capNext t R)++capPort t R) := by
      simpa only [correlated,hform,A] using hraw
    have hfull : word (A++dual (capNext t R)) n (capNext t R)++capPort t R=
        word (Pnext++dual Rnext) qnext Rnext++rp (V (t+1)) p := by
      simpa only [correlated,List.append_right_inj] using hraw'.symm.trans hs
    exact extract_cut A Pnext (capNext t R) Rnext (capPort t R) (V (t+1))
      n qnext j p (cap_port_length t R hn) (background_sizes (t+1)).2 hq
      (by omega) hfull

private theorem odd_cut (t q qnext j p : Nat) (P R Pnext Rnext : List Nat)
    (ht : t%2=1) (hP : ∀ v ∈ P, v≤18) (hR : ∀ v ∈ R, v≤18)
    (hop : lowCarry t P=1-rightCarry t)
    (hq : qnext=q+2*j) (hlen : Pnext.length+3=P.length+3*p)
    (hs : mwNextJ 10 (B t) (U t) (correlated P q R) (V t) (C t)=
      U (t+1) ++ (correlated Pnext qnext Rnext++rp (V (t+1)) p)) :
    capNext t R++capPort t R=
      List.replicate j 9++(Rnext++rp (V (t+1)) p) := by
  have hraw := odd_raw_correlated t q P R ht hP hR hop
  let A := oddPrefix t P R
  have hA : A.length=P.length := by simp [A,oddPrefix,leftOdd,norm_length]
  have hfull : word (A++dual (capNext t R)) q (capNext t R)++capPort t R=
      word (Pnext++dual Rnext) qnext Rnext++rp (V (t+1)) p := by
    have h := hraw.symm.trans hs
    have hl : (leftPort t (norm 10 P.reverse (1-exitLow t R)).2).length=(U (t+1)).length := by
      simp [leftPort,length_mwYU,norm_length,(background_sizes t).1,
        (background_sizes (t+1)).1]
    simpa only [correlated,A] using (List.append_inj h hl).2
  have hport : (capPort t R).length=3 := by
    simp [capPort,ht,rightPort,norm_length,(background_sizes t).2]
  exact extract_cut A Pnext (capNext t R) Rnext (capPort t R) (V (t+1))
    q qnext j p hport (background_sizes (t+1)).2 hq (by omega) hfull

/-- Starting from the actual integrated a=5 cap with its complete buffer,
four complete original opposed splices cannot attain any gauge refill
source. Nonnegative RIGHT trims and neutral-prefix removals are unrestricted.
Both even source reserves, every subsequent actual outside-prefix carry,
and all four physical outside-prefix size ledgers are explicit. No cap-image,
RIGHT-port, or raw-word equality follows merely from an integer equality. -/
theorem no_original_four_splice_fibre_return
    (t a n0 n2 q1 q3 q4 j0 p0 j1 p1 j2 p2 j3 p3 : Nat)
    (P P1 P2 P3 P4 R1 R2 R3 : List Nat) (m : RefillGauge)
    (ht : t%6=2)
    (hP : ∀ v ∈ P, v≤18) (hP1 : ∀ v ∈ P1, v≤18)
    (hP2 : ∀ v ∈ P2, v≤18) (hP3 : ∀ v ∈ P3, v≤18)
    (hR1 : ∀ v ∈ R1, v≤18) (hR2 : ∀ v ∈ R2, v≤18)
    (hR3 : ∀ v ∈ R3, v≤18) (hne2 : R2≠[])
    (hop1 : lowCarry (t+1) P1=1-rightCarry (t+1))
    (hop2 : lowCarry (t+2) P2=1-rightCarry (t+2))
    (hop3 : lowCarry (t+3) P3=1-rightCarry (t+3))
    (hq1 : q1=n0+2*j0) (hq2 : n2+1=q1+2*j1)
    (hq3 : q3=n2+2*j2) (hq4 : q4=q3+2*j3)
    (hlen1 : P1.length+3=(P++buffer t).length+1+3*p0)
    (hlen2 : P2.length+3=P1.length+3*p1)
    (hlen3 : P3.length+3=P2.length+1+3*p2)
    (hlen4 : P4.length+3=P3.length+3*p3)
    (hstep0 : mwNextJ 10 (B t) (U t)
      (correlated (P++buffer t) (n0+1) [10,14,9,2,9,10]) (V t) (C t)=
      U (t+1) ++ (correlated P1 q1 R1++rp (V (t+1)) p0))
    (hstep1 : mwNextJ 10 (B (t+1)) (U (t+1))
      (correlated P1 q1 R1) (V (t+1)) (C (t+1))=
      U (t+2) ++ (correlated P2 (n2+1) R2++rp (V (t+2)) p1))
    (hstep2 : mwNextJ 10 (B (t+2)) (U (t+2))
      (correlated P2 (n2+1) R2) (V (t+2)) (C (t+2))=
      U (t+3) ++ (correlated P3 q3 R3++rp (V (t+3)) p2))
    (hstep3 : mwNextJ 10 (B (t+3)) (U (t+3))
      (correlated P3 q3 R3) (V (t+3)) (C (t+3))=
      U (t+4) ++ (correlated P4 q4 (gaugeRefillSource a m)++rp (V (t+4)) p3)) :
    False := by
  have hPB : ∀ v ∈ P++buffer t, v≤18 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hP v hv
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
      omega
  have hcut0 := even_cut t n0 q1 j0 p0 (P++buffer t) [10,14,9,2,9,10] P1 R1
    (by omega) (by decide) hPB (by decide) (buffer_forces_exit t P hP) hq1 hlen1 hstep0
  have hcut1 := odd_cut (t+1) q1 (n2+1) j1 p1 P1 R1 P2 R2
    (by omega) hP1 hR1 hop1 hq2 hlen2
    (by simpa only [Nat.add_assoc] using hstep1)
  have hcut2 := even_cut (t+2) n2 q3 j2 p2 P2 R2 P3 R3
    (by omega) hne2 hP2 hR2 hop2 hq3 hlen3
    (by simpa only [Nat.add_assoc] using hstep2)
  have hcut3 := odd_cut (t+3) q3 q4 j3 p3 P3 R3 P4 (gaugeRefillSource a m)
    (by omega) hP3 hR3 hop3 hq4 hlen4
    (by simpa only [Nat.add_assoc] using hstep3)
  exact FourCuts.no_four_opposed_cuts_to_fibre
    t a j0 p0 j1 p1 j2 p2 j3 p3 m R1 R2 R3 ht hR1 hR2 hR3 hcut0
    (by simpa only [Nat.add_assoc] using hcut1)
    (by simpa only [Nat.add_assoc] using hcut2)
    (by simpa only [Nat.add_assoc] using hcut3)

#print axioms no_original_four_splice_fibre_return
end V3ReturnContract.OriginalFourCuts
