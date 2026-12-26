import P196.Boundaries.V3Junctions.ReturnContract.RightReturn
import P196.Boundaries.V3Junctions.ComplementBuffer.Buffer

/-! Full original-splice obstruction for the immediate return of the
attained a=5 branch. The real neutral updates and outside-prefix size
ledgers are explicit; no cap-image or RIGHT-port equations are premises. -/
namespace V3ReturnContract.OriginalReturn
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure V3JunctionTail
open V3NeutralChannel V3NineRefill V3RefillFibre
open V3ComplementBuffer.Transport V3ComplementBuffer.Buffer
open V3SourceConnection.Regroup
set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

theorem extract_cut (A P R S H V0 : List Nat) (q qnext j p : Nat)
    (hH : H.length=3) (hV : V0.length=3)
    (hneut : qnext=q+2*j) (hprefix : P.length+3=A.length+3*p)
    (hraw : word (A++dual R) q R++H=word (P++dual S) qnext S++rp V0 p) :
    R++H=List.replicate j 9++(S++rp V0 p) := by
  have hlen := congrArg List.length hraw
  simp only [word,List.length_append,List.length_replicate,dual,
    V3ComplementBuffer.Transport.flip,List.length_map,List.length_reverse,
    length_rp,hH,hV] at hlen
  have hcap : R.length+3=S.length+j+3*p := by omega
  have halign :
      ((A++dual R)++List.replicate q 9).length=
      ((P++dual S)++List.replicate (q+j) 9).length := by
    simp only [List.length_append,List.length_replicate,dual,
      V3ComplementBuffer.Transport.flip,List.length_map,List.length_reverse]
    omega
  have hn : List.replicate qnext 9=
      List.replicate (q+j) 9++List.replicate j 9 := by
    rw [List.replicate_append_replicate]
    congr 1
    omega
  have heq :
      ((A++dual R)++List.replicate q 9)++(R++H)=
      ((P++dual S)++List.replicate (q+j) 9)++
        (List.replicate j 9++(S++rp V0 p)) := by
    simpa only [word,hn,List.append_assoc] using hraw
  exact (List.append_inj heq halign).2

private theorem buffer_bound (t : Nat) : ∀ v ∈ buffer t, v≤18 := by
  intro v hv
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hv
  omega

private theorem five_phase2_port (t : Nat) (ht : t%6=2) :
    capPort t [10,14,9,2,9,10]=V (t+1) := by
  have hd : rightCarry t=1 := by simp [rightCarry,ht]
  have he : t%2=0 := by omega
  have ho : ¬t%2=1 := by omega
  have hh : highCarry t [10,14,9,2,9,10]=1 := by
    simp [highCarry,hd,norm_cons]
  have hi : capIn t [10,14,9,2,9,10]=0 := by simp [capIn,hh]
  have hp := (even_right_port t 10 0 he (by decide) (by decide)).mpr
    (by simp [tailAllowed,ht])
  simpa [capPort,ho,hi,norm_cons] using hp

/-- The full final state of the attained refill has a complete buffer
before the complementary a=5 cap. No two original splices can bring this
state immediately to the displayed producer under the actual opposed
channel condition and the stated neutral/prefix cut ledgers. Every trim
is a natural number; no independent cap-image equation is assumed. -/
theorem no_original_two_splice_return
    (t n q1 q2 j0 p0 j1 p1 : Nat) (P P1 P2 R1 : List Nat) (m : RefillGauge)
    (ht : t%6=2) (hP : ∀ v ∈ P, v≤18)
    (hP1 : ∀ v ∈ P1, v≤18) (hR1 : ∀ v ∈ R1, v≤18)
    (hop1 : lowCarry (t+1) P1=1-rightCarry (t+1))
    (hq1 : q1=n+2*j0) (hq2 : q2=q1+2*j1)
    (hlen1 : P1.length+3=(P++buffer t).length+1+3*p0)
    (hlen2 : P2.length+3=P1.length+3*p1)
    (hstep0 :
      mwNextJ 10 (B t) (U t)
        (correlated (P++buffer t) (n+1) [10,14,9,2,9,10]) (V t) (C t)=
      U (t+1) ++ (correlated P1 q1 R1++rp (V (t+1)) p0))
    (hstep1 :
      mwNextJ 10 (B (t+1)) (U (t+1)) (correlated P1 q1 R1) (V (t+1)) (C (t+1))=
      U (t+2) ++ (correlated P2 q2 (V3SourceConnection.producer m)++rp (V (t+2)) p1)) :
    False := by
  have he : t%2=0 := by omega
  have ho : (t+1)%2=1 := by omega
  have hPB : ∀ v ∈ P++buffer t, v≤18 := by
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact hP v hv
    · exact buffer_bound t v hv
  have hR0 : ∀ v ∈ [10,14,9,2,9]++[10], v≤18 := by decide
  have hraw0 := even_raw_correlated t n (P++buffer t) [10,14,9,2,9] 10
    he hPB hR0 (buffer_forces_exit t P hP)
  let A := evenPrefix t (P++buffer t) [10,14,9,2,9] 10
  have hA : A.length=(P++buffer t).length+1 := by
    simp [A,evenPrefix,norm_length,Nat.add_comm]
  have hfull0 :
      word (A++dual (capNext t [10,14,9,2,9,10])) n (capNext t [10,14,9,2,9,10])++
        capPort t [10,14,9,2,9,10]=
      word (P1++dual R1) q1 R1++rp (V (t+1)) p0 := by
    simpa only [correlated,List.cons_append,List.nil_append,A,List.append_right_inj] using
      hraw0.symm.trans hstep0
  have hport0 : (capPort t [10,14,9,2,9,10]).length=3 := by
    rw [five_phase2_port t ht]
    exact (background_sizes (t+1)).2
  have hcut0 := extract_cut A P1 (capNext t [10,14,9,2,9,10]) R1
    (capPort t [10,14,9,2,9,10]) (V (t+1)) n q1 j0 p0 hport0
    (background_sizes (t+1)).2 hq1 (by omega) hfull0
  have hraw1 := odd_raw_correlated (t+1) q1 P1 R1 ho hP1 hR1 hop1
  let A1 := oddPrefix (t+1) P1 R1
  have hA1 : A1.length=P1.length := by simp [A1,oddPrefix,leftOdd,norm_length]
  have hfull1 :
      word (A1++dual (capNext (t+1) R1)) q1 (capNext (t+1) R1)++capPort (t+1) R1=
      word (P2++dual (V3SourceConnection.producer m)) q2 (V3SourceConnection.producer m)++
        rp (V (t+2)) p1 := by
    have h := hraw1.symm.trans hstep1
    have hl :
        (leftPort (t+1) (norm 10 P1.reverse (1-exitLow (t+1) R1)).2).length=
        (U (t+2)).length := by
      simp [leftPort,length_mwYU,norm_length,(background_sizes (t+1)).1,
        (background_sizes (t+2)).1]
    simpa only [correlated,A1] using (List.append_inj h hl).2
  have hport1 : (capPort (t+1) R1).length=3 := by
    simp [capPort,ho,rightPort,norm_length,(background_sizes (t+1)).2]
  have hcut1 := extract_cut A1 P2 (capNext (t+1) R1) (V3SourceConnection.producer m)
    (capPort (t+1) R1) (V (t+2)) q1 q2 j1 p1 hport1
    (background_sizes (t+2)).2 hq2 (by omega) hfull1
  exact RightReturn.no_two_moving_cuts_to_producer t j0 p0 j1 p1
    [9,2,9,10] R1 m ht (by decide) hR1 hcut0 hcut1

#print axioms no_original_two_splice_return
end V3ReturnContract.OriginalReturn
