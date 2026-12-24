import P196.V3ProtectedFront.Observation
import P196.V3LateRefill.ProtectedFrontShape

/-! Propagation of an actual captured front until its two preceding
periodic cells reach the rec0 cap. Contact does not end the ordinary orbit. -/
namespace V3ProtectedFront.Advance
open Agent120.Neutral LatticeBand P8UniversalPump P8SharpShield
open V3ProtectedFront.Window V3ProtectedFront.Observation
open V3LateRefill.ProtectedFrontCertificate
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem frame_from_prefix (N : Nat) (P : List Nat)
    (hpre : (sourceWord N).take P.length=P)
    (hfit : P.length≤(digits 10 N).length/2) :
    ∃ E,sourceWord N=frame P E := by
  have hlen := MultiCounterJunction.NoGo.pairs_length (digits 10 N)
  change (sourceWord N).length=(digits 10 N).length at hlen
  have hpal : (sourceWord N).reverse=sourceWord N := pairs_reverse _
  have h := MultiCounterJunction.NoGo.pal_split (sourceWord N) hpal 0 P.length
    (by simpa only [Nat.zero_add,hlen] using hfit)
  dsimp only at h
  simp only [Nat.zero_add,List.take_zero,List.drop_zero,List.nil_append,
    List.reverse_nil,List.append_nil] at h
  rw [hpre] at h
  exact ⟨_,by simpa only [frame,List.append_assoc] using h⟩

private theorem frame_take (A E : List Nat) :
    (frame A E).take A.length=A := by
  simp only [frame,List.append_assoc,List.take_append,List.take_length,
    Nat.sub_self,List.take_zero,List.append_nil]

private theorem take_extend (S A O : List Nat) (i : Nat) (hi : i≤2)
    (hpre : S.take A.length=A) (hwin : slice S A.length 4=O) :
    S.take (A.length+(i+2))=A++O.take (i+2) := by
  have hk : i+2≤4 := by omega
  have h := congrArg (fun L : List Nat => L.take (i+2)) hwin
  have ht : (S.drop A.length).take (i+2)=O.take (i+2) := by
    simpa only [slice,List.take_take,Nat.min_eq_left hk,Nat.min_eq_right hk] using h
  rw [List.take_add,hpre,ht]

def nextQuot (q : Nat) (s : State) (i : Nat) : Nat :=
  if 2≤(start s).val+i then q else q-1

private theorem next_geometry (q : Nat) (s z : State) (i : Nat)
    (hi : i≤2)
    (hz : z.residue=(s.residue+18+i)%20)
    (hp : 41≤(observedPrefix q s).length+i) :
    position (nextQuot q s i) z=(observedPrefix q s).length+i := by
  have hr := (start s).isLt
  have hzr : (start z).val=((start s).val+i+18)%20 := by
    dsimp only [start]
    rw [hz]
    omega
  have hlen : (observedPrefix q s).length=39+20*q+(start s).val :=
    prefix_length s.phase q (start s)
  have hzlen : position (nextQuot q s i) z=
      41+20*(nextQuot q s i)+(start z).val := by
    unfold position observedPrefix
    rw [prefix_length]
    omega
  rw [hzlen,hzr]
  unfold nextQuot
  split <;> omega

private theorem quotient_positive (q : Nat) (s : State) (i : Nat)
    (hp : 41≤(observedPrefix q s).length+i) (hr : (start s).val+i<2) : 0<q := by
  have hlen := prefix_length s.phase q (start s)
  change (observedPrefix q s).length=39+20*q+(start s).val at hlen
  omega

private theorem next_prefix (q : Nat) (s z : State) (h i : Nat) (delta : Int)
    (hs : V3LateRefill.ProtectedFrontCertificate.step s h=some (z,delta))
    (hc : candidateIndex s h=some i)
    (hz : z.phase=nextPhase s.phase)
    (hp : 41≤(observedPrefix q s).length+i) :
    outerPrefix (nextPhase s.phase) q (start s)++(output s h).take (i+2)=
      observedPrefix (nextQuot q s i) z++sourceWindow z := by
  have hrec := step_recut s z h i delta hs hc
  by_cases hr : 2≤(start s).val+i
  · have hh := congrArg
      (fun L : List Nat => cap (nextPhase s.phase)++
        (rp (tile (nextPhase s.phase)) q++L)) (hrec.1 hr)
    simpa only [observedPrefix,outerPrefix,hz,nextQuot,if_pos hr,List.append_assoc] using hh
  · have hsmall : (start s).val+i<2 := by omega
    have hq := quotient_positive q s i hp hsmall
    have hrep : rp (tile (nextPhase s.phase)) q=
        rp (tile (nextPhase s.phase)) (q-1)++tile (nextPhase s.phase) := by
      calc
        rp (tile (nextPhase s.phase)) q=
            rp (tile (nextPhase s.phase)) ((q-1)+1) :=
          congrArg (rp (tile (nextPhase s.phase))) (by omega)
        _=rp (tile (nextPhase s.phase)) (q-1)++tile (nextPhase s.phase) :=
          rp_succ' _ _
    have hh := congrArg
      (fun L : List Nat => cap (nextPhase s.phase)++
        (rp (tile (nextPhase s.phase)) (q-1)++L)) (hrec.2 hsmall)
    simpa only [observedPrefix,outerPrefix,hz,nextQuot,if_neg hr,hrep,List.append_assoc] using hh

/-- A successful finite-map step is the next actual ordinary observation
whenever the two preceding periodic cells remain outside the cap.
Clock and fold fit are derived; they are not new trajectory premises. -/
theorem physical_step (N q : Nat) (s z : State) (delta : Int)
    (hN : 0<N) (hv : View N q s)
    (hs : V3LateRefill.ProtectedFrontCertificate.step s (actualPort N q s)=some (z,delta))
    (hp : (41 : Int)≤(position q s : Int)+delta) :
    ∃ q',View (Agent120.Neutral.step 10 N) q' z ∧
      (position q' z : Int)=(position q s : Int)+delta := by
  obtain ⟨i,hi,hc,hz,hd,_,_⟩ := step_shape s z (actualPort N q s) delta hs
  have hzphase : z.phase=nextPhase s.phase := by rw [hz]
  have hzres : z.residue=(s.residue+18+i)%20 := by rw [hz]
  have hp' : 41≤(observedPrefix q s).length+i := by
    unfold position at hp
    omega
  let q' := nextQuot q s i
  have hg : position q' z=(observedPrefix q s).length+i :=
    next_geometry q s z i hi hzres hp'
  have hnon : position q' z≤position q s := by
    unfold position at hg ⊢
    omega
  let A := outerPrefix (nextPhase s.phase) q (start s)
  have hAlen : A.length=(observedPrefix q s).length := by
    simp only [A,observedPrefix,prefix_length]
  obtain ⟨D,_,hD⟩ := physical_prefix N q s hN hv
  have hpre : (sourceWord (Agent120.Neutral.step 10 N)).take A.length=A := by
    rw [hD]
    exact frame_take A D
  have hwin : slice (sourceWord (Agent120.Neutral.step 10 N)) A.length 4=
      output s (actualPort N q s) := by
    rw [hAlen]
    exact physical_output N q s hN hv
  have ht := take_extend (sourceWord (Agent120.Neutral.step 10 N)) A
    (output s (actualPort N q s)) i hi hpre hwin
  have hcut := next_prefix q s z (actualPort N q s) i delta hs hc hzphase hp'
  let P := observedPrefix q' z++sourceWindow z
  have hPlen : P.length=A.length+(i+2) := by
    simp only [P,List.length_append,sourceWindow_length]
    unfold position at hg
    omega
  have hnew : (sourceWord (Agent120.Neutral.step 10 N)).take P.length=P := by
    rw [hPlen]
    exact ht.trans hcut
  have hfit : P.length≤(digits 10 (Agent120.Neutral.step 10 N)).length/2 := by
    have hh := next_fit N q (position q' z) s hN hv hnon
    unfold position at hh
    simp only [P,List.length_append,sourceWindow_length]
    omega
  obtain ⟨E,hE⟩ := frame_from_prefix (Agent120.Neutral.step 10 N) P hnew hfit
  refine ⟨q',⟨E,hE⟩,?_⟩
  unfold position at hg ⊢
  omega

/-- On the first step beyond the two-cell protection boundary, the
same actual ordinary pairword has its first bulk mismatch at position
39 or40. The cap itself is still present at this contact step. -/
theorem physical_contact (N q : Nat) (s z : State) (delta : Int)
    (hN : 0<N) (hv : View N q s)
    (hs : V3LateRefill.ProtectedFrontCertificate.step s (actualPort N q s)=some (z,delta))
    (hp : (position q s : Int)+delta<41) :
    ∃ r E,r<2 ∧ z.residue=r ∧ z.phase=nextPhase s.phase ∧
      sourceWord (Agent120.Neutral.step 10 N)=
        frame (cap (nextPhase s.phase)++(tile (nextPhase s.phase)).take r++
          [z.value,z.neighbor]) E ∧
      ((39+r : Nat) : Int)=(position q s : Int)+delta := by
  obtain ⟨i,hi,hc,hz,hd,_,_⟩ := step_shape s z (actualPort N q s) delta hs
  have hzphase : z.phase=nextPhase s.phase := by rw [hz]
  have hlen : (observedPrefix q s).length=39+20*q+(start s).val :=
    prefix_length s.phase q (start s)
  have hp' : (observedPrefix q s).length+i<41 := by
    unfold position at hp
    omega
  have hq : q=0 := by omega
  have hsmall : (start s).val+i<2 := by omega
  subst q
  let p := nextPhase s.phase
  let r := (start s).val+i
  have hr : r=(start s).val+i := rfl
  let A := outerPrefix p 0 (start s)
  let P := cap p++(tile p).take r++[z.value,z.neighbor]
  have hAlen : A.length=(observedPrefix 0 s).length := by
    simp only [A,p,observedPrefix,prefix_length]
  obtain ⟨D,_,hD⟩ := physical_prefix N 0 s hN hv
  have hpre : (sourceWord (Agent120.Neutral.step 10 N)).take A.length=A := by
    rw [hD]
    exact frame_take A D
  have hwin : slice (sourceWord (Agent120.Neutral.step 10 N)) A.length 4=
      output s (actualPort N 0 s) := by
    rw [hAlen]
    exact physical_output N 0 s hN hv
  have ht := take_extend (sourceWord (Agent120.Neutral.step 10 N)) A
    (output s (actualPort N 0 s)) i hi hpre hwin
  have hcut := step_contact_prefix s z (actualPort N 0 s) i delta hs hc hsmall
  have hcut' : A++(output s (actualPort N 0 s)).take (i+2)=P := by
    have hh := congrArg (fun L : List Nat => cap p++L) hcut.1
    simpa only [A,P,p,r,outerPrefix,rp,List.nil_append,List.append_assoc] using hh
  have hbase : P.length=39+r+2 := by
    have hb := (phase_bounds p).1
    have hu := (phase_bounds p).2.1
    have hr20 : r≤20 := by omega
    simp only [P,List.length_append,List.length_take,hb,hu,
      List.length_cons,List.length_nil,Nat.min_eq_left hr20]
  have hPlen : P.length=A.length+(i+2) := by omega
  have hnew : (sourceWord (Agent120.Neutral.step 10 N)).take P.length=P := by
    rw [hPlen]
    exact ht.trans hcut'
  have hnon : 39+r≤position 0 s := by
    unfold position
    omega
  have hfit : P.length≤(digits 10 (Agent120.Neutral.step 10 N)).length/2 := by
    have hh := next_fit N 0 (39+r) s hN hv hnon
    rw [hbase]
    exact hh
  obtain ⟨E,hE⟩ := frame_from_prefix (Agent120.Neutral.step 10 N) P hnew hfit
  refine ⟨r,E,hsmall,hcut.2,hzphase,hE,?_⟩
  unfold position
  omega

#print axioms physical_step
#print axioms physical_contact
end V3ProtectedFront.Advance
