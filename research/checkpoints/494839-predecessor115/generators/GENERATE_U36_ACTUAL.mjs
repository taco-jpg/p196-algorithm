export default function(data,hypotheses){
const widths={};for(const r of data.records.filter(x=>x.U===7))widths[r.phase]=r.width;
let s=`import P196.W20ScalarT240.Terminal36N12ZeroEighthTrees
import P196.W20ScalarT240.Terminal20TwelvePhase45Survivor

namespace W20ScalarT240.Terminal20TwelveZeroEighthProfile
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport
open Terminal36N12ZeroEighthTrees
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem caps_phase36_zero_eighth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw8 : 8≤width)
    (d : Fin 6)
    (h36 : (rows.getD (b+36) []).take 8=[13,17,3,1,15,15,0,label d])
    (h45 : (rows.getD (b+45) []).take 4=[4,5,12,14])
    (h53 : (rows.getD (b+53) []).getD 2 0≠6) :
    label d∈[7,8,17] ∧
    (label d=7 → (rows.getD (b+53) []).getD 1 0=10) ∧
    ((rows.getD (b+53) []).getD 1 0,
      (rows.getD (b+53) []).getD 2 0)∈
        [(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)] := by
  let Q (s : Nat) := rows.getD (b+s) []
  have hlen (s : Nat) (hs : s≤53) : (Q s).length=width :=
    (caps_head_data width rows hc (b+s)
      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
  have crop (s k j : Nat) (hs : s≤53) (hk : k≤width) (hj : j<k) :
      ((Q s).take k).getD j 0=(Q s).getD j 0 := by
    exact (retainedLowTenth% getD_take_before) (Q s) k j
      (by rw [hlen s hs]; exact hk) hj
  have terminal := Terminal53Caps.caps_offset_terminal_profile width rows hc b hb
`;
for(let t=37;t<=53;t++){const k=widths[t],depth=t<=48?4:t<=52?3:2;
s+=`  have head${t} : headDigit ((Q ${t}).take ${k})∈headDomain ${t} := by
    unfold headDigit
    rw [crop ${t} ${k} 0 (by decide) (by omega) (by decide)]
    have original := caps_head_domain width rows hc (b+${t})
      (by rcases hb with rfl | rfl | rfl <;> omega)
    change (Q ${t}).getD 0 0∈headDomain (b+${t}) at original
    have ports : headDomain (b+${t})=headDomain ${t} := by
      rcases hb with rfl | rfl | rfl <;> decide
    rw [ports] at original
    exact original
`;
if(t>=45)s+=`  have term${t} : ((Q ${t}).take ${k}).take ${depth}∈Terminal53.terminalDomain ${t} := by
    simpa using terminal ${t} (by decide) (by decide)
`;
if(t===45)s+=`  have exact45 : ((Q 45).take ${k}).take 4=[4,5,12,14] := by
    simpa using h45
`;
if(t===53)s+=`  have not6 : ((Q 53).take ${k}).getD 2 0≠6 := by
    rw [crop 53 ${k} 2 (by decide) (by omega) (by decide)]
    exact h53
`;
const term=t<45?"true":`decide (((Q ${t}).take ${k}).take ${depth}∈Terminal53.terminalDomain ${t})`;
const cut=t===45?`decide (((Q 45).take ${k}).take 4=[4,5,12,14])`:"true";
const no6=t===53?`decide (((Q 53).take ${k}).getD 2 0≠6)`:"true";
const evidence=t<45?`head${t}`:t===45?`And.intro (And.intro head45 term45) exact45`:t===53?`And.intro (And.intro head53 term53) not6`:`And.intro head${t} term${t}`;
s+=`  have guard${t} : targetGuard ${t} ((Q ${t}).take ${k})=true := by
    change decide (headDigit ((Q ${t}).take ${k})∈headDomain ${t}) &&
      ${term} && ${cut} && ${no6}=true
    simpa only [Bool.and_true,Bool.and_eq_true,decide_eq_true_eq] using
      (${evidence})
`;
}
s+=`  have reach36 : (Q 36).take 8∈at36 d := by
    rw [h36]
    exact contains_mem _ _ (seedCover d)
`;
for(let t=36;t<53;t++){const k=widths[t],kn=widths[t+1];s+=`  have reach${t+1} : (Q ${t+1}).take ${kn}∈at${t+1} d := by
    exact caps_tree_forward_mem width rows hc b hb ${t} (by decide)
      ${k} (by decide) (by omega) (at${t} d) (tree${t+1} d) (targetGuard ${t+1})
      reach${t} guard${t+1} (step${t} d)
`;}
s+=`  have final := of_decide_eq_true (List.all_eq_true.mp (finalProfile d) _ reach53)
  have pair := Terminal53CarryDomain.caps_phase53_pair_domain width rows hc b hb
  have pair3 : (((Q 53).take 3).getD 1 0,((Q 53).take 3).getD 2 0)∈
      Terminal53CarryDomain.pairDomain := by
    rw [crop 53 3 1 (by decide) (by omega) (by decide),
      crop 53 3 2 (by decide) (by omega) (by decide)]
    exact pair
  have seven := final.2.2 pair3
  rw [crop 53 3 1 (by decide) (by omega) (by decide),
    crop 53 3 2 (by decide) (by omega) (by decide)] at seven
  refine ⟨final.1,?_,seven⟩
  intro h7
  have low := final.2.1 h7
  rw [crop 53 3 1 (by decide) (by omega) (by decide)] at low
  exact low

theorem caps_phase20_low_twelve_zero_eighth_profile${hypotheses} :
    (rows.getD (b+36) []).getD 7 0∈[7,8,17] ∧
    ((rows.getD (b+36) []).getD 7 0=7 →
      (rows.getD (b+53) []).getD 1 0=10) ∧
    ((rows.getD (b+53) []).getD 1 0,
      (rows.getD (b+53) []).getD 2 0)∈
        [(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)] := by
  have old := Terminal20TwelvePhase36Sixth.caps_phase20_low_twelve_phase36_sixth
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  have forced := Terminal20TwelvePhase36FifteenForced.caps_phase20_low_twelve_phase36_fifteen_forced
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  have later := Terminal20TwelvePhase45Survivor.caps_phase20_low_twelve_phase45_survivor
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  let Q := rows.getD (b+36) []
  have hlen : Q.length=width :=
    (caps_head_data width rows hc (b+36)
      (by rcases hb with rfl | rfl | rfl <;> omega)).source_length
  have crop (j : Nat) (hj : j<8) : (Q.take 8).getD j 0=Q.getD j 0 :=
    (retainedLowTenth% getD_take_before) Q 8 j (by rw [hlen]; omega) hj
  have hs : (Q.take 8).getD 5 0=15 := by
    rw [crop 5 (by decide)]
    exact forced.1
  have ht : (Q.take 8).getD 6 0=0 := by
    rw [crop 6 (by decide)]
    exact later.1
  have cover := of_decide_eq_true (List.all_eq_true.mp savedSourceCover _ old.1)
  obtain ⟨d,hd⟩ := cover hs ht
  have hu : (Q.take 8).getD 7 0=label d :=
    congrArg (fun q : List Nat => q.getD 7 0) hd
  rw [crop 7 (by decide)] at hu
  have result := caps_phase36_zero_eighth_profile width rows hc b hb (by omega)
    d hd later.2.1 later.2.2.2
  rw [← hu] at result
  exact result

#print axioms caps_phase36_zero_eighth_profile
#print axioms caps_phase20_low_twelve_zero_eighth_profile
end W20ScalarT240.Terminal20TwelveZeroEighthProfile
`;return s;}
