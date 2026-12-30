export default function generateFifthActual(oldActual,originalHypotheses) {
 const A="(rows.getD (b+45) [])",B="(rows.getD (b+53) [])";
 const conclusion=`    9≤${A}.getD 4 0 ∧ ${A}.getD 4 0≤18 ∧
    (${B}.getD 1 0=14 ↔ ${A}.getD 4 0=13 ∨ ${A}.getD 4 0=18) ∧
    (${B}.getD 1 0,${B}.getD 2 0)∈
      [(10,2),(10,4),(10,5),(10,7),(14,10),(14,11),(14,12)] ∧
    (${A}.getD 4 0=9 → ${B}.getD 2 0∈[2,4,5]) ∧
    (${A}.getD 4 0=15 → ${B}.getD 2 0∈[2,5,7])`;
 const common=oldActual.slice(oldActual.indexOf("  have hlen (s : Nat)"),oldActual.indexOf("  have terminal :="));
 let heads=oldActual.slice(oldActual.indexOf("  have head46"),oldActual.indexOf("  have guard53"));
 heads=heads.replaceAll(" && true && true=true"," && true=true");
 const transport=oldActual.slice(oldActual.indexOf("  have reach46"),oldActual.indexOf("  have final :="));
 if(!common.startsWith("  have hlen")||!heads.startsWith("  have head46")||(transport.match(/caps_tree_forward_mem/g)||[]).length!==8)throw Error("source anchors");
 let s=`import P196.W20ScalarT240.Terminal45TwelveFourteenFifthTrees
import P196.W20ScalarT240.Terminal45TwelveFourteenCut
import P196.W20ScalarT240.Terminal20TwelvePhase45Survivor
import P196.W20ScalarT240.Tail

namespace W20ScalarT240.Terminal45TwelveFourteenFifthProfile
open ExceptionalPrefix PrefixWindow45 PrefixTreeMembership JointChargeSupport
open Terminal45TwelveFourteenFifthTrees
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem caps_phase45_twelve_fourteen_width_five
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).take 4=[4,5,12,14]) : 5≤width := by
  have hw4 := caps_width_four width rows hc
  have different : width≠4 := by
    intro hw
    subst width
    have ht : b+45<240 := by rcases hb with rfl | rfl | rfl <;> decide
    have hlen : (rows.getD (b+45) []).length=4 :=
      (caps_head_data 4 rows hc (b+45) ht).source_length
    have full : (rows.getD (b+45) []).take 4=rows.getD (b+45) [] := by
      simpa only [hlen] using List.take_length (rows.getD (b+45) [])
    have value : (rows.getD (b+45) []).getD 3 0=14 :=
      congrArg (fun q : List Nat => q.getD 3 0) (full.symm.trans h45)
    have tail := caps_scalar_tail 4 rows hc (b+45) ht
    change (rows.getD (b+45) []).getD 3 0=scalar (b+45) at tail
    have notScalar : (14 : Nat)≠scalar (b+45) := by
      rcases hb with rfl | rfl | rfl <;> decide
    exact notScalar (value.symm.trans tail)
  omega

theorem caps_phase45_twelve_fourteen_fifth_profile
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)
    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160)
    (h45 : (rows.getD (b+45) []).take 4=[4,5,12,14]) :
${conclusion} := by
  let Q (s : Nat) := rows.getD (b+s) []
  let X := (Q 45).getD 4 0
  have hw5 := caps_phase45_twelve_fourteen_width_five width rows hc b hb h45
  have h53 := Terminal45TwelveFourteenCut.caps_phase45_twelve_fourteen_third53_ne_six
    width rows hc b hb h45
${common}  change (Q 45).take 4=[4,5,12,14] at h45
  have p45 : (Q 45).take 5=[4,5,12,14,X] := by
    simpa only [h45] using Terminal20ThreeFiveFourteenLowCoreSupport.take_succ_getD (Q 45) 4
      (by rw [hlen 45 (by decide)]; omega)
  have edge45 := caps_window_partial_edge width rows hc b hb 45 (by decide)
    5 (by decide) hw5
  have bounds45 := Terminal20ThreeFiveFourteenLowCoreSupport.partial_bounds _ _ _ _ edge45
  have hxmem : X∈(Q 45).take 5 := by rw [p45]; simp
  have hx : X≤18 := bounds45.1 X hxmem
  let d : Fin 19 := ⟨X,Nat.lt_succ_of_le hx⟩
  have terminal := Terminal53Caps.caps_offset_terminal_profile width rows hc b hb
${heads}  have pair := Terminal53CarryDomain.caps_phase53_pair_domain width rows hc b hb
  have pair3 : (((Q 53).take 3).getD 1 0,((Q 53).take 3).getD 2 0)∈
      Terminal53CarryDomain.pairDomain := by
    rw [crop 53 3 1 (by decide) (by omega) (by decide),
      crop 53 3 2 (by decide) (by omega) (by decide)]
    exact pair
  have guard53 : targetGuard 53 ((Q 53).take 3)=true := by
    change decide (headDigit ((Q 53).take 3)∈headDomain 53) &&
      decide (((Q 53).take 3).take 2∈Terminal53.terminalDomain 53) &&
      decide (((Q 53).take 3).getD 2 0≠6 ∧
        (((Q 53).take 3).getD 1 0,((Q 53).take 3).getD 2 0)∈
          Terminal53CarryDomain.pairDomain)=true
    simpa only [Bool.and_eq_true,decide_eq_true_eq] using
      (And.intro (And.intro head53 term53) (And.intro not6 pair3))
  have reach45 : (Q 45).take 5∈at45 d := by
    rw [p45]
    exact contains_mem _ _ (seedCover d)
${transport}  have final := of_decide_eq_true (List.all_eq_true.mp (finalProfile d) _ reach53)
  rw [crop 53 3 1 (by decide) (by omega) (by decide),
    crop 53 3 2 (by decide) (by omega) (by decide)] at final
  exact final

theorem caps_phase20_low_twelve_phase45_fifth_profile${originalHypotheses} :
${conclusion} := by
  have later := Terminal20TwelvePhase45Survivor.caps_phase20_low_twelve_phase45_survivor
    width rows hc b hb hw11 h20 hA hB hC hD h18 hN h21 h27 h36
  exact caps_phase45_twelve_fourteen_fifth_profile width rows hc b hb later.2.1

#print axioms caps_phase45_twelve_fourteen_width_five
#print axioms caps_phase45_twelve_fourteen_fifth_profile
#print axioms caps_phase20_low_twelve_phase45_fifth_profile
end W20ScalarT240.Terminal45TwelveFourteenFifthProfile
`;
 return s;
};
