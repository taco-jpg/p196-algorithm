from pathlib import Path
import re,ast
r=Path(__file__).resolve().parent
ports=Path('/workspace/scratch/uniform-nine-matched-ancestor-ports-0001/NineMatchedAncestorPorts.lean').read_text();ms=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def)\s+(\w+)',ports));ds={m.group(1):ports[m.start():ms[i+1].start()if i+1<len(ms)else len(ports)].rstrip()for i,m in enumerate(ms)}
lower=Path('/workspace/scratch/uniform-two-lower-mismatch-0001/TwoLowerMismatchTransition.lean').read_text();k=lower.index('theorem same_two_lower_mismatch_returns_match');e=lower.index('    (hAi :',k);common=lower[k:e].replace('same_two_lower_mismatch_returns_match','same_sixteen_base_six_returns_eleven')
s='''import TwoLowerMismatchTransition
import UniformNinePhaseTransitions

namespace P196.Research.LowerMismatchBaseSixReturn
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.NineMatchedAncestorPorts P196.Research.FutureNineTwoTransition
open P196.Research.UniformNinePhaseTransitions P196.Research.TwoLowerMismatchTransition
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
s+='\n\n'.join(ds[n]for n in ['row_bit','row_high'])+'\n\n'+common+'''    (hPi : P i = 16) (hRun : RunFrame U L i) (hMatch : Matched A V i 6) :
    RunFrame U L (i + 1) ∧ P (i + 1) = 11 ∧ carry P (i + 1) = 1 ∧
    Matched A V (i + 1) 5 := by
  obtain ⟨nextRun, values, lowP⟩ := same_sixteen_predecessor_preserves_run_frame
    P U W L i hP hU hT hR hQ hB hLW (by omega) hGrowP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hPi hRun
  have transfer := same_matched_ancestor_transfer A P V i 6 hA hi hGrowA hAP (by decide) hMatch
  have backA : carry A (V - (i + 1)) =
      (A (i + 1) + carry A (V - (i + 2))) / 10 := row_high A V (i + 1) hA hi
  have deltaBit := row_bit A V (V - (i + 2)) hA (Nat.sub_le _ _)
  rcases transfer with normal | leftWrap | rightWrap
  · obtain ⟨balance, lowA⟩ := normal
    rcases values with p2 | p11
    · omega
    · exact ⟨nextRun, p11, lowP, by omega, lowA⟩
  · obtain ⟨_, _, _, _, _, pbase⟩ := leftWrap
    rcases values with p2 | p11 <;> omega
  · obtain ⟨_, _, _, _, _, pbase⟩ := rightWrap
    rcases values with p2 | p11 <;> omega

'''
s+=common.replace('same_sixteen_base_six_returns_eleven','same_lower_mismatch_nine_returns_eleven_in_two').replace('(hi : i + 1 < V)','(hi : i + 2 < V)')+'''    (hAi : A i = 9) (hAl : carry A (i + 1) = 1)
    (hAh : carry A (V - (i + 1)) = 0)
    (hPi : P i = 2) (hRun : RunFrame U L i) (hNextNine : U (i + 1) = 9) :
    RunFrame U L (i + 2) ∧ P (i + 2) = 11 ∧ carry P (i + 2) = 1 ∧
    Matched A V (i + 2) 5 := by
  obtain ⟨_, _, _, _, _, _, nine⟩ := same_two_lower_mismatch_returns_match
    A P U V W L i hA hP hU hT hR hQ hB hWV hLW (by omega) hGrowA hGrowP hAP hPU
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hAi hAl hAh hPi hRun
  obtain ⟨p16, matched6, nextRun⟩ := nine hNextNine
  exact same_sixteen_base_six_returns_eleven A P U V W L (i + 1) hA hP hU hT hR hQ hB
    hWV hLW hi hGrowA hGrowP hAP hPU hU0 hT0 hR0 hQ1 hB0 hC0 hsmall p16 nextRun matched6

#print axioms same_sixteen_base_six_returns_eleven
#print axioms same_lower_mismatch_nine_returns_eleven_in_two
end P196.Research.LowerMismatchBaseSixReturn
'''
(r/'LowerMismatchBaseSixReturn.lean').write_text(s)
p=Path('/workspace/scratch/uniform-two-lower-mismatch-0001/prepare_audit.py').read_text().replace("module='TwoLowerMismatchTransition'","module='LowerMismatchBaseSixReturn'").replace('open P196.Research.TwoLowerMismatchTransition\\nset_option','open P196.Research.LowerMismatchBaseSixReturn\\nset_option');(r/'prepare_audit.py').write_text(p)
d=Path('/workspace/scratch/uniform-two-lower-mismatch-0001/verify_three_stages.py').read_text().replace("module = 'TwoLowerMismatchTransition'","module = 'LowerMismatchBaseSixReturn'")
old=re.search(r'(?m)^dependency_objects = (.*)$',d).group(1);deps=ast.literal_eval(old);deps={'/workspace/scratch/uniform-two-lower-mismatch-0001/TwoLowerMismatchTransition.olean':'54f6409bade733c15a4d6853b050ab1169a77911b476bab384dd81b56eb90ca2','/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.olean':'e135c335b65541e869ee1b05a63698fb1f205b65aaae0e44b1336461c1ca62fc',**deps}
deps['/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.olean']='e135c335b65541e869ee1b05a63698fb1f205b65aaae0e44b1336461c1ca62fc'
d=d.replace('dependency_objects = '+old,'dependency_objects = '+repr(deps)).replace("str(root), *['/workspace/scratch/uniform-future-nine-four-transition-0001'","str(root), *['/workspace/scratch/uniform-two-lower-mismatch-0001', '/workspace/scratch/root64-uniform-nine-phase-transitions', '/workspace/scratch/uniform-future-nine-four-transition-0001'").replace('len(groups)==2','len(groups)==4');(r/'verify_three_stages.py').write_text(d)
print('source',len(s.encode()))
