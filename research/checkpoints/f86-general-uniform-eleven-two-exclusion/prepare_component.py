from pathlib import Path
import ast,json,re
R=Path(__file__).resolve().parent
old=Path('/workspace/scratch/uniform-future-nine-two-obstruction-0001/FutureNineTwoObstruction.lean').read_text()
helpers=old[old.index('private theorem row_bit'):old.index('theorem zero_predecessor_two_row_impossible')]
h=old.split('theorem zero_predecessor_two_row_impossible',1)[1].split(' := by',1)[0]
h=h.replace('(P U : Nat → Nat) (W L i : Nat)','(U : Nat → Nat) (L i : Nat)').replace('(hP : Admissible W P) ','').replace('(hLW : L = W + 1) (hi : i + 1 < W)','(hi : i + 1 < L)').replace('    (hGrowP : carry P W = 1)\n','').replace('    (hPU : ∀ j, j < W + 1 → nextColumns P W j = U j)\n','').replace('(hPi : P i = 0) ','')
assert h.endswith(': False');h=h[:-len(': False')]+':\n    11 ≤ U (i + 1)'
lower_header='theorem two_six_fourteen_next_u_lower'+h
rest='  have ulNext :'+old.split('  have ulNext :',1)[1].split('\n#print axioms',1)[0].rstrip()
lower=lower_header+' := by\n  have future := frame_next_support_and_nine_preservation (Q U L) L i\n    hQ hB hi hQ1 hB0 hC0 hsmall hFrame\n  have bad : ¬ U (i + 1) ≤ 10 := by\n    intro uUpper\n'+''.join('  '+x+'\n' for x in rest.splitlines())+'  omega\n'
phase=Path('/workspace/scratch/root64-uniform-nine-phase-transitions/UniformNinePhaseTransitions.lean').read_text()
h=phase.split('theorem same_sixteen_predecessor_preserves_run_frame',1)[1].split(' := by',1)[0]
h=h.rsplit(' :\n',1)[0]+' :\n    U (i + 1) ≠ 2';h=h.replace('(hPi : P i = 16)','(hPi : P i = 11)')
main_header='theorem same_eleven_predecessor_not_two'+h
scalar='''
private theorem eleven_two_port_scalar (p k n : Nat)
    (hp : p ≤ 18) (hn : n ≤ 1)
    (hk : k = (p + n) / 10) (hu : 2 = (p + 1) % 10 + 1 + k) :
    (p = 0 ∧ k = 0) ∨ (p = 9 ∧ k = 1 ∧ n = 1) := by
  have kc : k = 0 ∨ k = 1 := by omega
  rcases kc with rfl | rfl
  · exact Or.inl ⟨by omega, rfl⟩
  · have p9 : p = 9 := by omega
    exact Or.inr ⟨p9, rfl, by omega⟩
'''
main_body=''' := by
  intro hTwo
  have rows := same_run_frame_next_rows U L i hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hRun
  have state : T U L (i + 1) = 6 ∧ R U L (i + 1) = 14 ∧ Q U L (i + 1) = 9 ∧
      carry U (L - (i + 2)) = 1 ∧ carry (T U L) (L - (i + 2)) = 1 ∧
      carry (R U L) (L - (i + 2)) = 1 := by
    rcases rows.1 with a | a | a | a | a | a | a
    · have wrong := a.1; omega
    · obtain ⟨_, t6, r14, q9, uh1, th1, rh1⟩ := a
      exact ⟨t6, r14, q9, uh1, th1, rh1⟩
    · have wrong := a.1; omega
    · have wrong := a.1; omega
    · have wrong := a.1; omega
    · have wrong := a.1; omega
    · have wrong := a.1; omega
  obtain ⟨ui, ti, ri, uli, tli, rli, _, _, _, frame⟩ := hRun
  have nextFrame := (frame_next_support_and_nine_preservation (Q U L) L i
    hQ hB (by omega) hQ1 hB0 hC0 hsmall frame).2 state.2.2.1
  have ulNext : carry U (i + 1) = 1 := by rw [row_low U i, ui, uli]
  have tlNext : carry (T U L) (i + 1) = 1 := by rw [row_low (T U L) i, ti, tli]
  have rlNext : carry (R U L) (i + 1) = 0 := by rw [row_low (R U L) i, ri, rli]
  have lower := two_six_fourteen_next_u_lower U L (i + 1) hU hT hR hQ hB (by omega)
    hU0 hT0 hR0 hQ1 hB0 hC0 hsmall hTwo state.1 state.2.1 ulNext tlNext rlNext
    state.2.2.2.1 state.2.2.2.2.1 state.2.2.2.2.2 nextFrame
  have lowP : carry P (i + 1) = 1 := by
    have bit := row_bit P W i hP (by omega)
    rw [row_low P i, hPi]
    omega
  have backP : carry P (W - (i + 1)) =
      (P (i + 1) + carry P (W - (i + 2))) / 10 := row_high P W (i + 1) hP hi
  have emitU : 2 = (P (i + 1) + 1) % 10 + 1 + carry P (W - (i + 1)) := by
    have he := row_grow P W i hP hi hGrowP
    rw [hPU (i + 1) (by omega), hTwo, lowP, hPi] at he
    have bit := row_bit P W (W - (i + 1)) hP (Nat.sub_le _ _)
    have hm : (11 + carry P (W - (i + 1))) % 10 = 1 + carry P (W - (i + 1)) := by omega
    rw [hm] at he
    simpa only [Nat.add_assoc] using he
  have ports := eleven_two_port_scalar (P (i + 1)) (carry P (W - (i + 1)))
    (carry P (W - (i + 2))) (hP.2.2.1 (i + 1) hi)
    (row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)) backP emitU
  have upper : U (i + 2) ≤ 10 := by
    by_cases interior : i + 2 < W
    · have he := row_grow P W (i + 1) hP interior hGrowP
      change nextColumns P W (i + 2) = (P (i + 2) + carry P (i + 2)) % 10 +
        (P (i + 1) + carry P (W - (i + 2))) % 10 at he
      rw [hPU (i + 2) (by omega)] at he
      have digit := Nat.mod_lt (P (i + 2) + carry P (i + 2)) (by decide : 0 < 10)
      rcases ports with ⟨p0, _⟩ | ⟨p9, _, n1⟩
      · have nextLow : carry P (i + 2) = 0 := by
          have e := row_low P (i + 1)
          rw [p0, lowP] at e
          exact e
        have bit := row_bit P W (W - (i + 2)) hP (Nat.sub_le _ _)
        rw [p0, nextLow] at he
        omega
      · have nextLow : carry P (i + 2) = 1 := by
          have e := row_low P (i + 1)
          rw [p9, lowP] at e
          exact e
        rw [p9, nextLow, n1] at he
        omega
    · have edge : i + 2 = W := by omega
      have emitted : nextColumns P W W = 1 + output P 0 := by
        simp [nextColumns, hGrowP, columnSum, reflected, extended, show 0 < W by omega]
      have joined := hPU W (by omega)
      have digit := output_bounded P 0
      rw [edge]
      omega
  have lower' : 11 ≤ U (i + 2) := by simpa only [Nat.add_assoc] using lower
  omega
'''
prefix='''import UniformNineEntry

namespace P196.Research.UniformElevenTwoExclusion
open DecimalDigits FoldedDecimal Lychrel196
open P196.Research.SeventeenOneHistory24
open P196.Research.FutureNineFrame P196.Research.FutureNineSevenTransition
open P196.Research.UniformNineEntry
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 2048
set_option maxHeartbeats 8000000

'''
source=prefix+helpers+lower+scalar+'\n'+main_header+main_body+'\n#print axioms two_six_fourteen_next_u_lower\n#print axioms same_eleven_predecessor_not_two\nend P196.Research.UniformElevenTwoExclusion\n'
(R/'UniformElevenTwoExclusion.lean').write_text(source)
frame='(Q U L i = 9 ∧ carry (Q U L) i = 0 ∧ carry (Q U L) (L - i) = 1 ∧ nextColumns (Q U L) L i = 9 ∧ carry (nextColumns (Q U L) L) i = 1 ∧ carry (nextColumns (nextColumns (Q U L) L) (L + 1)) i = 0)'
run='(U i = 9 ∧ T U L i = 9 ∧ R U L i = 9 ∧ carry U i = 1 ∧ carry (T U L) i = 1 ∧ carry (R U L) i = 0 ∧ carry U (L - (i + 1)) = 0 ∧ carry (T U L) (L - (i + 1)) = 0 ∧ carry (R U L) (L - (i + 1)) = 1 ∧ '+frame+')'
audit='import UniformElevenTwoExclusion\nnamespace P196.Research.UniformElevenTwoExclusionAudit\nopen DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.UniformElevenTwoExclusion\nset_option autoImplicit false\nset_option Elab.async false\n';headers={}
for h in [lower_header,main_header]:
 name=h.split()[1];args=[a for v in re.findall(r'\(([A-Za-z][A-Za-z0-9_]*(?: [A-Za-z][A-Za-z0-9_]*)*) :',h) for a in v.split()]
 headers[name]={'header':h,'argument_names':args};literal=h.replace('theorem '+name,'example',1).replace('RunFrame U L i',run).replace('Frame (Q U L) L i',frame)
 audit+='\n'+literal+' := by\n  exact '+name+' '+' '.join(args)+'\n\n#print axioms '+name+'\n'
audit+='end P196.Research.UniformElevenTwoExclusionAudit\n';(R/'UniformElevenTwoExclusionAudit.lean').write_text(audit);(R/'PUBLIC_INTERFACES.json').write_text(json.dumps(headers,indent=2,ensure_ascii=False)+'\n')
base=Path('/workspace/scratch/root64-uniform-nine-entry/verify_three_stages.py').read_text();tree=ast.parse(base)
n=next(n for n in tree.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='dependency_objects' for t in n.targets));deps=ast.literal_eval(n.value);deps['/workspace/scratch/root64-uniform-nine-entry/UniformNineEntry.olean']='4176d6dbe92b39f1db4aaf366639e41609936d79491f88f43b1b1f7d6c01adeb'
base=base.replace(ast.get_source_segment(base,n),'dependency_objects = '+repr(deps)).replace("module = 'UniformNineEntry'","module = 'UniformElevenTwoExclusion'").replace("env['LEAN_PATH'] = os.pathsep.join([str(root), *[","env['LEAN_PATH'] = os.pathsep.join([str(root), *['/workspace/scratch/root64-uniform-nine-entry', ");base=re.sub(r'len\(groups\)\s*==\s*\d+','len(groups)==4',base)
(R/'verify_three_stages.py').write_text(base);(R/'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps,indent=2)+'\n')
print(json.dumps({'public_arguments':{k:len(v['argument_names']) for k,v in headers.items()},'dependency_objects':len(deps),'source_bytes':len(source.encode()),'audit_bytes':len(audit.encode())}))
