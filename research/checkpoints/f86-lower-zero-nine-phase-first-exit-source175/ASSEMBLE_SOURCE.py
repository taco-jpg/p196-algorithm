from pathlib import Path
import json,re,shutil
R=Path(__file__).resolve().parent;P=R/'packet';PARENT=Path('/workspace/scratch/uniform-lower-four-return-successor-0001/packet')
shutil.copyfile(PARENT/'SOURCE_ASSEMBLY_UTILS.py',R/'SOURCE_ASSEMBLY_UTILS.py')
from SOURCE_ASSEMBLY_UTILS import declaration,fingerprint,literal
GENERICS=['same_zero_nine_phase_successor','same_zero_nine_phase_first_exit']
ACTUAL='same_u26_nine_one_fourteen_lower_zero_nine_phase_first_exit'
PN='same_u26_nine_one_fourteen_lower_four_return_successor'
NS='P196.Research.LowerZeroNinePhaseExit'
ps=(PARENT/'LowerFourReturnSuccessor.lean').read_text();pa=(PARENT/'LowerFourReturnSuccessorAudit.lean').read_text()
pm=json.loads((PARENT/'SOURCE_CONSTRUCTION.json').read_text());pd=declaration(ps,PN);pl=declaration(pa,'literal_'+PN)
definitions=(R/'PHASE_AND_FINITE_EXIT.lean.txt').read_text()
phase_body=definitions.split('def ZeroNinePhase ',1)[1].split(': Prop :=\n',1)[1].split('\ndef ZeroNineExit ',1)[0].strip()
exit_body=definitions.split('def ZeroNineExit ',1)[1].split(': Prop :=\n',1)[1].split('\nprivate theorem bounded_phase_exit',1)[0].strip()
def expand(text):
 for name,body in [('ZeroNinePhase',phase_body),('ZeroNineExit',exit_body)]:
  def replacement(match):
   idx=match.group(1)
   return '('+re.sub(r'\bi\b',lambda _:idx,body)+')'
  text=re.sub(r'\b'+name+r' A P U V W L (\([^()]+\)|[A-Za-z0-9_]+)',replacement,text)
 assert not re.search(r'\b(?:ZeroNinePhase|ZeroNineExit)\b',text)
 return literal(text)
generic=(R/'GENERIC_PHASE_PROOFS.lean.txt').read_text();scalars=(R/'SCALAR_SUPPLIERS.lean.txt').read_text()
copies=pm['copied_private_helpers']['whole_source_span']
header=ps[:ps.index('private theorem row_bit')].replace('import LowerLargeExitSupport\n','import LowerFourReturnSuccessor\n',1).replace('namespace P196.Research.LowerFourReturnSuccessor','namespace '+NS,1)+'open P196.Research.LowerFourReturnSuccessor\n\n'
extra='(41 < j → base = 4 → U (j + 1) = 4 → U (j + 2) = 9 →\n        ∃ k, j + 2 < k ∧ k < V ∧\n          (∀ n, j + 2 ≤ n → n < k → ZeroNinePhase A P U V W L n) ∧\n          ZeroNineExit A P U V W L k)'
extension=pm['new_witness_extension']+' ∧\n        '+extra
args=' '.join(pd['args'])
body=(R/'ACTUAL_PROOF.lean.txt').read_text().replace('@PARENT_APPLICATION@','P196.Research.LowerFourReturnSuccessor.'+PN+' '+args)
source=header+copies+scalars+'\n'+definitions+'\n'+generic+'\ntheorem '+ACTUAL+pd['telescope']+':\n    ('+pd['conclusion']+') ∧\n    ('+extension+') := by\n'+body+'\n'
source+=''.join('#print axioms '+n+'\n' for n in GENERICS+[ACTUAL])+'end '+NS+'\n'
ah=pa[:pa.index('theorem literal_same_four_zero_matched_five_successor')]
ah=ah.replace('import LowerFourReturnSuccessor\n','import LowerZeroNinePhaseExit\n',1)+'open '+NS+'\n\n'
audit=ah
interfaces={}
for name in GENERICS:
 d=declaration(generic,name);interfaces[name]={'telescope':d['telescope'],'args':d['args'],'conclusion':d['conclusion'],'literal_telescope':expand(d['telescope']),'literal_conclusion':expand(d['conclusion'])}
 audit+='theorem literal_'+name+expand(d['telescope'])+':\n    '+expand(d['conclusion'])+' := by\n'
 audit+='  simpa only [ZeroNinePhase, ZeroNineExit, Matched, LowerMismatch] using ('+name+' '+' '.join(d['args'])+')\n\n'
audit+='theorem literal_'+ACTUAL+pd['telescope']+':\n    ('+pl['conclusion']+') ∧\n    ('+expand(extension)+') := by\n'
audit+=('  simpa only [ZeroNinePhase, ZeroNineExit, Matched, LowerMismatch, UpperMismatch, FourteenNextValues,\n'
 '    FourteenAncestorRows, FourteenFilteredRows, FourteenWrapRows, HighExitBad,\n'
 '    UpperFiveRows, UpperFiveHighProfiles, EightMatchedPorts, UpperTenNextValues,\n'
 '    ElevenZeroProfiles] using ('+ACTUAL+' '+args+')\n\n')
audit+=''.join('#print axioms literal_'+n+'\n' for n in GENERICS+[ACTUAL])
P.mkdir(parents=True,exist_ok=True);(P/'LowerZeroNinePhaseExit.lean').write_text(source);(P/'LowerZeroNinePhaseExitAudit.lean').write_text(audit)
metadata={'schema':1,'status':'SOURCE_ONLY_UNCOMPILED','source':fingerprint(source),'audit':fingerprint(audit),'actual_arguments':pd['args'],'actual_telescope':pd['telescope'],'generic_interfaces':interfaces,
 'phase_body':phase_body,'exit_body':exit_body,'parent_source_conclusion':pd['conclusion'],'parent_literal_conclusion':pl['conclusion'],
 'parent_witness_extension':pm['new_witness_extension'],'new_witness_extension':extension,'new_literal_witness_extension':expand(extension),'new_guarded_consequence':extra,
 'copied_private_helpers':pm['copied_private_helpers'],'same_selected_j_base_run':True,'all_eight_guards_retained':True,'entire_parent_retained':True,
 'additional_public_premises':[],'generic_phase_arguments':len(interfaces[GENERICS[0]]['args']),'generic_first_exit_arguments':len(interfaces[GENERICS[1]]['args']),
 'initial_secondary_index':'j+2','secondary_first_exit_index':'k','secondary_exit_U_values':[14,17,18],
 'terminal_lower_mismatch_retained':True,'phase_bases':[4,5],'next_nine_base':'9-base','low_C_premise_added':False,
 'parent_candidate':'bbaa88b8246d9e11b2ea4f163496fb0cba9e415f','parent_readback':'f9ffb7223c68cf70a3a0d5dd154f19c80d7b8682',
 'parent_review_pending':True,'native_calls':0,'old_suites_rerun':0,'global_closure':False,'P196':'UNDECIDED'}
(P/'SOURCE_CONSTRUCTION.json').write_text(json.dumps(metadata,indent=2)+'\n')
print(json.dumps({'source':metadata['source'],'audit':metadata['audit'],'arities':[metadata['generic_phase_arguments'],metadata['generic_first_exit_arguments'],len(pd['args'])],'native_calls':0}))
