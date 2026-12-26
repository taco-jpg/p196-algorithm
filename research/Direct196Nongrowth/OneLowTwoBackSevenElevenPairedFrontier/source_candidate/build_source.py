from pathlib import Path
import json,re,importlib.util
P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_utils',P/'audit_utils.py');U=importlib.util.module_from_spec(spec);spec.loader.exec_module(U)
MODULE='P196.Direct196Nongrowth.OneLowTwoBackSevenElevenPairedFrontier'
PARENT='P196.Direct196Nongrowth.OneLowTwoBackSevenElevenBaseOneFrontier'
GENERIC='P196.Direct196Nongrowth.OneLowTwoBackBaseOnePairedFrontier'
SOURCE=MODULE.split('.')[-1]+'.lean.txt'
NAME='selected_eight_three_seven_eleven_paired_frontier'
PARENT_NAME='selected_eight_three_seven_eleven_base_one_frontier'
def read(n):return(P/n).read_text()
def write(n,s):(P/n).write_text(s)
def save(n,x):write(n,json.dumps(x,indent=2,ensure_ascii=False)+'\n')
def declaration(s,n):
 m=re.search(r'(?m)^(?:private )?theorem '+re.escape(n)+r'\b',s);assert m,n
 tail=s[m.start():];end=re.search(r'\n(?=(?:private theorem|theorem|def|end|#print)\b)',tail)
 return tail[:end.start()+1] if end else tail
def main():
 parent=read('context/Parent.lean.txt');typ=U.theorem(parent,PARENT_NAME);args,parent_result=U.split_type(typ);names=U.binders(args)
 opens=re.findall(r'(?m)^open .+$',parent)+['open '+PARENT,'open '+GENERIC]
 header='import '+PARENT+'\nimport '+GENERIC+'\n\n/- The entire original32 parent and all of its guards and witnesses remain.\n   The existing first digit supplies only u0=1; u1=7 remains conclusion-side. -/\nnamespace '+MODULE+'\n'+'\n'.join(opens)+'\n'+'\n'.join(re.findall(r'(?m)^set_option .+$',parent))+'\n\n';write('Header.lean.inc',header)
 helpers=['later_stop_positive','original_before_later_stop','prefix_start_before_later_stop'];private=''.join(declaration(parent,n) for n in helpers);write('CopiedHelpers.lean.inc',private)
 save('COPIED_HELPERS.json',{n:{'origin':'context/Parent.lean.txt','declaration':declaration(parent,n),'pin':U.pin(declaration(parent,n))} for n in helpers})
 public='theorem '+NAME+args+' :\n    SevenElevenPairedFrontierProgress e u E L start i selected := by\n'+read('SelectedProof.lean.inc');write('PublicSelected.lean.inc',public)
 fragments=['Header.lean.inc','Definitions.lean.inc','CopiedHelpers.lean.inc','PublicSelected.lean.inc'];source=''.join(read(n) for n in fragments)+'end '+MODULE+'\n';write(SOURCE,source)
 pc=json.loads(read('context/ParentConstruction.json'));gc=json.loads(read('context/GenericConstruction.json'))
 external={**pc['external_definitions'],**pc['own_definitions'],**gc['external_definitions'],**gc['own_definitions']};own=U.definitions(read('Definitions.lean.inc'));auditdefs,renamings=U.alpha_defs({**external,**own})
 actualtype=U.theorem(source,NAME);newargs,result=U.split_type(actualtype);assert newargs==args
 ea,ua=U.expand(args,auditdefs);er,ur=U.expand(result,auditdefs);expanded=ea+' :\n    '+er
 example='example'+expanded+' := by\n  exact '+MODULE+'.'+NAME+' '+' '.join(names)+'\n';audit='import '+MODULE+'\n\n'+'\n'.join(opens)+'\nopen '+MODULE+'\nset_option autoImplicit false\n\n'+example+'\n#print axioms '+MODULE+'.'+NAME+'\n';write('ImportedAudit.lean.txt',audit)
 ep={'name':NAME,'fully_qualified_name':MODULE+'.'+NAME,'argument_count':len(names),'argument_names':names,'source_type':actualtype,'expanded_type':expanded,'unfolded_definitions':list(dict.fromkeys(ua+ur)),'complete_audit_example':example}
 save('ENDPOINTS.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'imports':[PARENT,GENERIC],'full_endpoint_count':1,'endpoints':[ep],'status':'SOURCE_ONLY_NATIVE_PENDING'})
 save('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'source_fragments':fragments,'parent_arguments':args,'parent_argument_names':names,'parent_result':parent_result,'external_definitions':external,'own_definitions':own,'audit_definitions':auditdefs,'audit_local_binder_renamings':renamings})
 save('CONTEXT_MANIFEST.json',{str(f.relative_to(P/'context')):U.pin(f.read_text()) for f in sorted((P/'context').rglob('*')) if f.is_file()})
 save('PROVENANCE.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'parent_packet':'c31a4636c3f5d2c936df54e4484a91dd52477542','parent_transfer_manifest':'91afeb2b6aa779e909804d429dfe9eedad3a9707','generic_packet':'0e491691dac6c6ddb4cfc124c65c9ffc7a955e98','prefix_export_packet':'88baefb04a7df65b19bb73b0446ac1610184cc3f','new_domain_hypotheses':0,'exact_initial_premise':'hFirst : u 0=1','conclusion_guard_retained':'u 1=7','same_indices':['start','i','selected','currentStop','pairedN'],'actions':{'native':0,'provider_original':0,'ref_main':0,'new_scalar_table':0,'acceptance_claim':False}})
 write('PROOF.md','# Whole original32 caller with paired endpoint return\n\nThe original32 arguments are byte-identical to the retained c31a parent. The entire previous conclusion is the first field. A universal refinement uses the same exported currentStop and its existing position, frame and row facts.\n\nThe original hFirst provides u0=1 only. The u1=7 premise remains an explicit conclusion-side guard, along with the original U4/U7/U7/strict-U4 controlled return. The caller restricts the same Q9 prefix and calls the new25-argument generic composition once. It discharges only u0=1 and introduces no domain premise, room premise or carry premise.\n\nThe generic result retains the complete old return, a single stronger paired stop, its ordered earlier records, both strict/equality alternatives and both distance decreases. If selected=E the returned stop is strict by actual proven room. Existing parent equality exits and unhandled arms remain unchanged.\n\nAll new modules remain source-only pending independent/native verification. This consumer runs no finite search, scalar classifier, native compiler, provider acquisition or ref mutation.\n')
 print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'arguments':len(names)}))
if __name__=='__main__':main()
