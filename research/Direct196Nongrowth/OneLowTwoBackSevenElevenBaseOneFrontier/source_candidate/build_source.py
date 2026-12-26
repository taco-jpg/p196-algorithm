from pathlib import Path
import json,re,importlib.util

P=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('audit_utils',P/'audit_utils.py')
U=importlib.util.module_from_spec(spec);spec.loader.exec_module(U)
MODULE='P196.Direct196Nongrowth.OneLowTwoBackSevenElevenBaseOneFrontier'
PARENT='P196.Direct196Nongrowth.OneLowTwoBackSevenElevenBaseOneStop'
GENERIC='P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopFrontier'
ENDPOINT='selected_eight_three_seven_eleven_base_one_frontier'
PARENT_ENDPOINT='selected_eight_three_seven_eleven_base_one_stop'
def read(n):return (P/n).read_text()
def write(n,s):(P/n).write_text(s)
def jsave(n,x):write(n,json.dumps(x,ensure_ascii=False,indent=2)+'\n')

def main():
 parent=read('context/FiniteCorridor.lean.txt')
 typ=U.theorem(parent,PARENT_ENDPOINT);args,result=U.split_type(typ);names=U.binders(args)
 opens=re.findall(r'(?m)^open .+$',parent)
 for new in ['open '+PARENT,'open '+GENERIC,'open P196.Direct196Nongrowth.OneLowTwoBackBaseOneStopReturn','open P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture','open P196.Direct196Nongrowth.OneLowTwoBackOddDeparture','open P196.Direct196Nongrowth.OneLowTwoBackOddFourFourNine','open P196.Direct196Nongrowth.OneLowTwoBackOddSevenEight','open P196.Direct196Nongrowth.OneLowTwoBackOddSevenCorridor']:
  if new not in opens:opens.append(new)
 options='\n'.join(re.findall(r'(?m)^set_option .+$',parent))
 header='import '+PARENT+'\nimport '+GENERIC+'\n\n/- The original caller and every finite-return arm are retained.\n   Each base-one stop is refined at that same index, without reselection. -/\n\nnamespace '+MODULE+'\n'+'\n'.join(opens)+'\n'+options+'\n\n'
 write('Header.lean.inc',header)
 public='theorem '+ENDPOINT+args+' :\n    SevenElevenBaseOneFrontierProgress e u E L start i selected := by\n'+read('SelectedProof.lean.inc')+'\n'
 write('PublicSelected.lean.inc',public)
 source=header+read('Definitions.lean.inc')+read('PrivateProof.lean.inc')+public+'end '+MODULE+'\n'
 write('OneLowTwoBackSevenElevenBaseOneFrontier.lean.txt',source)
 pc=json.loads(read('context/FiniteConstruction.json'))
 gc=json.loads(read('context/BaseOneConstruction.json'))
 external={**pc['external_definitions'],**pc['own_definitions'],**gc['external_definitions'],**gc['own_definitions']}
 own=U.definitions(read('Definitions.lean.inc'))
 defs={**external,**own};audit_defs,renamings=U.alpha_defs(defs)
 source_type=U.theorem(source,ENDPOINT);newargs,newresult=U.split_type(source_type)
 assert newargs==args
 expanded_args,used_a=U.expand(newargs,audit_defs);expanded_result,used_r=U.expand(newresult,audit_defs)
 used=list(dict.fromkeys(used_a+used_r));expanded=expanded_args+' :\n    '+expanded_result
 example='example'+expanded+' := by\n  exact '+MODULE+'.'+ENDPOINT+' '+' '.join(names)+'\n'
 audit='import '+MODULE+'\n\n'+'\n'.join(opens)+'\nopen '+MODULE+'\nset_option autoImplicit false\n\n'+example+'\n#print axioms '+MODULE+'.'+ENDPOINT+'\n'
 write('ImportedAudit.lean.txt',audit)
 endpoint={'name':ENDPOINT,'fully_qualified_name':MODULE+'.'+ENDPOINT,'argument_count':len(names),'argument_names':names,'source_type':source_type,'expanded_type':expanded,'unfolded_definitions':used,'complete_audit_example':example}
 jsave('ENDPOINTS.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'imports':[PARENT,GENERIC],'full_endpoint_count':1,'endpoints':[endpoint],'status':'SOURCE_ONLY_NATIVE_PENDING'})
 jsave('CONSTRUCTION.json',{'module':MODULE,'source':U.pin(source),'audit':U.pin(audit),'source_fragments':['Header.lean.inc','Definitions.lean.inc','PrivateProof.lean.inc','PublicSelected.lean.inc'],'parent_arguments':args,'parent_argument_names':names,'parent_result':result,'external_definitions':external,'own_definitions':own,'audit_definitions':audit_defs,'audit_local_binder_renamings':renamings})
 print(json.dumps({'source':U.pin(source),'audit':U.pin(audit),'argument_counts':[len(names)]}))
if __name__=='__main__':main()
