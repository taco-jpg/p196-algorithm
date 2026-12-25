from pathlib import Path
import hashlib, json
ROOT=Path(__file__).resolve().parent
PARENT=ROOT.parent/'actual_after_first_four'
GAP=ROOT.parent/'after_four_center_gap'
PMOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFour'
PNAME='actual196_q_sixteen_five_nine_after_first_four'
GMOD='P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFourCenterGap'
MOD='P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineFirstFourCenterGap'
NAME='actual196_q_sixteen_five_nine_first_four_center_gap'
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(n,v):(ROOT/n).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
parent=(PARENT/(PMOD.rsplit('.',1)[1]+'.lean.txt')).read_text()
pm=json.loads((PARENT/'ENDPOINTS.json').read_text())
pc=json.loads((PARENT/'CONSTRUCTION.json').read_text())
gm=json.loads((GAP/'ENDPOINTS.json').read_text())
assert pin(parent)==pm['source']
decl=parent.split('theorem '+PNAME+'\n',1)[1].split(' := by\n',1)[0]
params,pg=decl.split(' :\n',1)
adecl=pm['type_examples'][0].removeprefix('example\n').split(' := by\n',1)[0]
ap,apg=adecl.split(' :\n',1)
assert params==ap==pc['original_public_arguments']
added=pc['added_conclusion'].rstrip()+' ∧\n        x+1<A/2 ∧ 32≤L'
aadded=pc['expanded_added_conclusion'].rstrip()+' ∧\n        x+1<A/2 ∧ 32≤L'
goal='    (\n'+pg+'\n    ) ∧ (\n'+added+'\n    )'
ag='    (\n'+apg+'\n    ) ∧ (\n'+aadded+'\n    )'
opens=parent.split('namespace '+PMOD+'\n',1)[1].split('private theorem',1)[0]
copied=(PARENT/'COPIED_HELPERS.lean.txt').read_text()
helpers=(ROOT/'NEW_HELPERS.lean.txt').read_text()
body=(ROOT/'PUBLIC_PROOF.lean.txt').read_text()
source='import '+PMOD+'\nimport '+GMOD+'\n\nnamespace '+MOD+'\n'+opens
source+=copied+helpers+'\ntheorem '+NAME+'\n'+params+' :\n'+goal+' := by\n'+body
source+='\n#print axioms '+NAME+'\n\nend '+MOD+'\n'
header='import '+MOD+'\n'+opens
example='example\n'+ap+' :\n'+ag+' := by\n  exact '+MOD+'.'+NAME+' t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n'
audit=header+example+'\n#print axioms '+MOD+'.'+NAME+'\n'
(ROOT/(MOD.rsplit('.',1)[1]+'.lean.txt')).write_text(source)
(ROOT/'ImportedAudit.lean.txt').write_text(audit)
dump('ENDPOINTS.json',{'module':MOD,'imports':[PMOD,GMOD],'endpoints':[MOD+'.'+NAME],
 'audit_layout':'batched','audit_header':header,'type_examples':[example],
 'source':pin(source),'audit':pin(audit),'status':'SOURCE_ONLY_SAME_EXIT_CENTER_GAP_WIDTH32_NATIVE_PENDING'})
dump('CONSTRUCTION.json',{'original_public_arguments':params,'retained_parent_goal':pg,
 'retained_expanded_parent_goal':apg,'added_conclusion':added,'expanded_added_conclusion':aadded,
 'copied_helpers':pin(copied),'parent_source':pm['source'],'gap_source':gm['source'],
 'new_actual_premises':0,'native_executions':0})
(ROOT/'COPIED_HELPERS.lean.txt').write_text(copied)
(ROOT/'ADDED_CONCLUSION.lean.txt').write_text(added+'\n')
(ROOT/'context').mkdir(exist_ok=True)
for prefix,base,names in [('parent',PARENT,[PMOD.rsplit('.',1)[1]+'.lean.txt','ENDPOINTS.json','CONSTRUCTION.json']),
                         ('gap',GAP,[GMOD.rsplit('.',1)[1]+'.lean.txt','ENDPOINTS.json'])]:
 for name in names:(ROOT/'context'/(prefix+'.'+name)).write_text((base/name).read_text())
(ROOT/'lean_source.py').write_text((PARENT/'lean_source.py').read_text())
checks=[]
def check(n,v):
 if not v:raise AssertionError(n)
 checks.append({'name':n,'passed':True})
check('unchanged actual caller',params==pc['original_public_arguments'])
check('whole source parent retained',goal.startswith('    (\n'+pg+'\n    ) ∧ (\n'))
check('whole expanded parent retained',ag.startswith('    (\n'+apg+'\n    ) ∧ (\n'))
check('original same-witness fields retained',added.startswith(pc['added_conclusion'].rstrip()+' ∧\n'))
check('expanded witness fields retained',aadded.startswith(pc['expanded_added_conclusion'].rstrip()+' ∧\n'))
check('same supplied ancestors and witness',body.count('hparent.2 h16 hU10 hQ11 f a e F A E hf ha he')==1)
check('every original witness field returned','hQPorts,hQProfile,hAfter,hNo,hGapAt,hL32' in body)
check('canonical helpers byte exact',copied in source)
check('small arithmetic isolated',helpers.count('private theorem')==3 and 'omega' not in body)
import importlib.util
spec=importlib.util.spec_from_file_location('actual_center_guard',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec);spec.loader.exec_module(guard)
for n,s in [('source',source),('audit',audit)]:
 clean=guard.strip(s)
 check(n+' lexical protection',not list(guard.banned_matches(clean)) and not list(guard.meta_matches(clean)))
for p in ['NineRunState','OutgoingNineProfile','FirstFourPhaseProfile','AfterFourOutgoingProfile','AfterFourEProfile','AfterFourAProfile','OrdinaryNinePorts','OrdinaryNineStepProfile']:
 check('expanded '+p,p not in example)
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_ONLY','check_count':len(checks),'checks':checks,'native_executions':0})
files=[]
for path in sorted(ROOT.rglob('*')):
 if path.is_file() and path.name!='SOURCE_PACKET.json' and '__pycache__' not in path.parts:
  raw=path.read_text();files.append({'path':path.relative_to(ROOT).as_posix(),'content':raw,**pin(raw)})
dump('SOURCE_PACKET.json',{'schema':'p196-r91-actual-first-four-center-gap-v1',
 'status':'SOURCE_COMPLETE_INDEPENDENT_REVIEW_NATIVE_PENDING','module':MOD,
 'source':pin(source),'audit':pin(audit),'files':files,'full_public_types':1,
 'author_check_count':len(checks),'native_executions':0,'p196_status':'UNRESOLVED'})
print(json.dumps({'source':pin(source),'audit':pin(audit),'files':len(files),'checks':len(checks),
 'packet':pin((ROOT/'SOURCE_PACKET.json').read_text())},indent=2))
