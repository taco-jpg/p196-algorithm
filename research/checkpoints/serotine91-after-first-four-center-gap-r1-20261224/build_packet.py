from pathlib import Path
import hashlib
import importlib.util
import json

ROOT=Path(__file__).resolve().parent
def pin(raw):
    b=raw.encode('utf-8')
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def dump(name,v):
    (ROOT/name).write_text(json.dumps(v,ensure_ascii=False,indent=2)+'\n')
meta=json.loads((ROOT/'ENDPOINTS.json').read_text())
c=json.loads((ROOT/'CONSTRUCTION.json').read_text())
source=(ROOT/'ElevenSixFourteenAfterFirstFourCenterGap.lean.txt').read_text()
audit=(ROOT/'ImportedAudit.lean.txt').read_text()
spec=importlib.util.spec_from_file_location('center_gap_source_policy',ROOT/'lean_source.py')
guard=importlib.util.module_from_spec(spec); spec.loader.exec_module(guard)
checks=[]
def check(name,value):
    if not value: raise AssertionError(name)
    checks.append({'name':name,'passed':True})
check('source pin',pin(source)==meta['source'])
check('audit pin',pin(audit)==meta['audit'])
check('one full endpoint',len(meta['endpoints'])==len(meta['type_examples'])==1)
check('literal full imported audit',audit==meta['audit_header']+meta['type_examples'][0]+'\n#print axioms '+meta['endpoints'][0]+'\n')
check('original source parent retained',c['parent_conclusion'] in c['conclusion'])
check('original expanded parent retained',c['expanded_parent_conclusion'] in c['expanded_conclusion'])
check('only explicit half-width premise added',c['new_params'].replace('    (hhalf : i+1<A/2)\n','')==c['original_params'])
check('full expanded premise retention',c['new_expanded_params'].replace('    (hhalf : i+1<A/2)\n','')==c['original_expanded_params'])
for name,raw in [('source',source),('audit',audit)]:
    clean=guard.strip(raw)
    check(name+' protected syntax',not list(guard.banned_matches(clean)) and not list(guard.meta_matches(clean)))
check('only declared parent imported',guard.imports(source)==meta['imports'])
for predicate in ['NineRunState','OutgoingNineProfile','FirstFourPhaseProfile','AfterFourOutgoingProfile','AfterFourEProfile','AfterFourAProfile']:
    check('imported type expands '+predicate,predicate not in meta['type_examples'][0])
tuples=[(4,9,9,9,1,1,1,0,0),(7,14,9,9,0,1,1,1,0),
        (7,15,10,0,1,0,0,1,1),(7,15,10,1,1,0,1,1,1),
        (7,15,11,2,1,1,0,1,1),(8,16,12,4,0,0,0,1,1),
        (8,17,14,9,1,0,1,1,1)]
even=[]; odd=[]
for index,row in enumerate(tuples):
    u,t,r,q,eta,theta,phi,tl,rl=row
    check('even width tuple '+str(index),eta!=0 or theta!=tl or phi!=rl)
    even.append({'tuple':list(row),'u_upper_equals_low':eta==0,
                 't_upper_equals_low':theta==tl,'r_upper_equals_low':phi==rl})
    uc={4:0,7:4,8:6}[u]; actual_eta=uc//10; tc=2*uc; actual_theta=(tc+tl)//10
    check('odd width tuple '+str(index),eta!=actual_eta or theta!=actual_theta)
    odd.append({'tuple':list(row),'u_center':uc,'actual_eta':actual_eta,
                't_center':tc,'actual_theta':actual_theta})
values=[]
for e,expected in [(9,0),(2,4),(11,4),(3,6),(12,6)]:
    actual=2*((e+(e+1)//10)%10)
    check('E-center value '+str(e),actual==expected)
    values.append({'e':e,'u_center':actual})
dump('AUTHOR_CHECKS.json',{'status':'PASS_STATIC_SOURCE_AND_EXACT_CENTER_EQUATIONS_NOT_NATIVE',
     'check_count':len(checks),'checks':checks,'native_executions':0})
dump('CENTER_CASES.json',{'even_width':even,'odd_width':odd,'e_center_values':values,
     'status':'EXACT_FINITE_EQUATIONS_ONLY_LEAN_PENDING'})
files=[]
for path in sorted(ROOT.rglob('*')):
    if path.is_file() and path.name!='SOURCE_PACKET.json' and '__pycache__' not in path.parts:
        raw=path.read_text(); files.append({'path':path.relative_to(ROOT).as_posix(),'content':raw,**pin(raw)})
dump('SOURCE_PACKET.json',{'schema':'p196-r91-after-four-center-gap-source-v1',
        'status':'SOURCE_COMPLETE_INDEPENDENT_REVIEW_NATIVE_PENDING','module':meta['module'],
        'endpoints':meta['endpoints'],'source':meta['source'],'audit':meta['audit'],
        'parent_owner':'1a3f246321716627fc2552ee27a112c9f06c51cf',
        'directory':'research/checkpoints/serotine91-after-first-four-center-gap-r1-20261224',
        'author_check_count':len(checks),'native_executions':0,'accepted_modules':0,
        'files':files,'p196_status':'UNRESOLVED'})
print(json.dumps({'checks':len(checks),'files':len(files),'packet':pin((ROOT/'SOURCE_PACKET.json').read_text())},indent=2))
