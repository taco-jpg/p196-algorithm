#!/usr/bin/env python3
"""Preserve original6244 and prepare its variable-preserving proof-local successor."""
from pathlib import Path
import hashlib,json,re,difflib
B=Path('/workspace/library-files/.p196-ffba-runtime39-private')
ROOT=B/'opening_three_next50'
RUN=ROOT/'verification/P196_UniformCapLeftTailDynamics_RootEightOpeningSixteenThreeNextBound/20261226T001953103225Z'
OUT=B/'source_repairs51/opening_three_next_variable_preservation'
MODULE='P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenThreeNextBound'
H=lambda x:hashlib.sha256(x).hexdigest()
C=[]
def ck(n,v):
    C.append({'check':n,'pass':bool(v)})
    if not v:raise AssertionError(n)
def enc(v):return json.dumps(v,indent=2,sort_keys=True,ensure_ascii=False)+'\n'
def pin(p):b=p.read_bytes();return {'path':str(p),'sha256':H(b),'bytes':len(b)}
ck('fresh source packet',not OUT.exists());OUT.mkdir(parents=True)
old=(RUN/'source.lean').read_text()
ck('exact original6244','624440d7756834ee2f254ebb16a0c64393219ec91af53b9d5e43f4257581df21'==H(old.encode()))
ck('original current source unchanged',(ROOT/(MODULE.replace('.','/')+'.lean')).read_text()==old)
before='''  rcases hv with rfl|rfl
  · have hlow : d/10=0 := by omega'''
after='''  rcases hv with hveq|hveq
  · rw [hveq] at hcell
    have hlow : d/10=0 := by omega'''
before2='''  · have hlow : (d+9)/10=1 := by omega'''
after2='''  · rw [hveq] at hcell
    have hlow : (d+9)/10=1 := by omega'''
ck('unique first substitution site',old.count(before)==1)
ck('unique second substitution site',old.count(before2)==1)
new=old.replace(before,after).replace(before2,after2)
ck('exact whole-source inverse',new.replace(after,before).replace(after2,before2)==old)
headers=lambda s:re.findall(r'(?m)^(?:private )?theorem\b[\s\S]*? := by',s)
ck('all four declaration headers exact',len(headers(old))==len(headers(new))==4 and headers(old)==headers(new))
a=old.index('private theorem offset_two_preimage');z=old.index('private theorem two_eleven_residual_head_upper')
ck('prefix outside private proof exact',new[:a]==old[:a])
nz=new.index('private theorem two_eleven_residual_head_upper')
ck('all subsequent proofs and physical result exact',new[nz:]==old[z:])
ck('imports exact',re.findall(r'(?m)^import .+$',old)==re.findall(r'(?m)^import .+$',new))
ck('options and limits exact',re.findall(r'(?m)^set_option .+$',old)==re.findall(r'(?m)^set_option .+$',new))
ck('all audit declarations exact',re.findall(r'(?m)^#print axioms .+$',old)==re.findall(r'(?m)^#print axioms .+$',new))
rraw=(RUN/'receipt.json').read_bytes();r=json.loads(rraw)
log=(RUN/'compile.log').read_bytes()
ck('exact failed receipt',H(rraw)=='f6ba02ced6da396fd039c3294c017233ce811917108ea79b121e490d43ca3f69')
ck('exact actual failed log',H(log)=='bc484e1d792e331de529752fbb0b76ab13d2983b9e37d59090152afc83e0ddf4')
ck('actual unchanged6244 unaccepted',r['source_sha256']==H(old.encode()) and r['passed'] is False and r['source_unchanged'] is True)
ck('actual compile-only failure',len(r['steps'])==1 and r['steps'][0]['name']=='compile' and r['steps'][0]['exit_code']==1 and r['steps'][0]['log_sha256']==H(log))
ck('concrete consumed d diagnostics',log.count(b"unknown identifier 'd'")==3 and b'error: simp made no progress' in log)
ck('failed sorryAx never accepted',log.count(b'sorryAx')==2)
context=json.loads((ROOT/'accepted_context.json').read_bytes())
core=json.loads((B/'accepted551_original_annex/core551.json').read_bytes())
ck('actual execution551 exact',context['count']==551 and context['accepted_core_sha256']==H((B/'accepted551_original_annex/core551.json').read_bytes()))
ck('actual accepted dependencies not rebuilt',context['accepted_compilations']==context['accepted_replays']==0)
files={
 MODULE.split('.')[-1]+'.lean':new,
 'history/original6244.lean.txt':old,
 'history/original_failed_receipt.json':rraw.decode(),
 'history/original_compile.log':log.decode(),
 'history/original_accepted_context.json':(ROOT/'accepted_context.json').read_text(),
 'source.diff':''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='original6244.lean',tofile='variable_preserving_successor.lean')),
 'complete_headers.json':enc(headers(new)),
 'authoring/prepare_successor.py':Path(__file__).read_text()
}
support_names=['RootEightPhaseSixThirteenTwelveSixteenPeel','RootEightOpeningThirteenTwelvePhaseFour','RootEightOpeningThirteenTwelvePhaseFourPeel','RootEightBackwardArithmetic']
pairs={r['module']:r for r in core['pairs']};bindings=[]
for name in support_names:
    mod='P196.UniformCapLeftTailDynamics.'+name;p=ROOT/(mod.replace('.','/')+'.lean')
    s=p.read_text();t=pairs[mod]
    ck('actual551 support source exact '+name,H(s.encode())==t['source_sha256'])
    files['support/'+name+'.lean.txt']=s
    bindings.append({'accepted_tuple':t,'source_origin':str(p),'bytes':len(s.encode())})
api1=files['support/RootEightBackwardArithmetic.lean.txt'];st=api1.index('private theorem digit_preimage_pair');en=api1.index(' := by',st)
api2=files['support/RootEightOpeningThirteenTwelvePhaseFourPeel.lean.txt'];st2=api2.index('private theorem phase4_cons_stable');en2=api2.index(' := by',st2)
files['api_bindings.json']=enc({'actual_execution_count':551,'actual_execution_core_sha256':context['accepted_core_sha256'],'source_only_status':'NATIVE_PENDING','support':bindings,'complete_headers':[api1[st:en],api2[st2:en2]],'preimage_call':{'x':'k','carry':'c','digit':2,'low_branch':'(k+c)/10+k%10=2','high_branch':'(k+c)/10+(k+1)%10=3'},'no_object_reads':True})
endpoints=['UniformCapLeftTailDynamics.OpeningSixteenThreeNextBound.phase4_three_four_complete_tail','UniformCapLeftTailDynamics.returning_phase0_seven_thirteen_twelve_sixteen_three_next_bound']
files['registry.json']=enc({'module':MODULE,'source_sha256':H(new.encode()),'source_bytes':len(new.encode()),'endpoints':endpoints,'status':'SOURCE_REPAIR_NATIVE_PENDING'})
files['repair.json']=enc({'status':'SOURCE_ONLY_PROOF_LOCAL_REPAIR','old_source_sha256':H(old.encode()),'new_source_sha256':H(new.encode()),'old_bytes':len(old.encode()),'new_bytes':len(new.encode()),'exact_inverse':True,'unchanged_public_headers':True,'unchanged_physical_proof':True,'actual_failure_receipt_sha256':H(rraw),'actual_failure_log_sha256':H(log),'cause_addressed':'The rfl alternative substitutes away d. Named equality branches and an explicit rewrite in hcell retain d for the existing arithmetic.','delta':[{'old':before,'new':after},{'old':before2,'new':after2}],'limits_unchanged':True,'proof_calls':0,'object_reads':0,'archive_calls':0,'native_success_claimed':False,'prior_failure_retained':True})
files['author_validation.json']=enc({'status':'PASS_SOURCE_DATA_ONLY','checks_passed':len(C),'checks':C,'proof_calls':0,'object_reads':0,'archive_calls':0})
files['manifest.json']=enc({'schema':'p196-opening-three-next-variable-preservation/v1','module':MODULE,'source_sha256':H(new.encode()),'source_bytes':len(new.encode()),'endpoints':endpoints,'status':'SOURCE_REPAIR_NATIVE_PENDING','actual_original_status':'COMPILE_FAILED_UNACCEPTED','actual_execution_accepted_count':551,'files':[{'path':n,'sha256':H(s.encode()),'bytes':len(s.encode())} for n,s in sorted(files.items())]})
for n,s in files.items():
    p=OUT/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(s)
    assert p.read_text()==s
print(enc({'status':'PASS_SOURCE_DATA_ONLY','path':str(OUT),'source_sha256':H(new.encode()),'source_bytes':len(new.encode()),'files':len(files),'total_bytes':sum(len(s.encode()) for s in files.values()),'checks':len(C),'native_calls':0}))

