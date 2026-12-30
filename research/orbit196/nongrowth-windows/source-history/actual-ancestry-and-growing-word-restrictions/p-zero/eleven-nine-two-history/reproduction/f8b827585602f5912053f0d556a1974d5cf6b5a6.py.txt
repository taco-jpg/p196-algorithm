from pathlib import Path
import copy,hashlib,json,os,re,stat

ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-eleven-nine-two')
PARENT=Path('/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-correlated-ancestry')
MODULE='P196.Actual196TwoFourteenPZeroAOneElevenNine'
PARENT_MODULE='P196.Actual196TwoFourteenPZeroAOneCorrelatedAncestry'

def pin(b):
    return dict(blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))

def save(path,value):
    raw=(json.dumps(value,indent=2)+'\n').encode()
    path.parent.mkdir(parents=True,exist_ok=True)
    assert not path.exists(),str(path)
    path.write_bytes(raw)
    return pin(raw)

def checked(path,expected):
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_nlink==1
    raw=path.read_bytes()
    assert pin(raw)==expected,(str(path),pin(raw),expected)
    return raw

def copied(source,dest,expected):
    raw=checked(source,expected)
    assert stat.S_IMODE(source.stat().st_mode)==0o444
    assert not dest.exists(),str(dest)
    dest.parent.mkdir(parents=True,exist_ok=True)
    with dest.open('xb') as f:
        f.write(raw);f.flush();os.fsync(f.fileno())
    dest.chmod(0o444)
    checked(dest,expected)
    return {'from':str(source),'to':str(dest),'identity':expected,'readonly':True,'independent_regular_copy':True}

source=ROOT/'source001/P196/Actual196TwoFourteenPZeroAOneElevenNine.lean'
source_raw=source.read_bytes();sp=pin(source_raw);source.chmod(0o444)
text=source_raw.decode()
assert re.findall(r'^import\s+(\S+)\s*$',text,re.M)==[PARENT_MODULE]
endpoints=re.findall(r'^theorem\s+([A-Za-z0-9_]+)\b',text,re.M)
assert endpoints==re.findall(r'^#print axioms\s+(\S+)\s*$',text,re.M) and len(endpoints)==11
forward=ROOT/'preparation/supplied-forward.json'
fb=forward.read_bytes()
if fb.endswith(b'\n\n'):
    assert pin(fb[:-1])=={'blob':'635aec3dc821c36f45587462ee11a322ef043c54','sha256':'792bc9a9ba56d78361563035e796ed4b6161608e85bfc1a6abaf1317bebc48ce','bytes':19122}
    forward.write_bytes(fb[:-1]);fb=fb[:-1]
assert json.loads(fb)['result']['counts']=={'packets':13,'nongrowing':10,'growing':3,'failed':0}
fp=pin(fb);forward.chmod(0o444)

parent_closure_raw=(PARENT/'current-author/completed_closure.json').read_bytes()
parent_closure=json.loads(parent_closure_raw)
assert len(parent_closure['rows'])==128 and parent_closure['root']==PARENT_MODULE
parent_index_raw=(PARENT/'current-author/index.json').read_bytes()
parent_gate_raw=(PARENT/'native/gate001/result.json').read_bytes()
parent_gate=json.loads(parent_gate_raw)
assert parent_gate['status']=='PASSED_STRICT_REPLAY_IMPORTED14'
assert parent_gate['parent_proof_invocations']==0

intake={
 'schema':'AOneElevenNineTwo.SourcePreparation.v1','status':'SOURCE_ONLY_NATIVE_AND_PEER_PENDING',
 'source_author':'/root/cap_analysis','module':MODULE,'source':sp,
 'sole_import':PARENT_MODULE,'parent_current_author_index':pin(parent_index_raw),
 'parent_completed_closure':pin(parent_closure_raw),'parent_native_gate':pin(parent_gate_raw),
 'supplied_forward':fp,'public_endpoints':endpoints,
 'statement':'The same actual [11,9,2,8+e+9*v] row has a nongrowing predecessor with both emitted-nine alternatives. Actual [5,14,10,18] is excluded by its two incoming modes, so source-fourteen requires v=0 and v=1 retains [5,9,11,8].',
 'history':'The original correlated ancestry is retained through the same witnesses; the new ancestor is at original t-16 with K+6=L and K>=8, without an additional original age assumption.',
 'scope':['No global decimal196 or whole b0 exclusion.','No inverse enumeration or sample reachability inference.','Current CorrelatedAncestry native gate and author packet reused; its separate independent source peer remains pending.','No parent proof invocation, raw decoding, existing object encoding, or previous gate repetition.'],
 'counts':{'public_endpoints':11,'supplied_forward_packets':13,'new_strict':0,'parent_proof_invocations':0}
}
ip=save(ROOT/'preparation/source-intake001.json',intake)
ix={'schema':'AOneElevenNineTwo.SourceInputIndex.v1','intake':ip,'artifacts':{'source':sp,'supplied_forward':fp,'parent_completed_closure':pin(parent_closure_raw),'parent_current_author_index':pin(parent_index_raw),'parent_native_gate':pin(parent_gate_raw)},'native':'PENDING','independent_peer':'PENDING'}
ixp=save(ROOT/'preparation/source-index001.json',ix)

closure={
 'schema':'AOneElevenNineTwo.MinimalClosure.v1','root':MODULE,
 'topological_order':parent_closure['topological_order']+[MODULE],
 'rows':copy.deepcopy(parent_closure['rows'])+[{'module':MODULE,'source':sp,'object':None,'imports':[PARENT_MODULE],'authority':'New candidate; native and independent source peer pending.'}],
 'project_edges':copy.deepcopy(parent_closure['project_edges'])+[{'from':MODULE,'to':PARENT_MODULE}],
 'standard_edges':copy.deepcopy(parent_closure['standard_edges']),
 'missing_import_sources':[],
 'counts':{'modules':129,'parent_modules':128,'project_edges':197,'standard_edges':3},
 'parent_completed_closure':pin(parent_closure_raw),'parent_current_author_index':pin(parent_index_raw),
 'parent_native_gate':pin(parent_gate_raw),
 'qualification':'All 128 exact parent source/object rows and their original authority labels are preserved. Native completion is distinct from independent mathematical review and canonical admission. Only the new module is compiled.'
}
cp=save(ROOT/'recovery/minimal-closure001.json',closure)
source_copies=[];object_copies=[]
for row in parent_closure['rows']:
    rel=row['module'].replace('.','/')
    source_copies.append(copied(PARENT/'native/sources001'/(rel+'.lean'),ROOT/'native/sources001'/(rel+'.lean'),row['source']))
    object_copies.append(copied(PARENT/'native/lib'/(rel+'.olean'),ROOT/'native/lib'/(rel+'.olean'),row['object']))
source_copies.append(copied(source,ROOT/'native/sources001'/(MODULE.replace('.','/')+'.lean'),sp))
copy_receipt={'schema':'AOneElevenNineTwo.ParentCopy.v1','source_copies':source_copies,'object_copies':object_copies,'source_count':129,'parent_object_count':128,'mismatches':[],'codecs':0,'parent_proofs':0}
copy_pin=save(ROOT/'recovery/parent-copy001.json',copy_receipt)

plan=json.loads((PARENT/'recovery/gate-plan001.json').read_text())
plan.update(schema='AOneElevenNineTwo.NativePlan.v1',module=MODULE,source=sp,required_parent_count=128,expected_parent_closure=cp,parent_native_gate=pin(parent_gate_raw),source_only_intake=ip,source_only_index=ixp,purpose='NEW_SAME_ELEVEN_NINE_TWO_REFINEMENT_ONLY_WITH_EXACT_CLOSED_PARENTS')
pp=save(ROOT/'recovery/gate-plan001.json',plan)

old=(PARENT/'recovery/run_gate001.py').read_text()
groups=[
 ('Strict checking of the new correlated b0 ancestry candidate','Strict checking of the same eleven-nine-two refinement candidate'),
 (str(PARENT),str(ROOT)),
 ('AOneCorrelatedAncestry','AOneElevenNineTwo'),
 ('CORRELATED_ANCESTRY','ELEVEN_NINE_TWO'),
 ('PLAN["required_parent_count"]==127 and len(CLOSURE["rows"])==128','PLAN["required_parent_count"]==128 and len(CLOSURE["rows"])==129'),
 ('assert len(parents)==127','assert len(parents)==128'),
 ('len(endpoints)==14','len(endpoints)==11'),
 ('"parent_object_count":127','"parent_object_count":128'),
 ('"new_candidate_endpoints":14','"new_candidate_endpoints":11'),
 ('PASSED_STRICT_REPLAY_IMPORTED14','PASSED_STRICT_REPLAY_IMPORTED11')
]
current=old;edits=[]
for before,after in groups:
    count=current.count(before);assert count>0,before
    edits.append({'old':before,'new':after,'occurrences':count})
    current=current.replace(before,after)
inverse=current
for edit in reversed(edits):
    assert inverse.count(edit['new'])==edit['occurrences']
    inverse=inverse.replace(edit['new'],edit['old'])
assert inverse==old
driver=ROOT/'recovery/run_gate001.py'
assert not driver.exists();driver.write_text(current);driver.chmod(0o444)
dp=pin(current.encode())
delta={'schema':'AOneElevenNineTwo.DriverDelta.v1','old':pin(old.encode()),'new':dp,'old_complete_text':old,'new_complete_text':current,'groups':edits,'forward_exact':True,'reverse_exact':True,'compiler_limits_axiom_policy_unchanged':True}
dd=save(ROOT/'recovery/driver-delta001.json',delta)
envelope={'schema':'AOneElevenNineTwo.NativePreparationEnvelope.v1','source':sp,'source_intake':ip,'source_index':ixp,'supplied_forward':fp,'closure':cp,'parent_copy':copy_pin,'plan':pp,'driver':dp,'driver_delta':dd,'new_native_gate':'NOT_STARTED','invocation':'flock -x /dev/shm/p196_2fda_native149/native-heavy.lock python3 '+str(driver)}
ep=save(ROOT/'preparation/native-envelope001.json',envelope)
print(json.dumps({'envelope':ep,'source':sp,'intake':ip,'index':ixp,'closure':cp,'copies':{'sources':len(source_copies),'objects':len(object_copies)},'driver':dp,'plan':pp,'public_endpoints':len(endpoints)}))
