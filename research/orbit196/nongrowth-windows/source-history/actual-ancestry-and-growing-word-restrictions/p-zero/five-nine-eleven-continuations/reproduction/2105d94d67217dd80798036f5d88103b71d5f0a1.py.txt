from pathlib import Path
import hashlib,json,os,re,stat

ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/recovered157-cap-five-nine-eleven')
BASE=Path('/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-eleven-nine-two')
MODULE='P196.Actual196TwoFourteenPZeroAOneFiveNineEleven'

def pin(raw):
    return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}

def save(path,obj):
    raw=(json.dumps(obj,indent=2)+'\n').encode()
    path.parent.mkdir(parents=True,exist_ok=True)
    assert not path.exists(),str(path)
    path.write_bytes(raw)
    return pin(raw)

def checked(path,expected):
    assert path.is_file() and not path.is_symlink()
    assert path.stat().st_nlink==1 and stat.S_IMODE(path.stat().st_mode)==0o444
    raw=path.read_bytes()
    assert pin(raw)==expected,(str(path),pin(raw),expected)
    return raw

def forward(q):
    assert len(q)>=4 and q==q[::-1] and 0<q[0] and all(0<=v<=18 for v in q)
    c=[0]
    digits=[]
    for a in q:
        digits.append((a+c[-1])%10)
        c.append((a+c[-1])//10)
    assert all(v in (0,1) for v in c)
    if c[-1]:
        digits.append(c[-1])
    target=[a+b for a,b in zip(digits,reversed(digits))]
    return {'source':q,'source_width':len(q),'actual_forward_carries':c,
            'normalized_digits':digits,'target':target,'target_width':len(target),
            'mode':'G' if c[-1] else 'NG'}

def main():
    source=ROOT/'source001'/Path(MODULE.replace('.','/')+'.lean')
    raw=source.read_bytes();text=raw.decode();source.chmod(0o444)
    sp=pin(raw)
    public=re.findall(r'^theorem\s+(\w+)',text,re.M)
    private=re.findall(r'^private theorem\s+(\w+)',text,re.M)
    defs=re.findall(r'^def\s+(\w+)',text,re.M)
    prints=re.findall(r'^#print axioms\s+(\w+)',text,re.M)
    assert prints==public and len(public)==15 and len(private)==6 and len(defs)==3
    assert re.findall(r'^import\s+(\S+)',text,re.M)==['P196.Actual196TwoFourteenPZeroAOneElevenNine']
    assert not re.search(r'\b(?:sorry|admit|native_decide)\b|^\s*(?:axiom|unsafe\s+(?:def|theorem))\b',text,re.M)

    supplied=[]
    for p,q,r in ((0,0,0),(0,0,1),(0,1,0),(0,1,1),(1,0,0),(1,0,1),(1,1,0),(1,1,1)):
        prefix=[14,4+9*p,7+9*q,1+9*r]
        packet=forward(prefix+[0]+prefix[::-1])
        assert packet['mode']=='G' and packet['target'][:4]==[5,9,11,8]
        supplied.append({'kind':'supplied_growing_family','bits':[p,q,r],'steps':[packet],
                         'scope':'Forward admissible-word example only; not an actual orbit row.'})
    for q in ([2,9,15,13,10,13,15,9,2],[2,14,15,3,10,3,15,14,2]):
        packet=forward(q)
        assert packet['mode']=='NG' and packet['target'][:4]==[5,9,11,8]
        supplied.append({'kind':'supplied_retained_nongrowing_family','steps':[packet],
                         'scope':'Forward admissible-word example only; not an actual orbit row.'})
    for k in (0,1):
        q=[16,9,3,7+9*k,0,7+9*k,3,9,16]
        steps=[]
        for mode,prefix in [('G',[7,6,13,10]),('NG',[14,13,7,1]),('G',[5,9,11,8])]:
            packet=forward(q)
            assert packet['mode']==mode and packet['target'][:4]==prefix
            steps.append(packet);q=packet['target']
        supplied.append({'kind':'supplied_retained_three_step_chain','bit':k,'steps':steps,
                         'scope':'Three exact forward transitions, without orbit membership or reachability claim.'})
    fp=save(ROOT/'preparation/forward-packets001.json',{
        'schema':'AOneFiveNineEleven.SuppliedForward.v1','source':sp,
        'complete_function':Path(__file__).read_text().split('def forward(q):',1)[1].split('\ndef main():',1)[0],
        'predicate':'Symmetric coefficient word, each coefficient in [0,18], positive head; exact forward normalized digit sum.',
        'cases':supplied,'counts':{'supplied_cases':12,'forward_steps':16,'failures':0,'inverse_searches':0},
        'actual_orbit_membership_claims':0})
    scope={
        'current_source':sp,'original_parent_source':{
            'blob':'aea31c3eda8be362fead833e6b88327369f5065f',
            'sha256':'97c761e06e2421dc8c38298ee808ed44df46efe3fc83e2d91f80d52d757068a0','bytes':13441},
        'current_parent_peer':{'blob':'92fdb7698dd71ddef8b8e125beabc5bee37a715c',
            'sha256':'6fd69ca21f1c370f84771e81883af31ef596a3ac9416c725863b664d11e8d199','bytes':10556},
        'source_scope':'Same actual [5,9,11,8] incoming history, with both nongrowing alternatives and restricted growing family.',
        'original_history':'The refiner retains the original canonical f,K, prefix alternative, ElevenNineTwoPorts and full SameNongrowingFourStep; v=0 remains unchanged.',
        'new_conclusion':'The growing source is [14,13,7,1]; its same nongrowing source is [7,6,13,10], which grows from [16,9,3,7+9*k].',
        'not_claimed':['exclusion of [5,9,11,8]','exclusion of b=0','global decimal196 conclusion','actual membership from supplied words'],
        'dedup':'Existing actual_three_large_impossible has threshold13. The separate [3,11,v<=6] obstruction is new here; no threshold11 invocation is made. Construction third=3+b and fourth-specific TenSixOne families are distinct.',
        'pre_source_corrections':['Discarded informal threshold11 reading before source creation; exact inherited threshold13 retained.','Kept all three independent growing-source bits p,q,r; no q=p premise introduced.'],
        'native_status':'NOT_STARTED','independent_source_peer_status':'PENDING','canonical_admission':'SEPARATE_PENDING'}
    scopepin=save(ROOT/'preparation/scope001.json',scope)
    intake={'schema':'AOneFiveNineEleven.SourcePreparation.v1','source':sp,'scope':scopepin,
            'forward_packets':fp,'declarations':{'public':public,'private':private,'definitions':defs},
            'counts':{'public_endpoints':15,'private_lemmas':6,'definitions':3,'declarations':24},
            'source_status':'FROZEN_CANDIDATE_STRICT_AND_PEER_PENDING','parent_native_gate':pin((BASE/'native/gate002/result.json').read_bytes()),
            'parent_completed_closure':pin((BASE/'current-author/completed_closure.json').read_bytes()),
            'native_or_codec_repetitions':0,'source_author':'/root/cap_analysis'}
    ip=save(ROOT/'preparation/source-intake001.json',intake)
    ix=save(ROOT/'preparation/source-index001.json',{'schema':'AOneFiveNineEleven.SourceIndex.v1','intake':ip,
            'artifacts':{'source':sp,'scope':scopepin,'supplied_forward':fp,'preparation_helper':pin(Path(__file__).read_bytes())}})

    old=json.loads((BASE/'current-author/completed_closure.json').read_text())
    assert len(old['rows'])==129 and len(old['project_edges'])==197
    assert old['rows'][-1]['module']=='P196.Actual196TwoFourteenPZeroAOneElevenNine'
    copies=[]
    for row in old['rows']:
        rel=row['module'].replace('.','/')
        for kind,suffix,folder in [('source','.lean','sources002'),('object','.olean','lib')]:
            origin=BASE/'native'/folder/(rel+suffix)
            blob=checked(origin,row[kind])
            dest=ROOT/'native'/('sources001' if kind=='source' else 'lib')/(rel+suffix)
            dest.parent.mkdir(parents=True,exist_ok=True)
            assert not dest.exists(),str(dest)
            with dest.open('xb') as f:f.write(blob);f.flush();os.fsync(f.fileno())
            dest.chmod(0o444);checked(dest,row[kind])
            copies.append({'kind':kind,'origin':str(origin),'destination':str(dest),'identity':row[kind]})
    dest=ROOT/'native/sources001'/Path(MODULE.replace('.','/')+'.lean')
    dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists()
    dest.write_bytes(raw);dest.chmod(0o444);checked(dest,sp)
    closure=json.loads(json.dumps(old))
    closure.update(schema='AOneFiveNineEleven.MinimalClosure.v1',root=MODULE,
                   parent_completed_closure=pin((BASE/'current-author/completed_closure.json').read_bytes()),
                   current_target_native_status='NOT_STARTED',canonical_admission='SEPARATE_PENDING')
    closure['topological_order'].append(MODULE)
    closure['rows'].append({'module':MODULE,'source':sp,'object':None,
        'imports':['P196.Actual196TwoFourteenPZeroAOneElevenNine'],
        'authority':{'kind':'current_source_only','intake':ip,'peer':'PENDING'}})
    closure['project_edges'].append([MODULE,'P196.Actual196TwoFourteenPZeroAOneElevenNine'])
    closure['counts']={'nodes':130,'parent_objects':129,'project_edges':198,'standard_edges':len(closure['standard_edges'])}
    cp=save(ROOT/'recovery/minimal-closure001.json',closure)
    cop=save(ROOT/'recovery/parent-copy001.json',{'schema':'AOneFiveNineEleven.ParentCopies.v1','copies':copies,
            'source_count':129,'object_count':129,'independent_regular_readonly':True,'parent_proof_invocations':0})

    plan=json.loads((BASE/'recovery/gate-plan002.json').read_text())
    plan.update(module=MODULE,source=sp,required_parent_count=129,expected_parent_closure=cp,
                source_only_intake=ip,source_only_index=ix,parent_native_gate=intake['parent_native_gate'],
                purpose='NEW_SAME_HISTORY_FIVE_NINE_ELEVEN_RESTRICTION_ONLY')
    pp=save(ROOT/'recovery/gate-plan001.json',plan)
    olddriver=(BASE/'recovery/run_gate002.py').read_text()
    edits=[
        (str(BASE),str(ROOT)),
        ('gate-plan002.json','gate-plan001.json'),
        ('minimal-closure002.json','minimal-closure001.json'),
        ('RUN=WORK/"gate002";LIB=WORK/"lib";SOURCES=WORK/"sources002"','RUN=WORK/"gate001";LIB=WORK/"lib";SOURCES=WORK/"sources001"'),
        ('PLAN["required_parent_count"]==128 and len(CLOSURE["rows"])==129','PLAN["required_parent_count"]==129 and len(CLOSURE["rows"])==130'),
        ('assert len(parents)==128','assert len(parents)==129'),
        ('len(endpoints)==11','len(endpoints)==15'),
        ('"parent_object_count":128','"parent_object_count":129'),
        ('"new_candidate_endpoints":11','"new_candidate_endpoints":15'),
        ('ELEVEN_NINE_TWO','FIVE_NINE_ELEVEN'),
        ('AOneElevenNineTwo.NativeGate.v1','AOneFiveNineEleven.NativeGate.v1'),
        ('PASSED_STRICT_REPLAY_IMPORTED11','PASSED_STRICT_REPLAY_IMPORTED15'),
        ('Strict checking of the same eleven-nine-two refinement candidate','Strict checking of the same five-nine-eleven incoming refinement candidate'),
    ]
    driver=olddriver;groups=[]
    for a,b in edits:
        count=driver.count(a);assert count>0,a
        groups.append({'old':a,'new':b,'occurrences':count})
        driver=driver.replace(a,b)
    reverse=driver
    for e in reversed(groups):
        assert reverse.count(e['new'])==e['occurrences']
        reverse=reverse.replace(e['new'],e['old'])
    assert reverse==olddriver
    dp=ROOT/'recovery/run_gate001.py';assert not dp.exists();dp.write_text(driver);dp.chmod(0o444)
    dd=save(ROOT/'recovery/driver-delta001.json',{'old':pin(olddriver.encode()),'current':pin(driver.encode()),
        'old_complete_text':olddriver,'current_complete_text':driver,'groups':groups,'forward_exact':True,
        'reverse_exact':True,'policy_changes':[]})
    envelope=save(ROOT/'preparation/native-envelope001.json',{'schema':'AOneFiveNineEleven.NativePreparation.v1',
        'source':sp,'intake':ip,'index':ix,'closure':cp,'parent_copies':cop,'plan':pp,
        'driver':pin(driver.encode()),'driver_delta':dd,'gate_status':'NOT_STARTED',
        'invocation':'flock -x /dev/shm/p196_2fda_native149/native-heavy.lock python3 '+str(dp)})
    print(json.dumps({'source':sp,'intake':ip,'index':ix,'envelope':envelope,'source_only':True}),flush=True)

if __name__=='__main__':main()
