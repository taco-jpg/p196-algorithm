from pathlib import Path
import hashlib,json,os,re,stat

ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/recovered157-cap-five-nine-eleven')
MODULE='P196.Actual196TwoFourteenPZeroAOneFiveNineEleven'

def pin(raw):
    return {'blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}

def save(path,obj):
    raw=(json.dumps(obj,indent=2)+'\n').encode();path.parent.mkdir(parents=True,exist_ok=True)
    assert not path.exists(),str(path);path.write_bytes(raw);return pin(raw)

old_path=ROOT/'source001'/Path(MODULE.replace('.','/')+'.lean')
old=old_path.read_text()
edits=[
    ('  have hq0 : q = 0 := by\n    by_cases hq1 : q = 1\n',
     '  have hsub : 1+9*r-1 = 9*r := by omega\n  have hq0 : q = 0 := by\n    by_cases hq1 : q = 1\n'),
    ('        simpa [hp1,hq1] using hs\n','        simpa [hp1,hq1,hsub] using hs\n'),
    ('      simpa [hp1,hq0] using hs\n','      simpa [hp1,hq0,hsub] using hs\n')]
new=old;groups=[]
for a,b in edits:
    assert new.count(a)==1,a
    groups.append({'old':a,'new':b,'occurrences':1});new=new.replace(a,b)
back=new
for e in reversed(groups):
    assert back.count(e['new'])==1
    back=back.replace(e['new'],e['old'])
assert back==old
header=lambda t:re.findall(r'^(?:private )?(?:theorem|def)\b[\s\S]*?(?=\s*:=)',t,re.M)
assert header(old)==header(new)
assert re.findall(r'^#print axioms .+$',old,re.M)==re.findall(r'^#print axioms .+$',new,re.M)
source=ROOT/'source002'/Path(MODULE.replace('.','/')+'.lean')
source.parent.mkdir(parents=True,exist_ok=True);assert not source.exists()
source.write_text(new);source.chmod(0o444);sp=pin(new.encode())
failed=ROOT/'native/gate001/result.json';log=ROOT/'native/gate001/strict-build.log'
assert json.loads(failed.read_text())['status']=='FAILED_FIVE_NINE_ELEVEN_STRICT'
delta=save(ROOT/'preparation/source-repair002.json',{
    'schema':'AOneFiveNineEleven.ObservedRepair.v1','old_source':pin(old.encode()),'current_source':sp,
    'old_complete_text':old,'current_complete_text':new,'groups':groups,'forward_exact':True,'reverse_exact':True,
    'original_failed_gate':pin(failed.read_bytes()),'original_failed_log':pin(log.read_bytes()),
    'changed_declaration':'actual_fourteen_four_seven_parameters','all_24_headers_exact':True,
    'all_15_prints_exact':True,'other_23_declarations_exact':True,
    'scope':'Only make the already valid subtraction identity explicit before two simplifications. No proposition, assumption, witness, or arithmetic conclusion changed.'})
intake=json.loads((ROOT/'preparation/source-intake001.json').read_text())
intake.update(schema='AOneFiveNineEleven.SourcePreparation.v2',source=sp,
    original_source_intake=pin((ROOT/'preparation/source-intake001.json').read_bytes()),
    observed_repair=delta,original_failed_gate=pin(failed.read_bytes()),original_failed_log=pin(log.read_bytes()),
    forward_packets=pin((ROOT/'preparation/forward-packets002.json').read_bytes()),
    metadata_correction=pin((ROOT/'preparation/metadata-correction001.json').read_bytes()))
ip=save(ROOT/'preparation/source-intake002.json',intake)
index=json.loads((ROOT/'preparation/source-index001.json').read_text())
index.update(schema='AOneFiveNineEleven.SourceIndex.v2',intake=ip)
index['artifacts'].update(source=sp,source_repair=delta,original_source=pin(old.encode()),
    failed_gate=pin(failed.read_bytes()),failed_log=pin(log.read_bytes()),
    forward_packets_current=intake['forward_packets'],metadata_correction=intake['metadata_correction'],
    current_preparation_helper=pin(Path(__file__).read_bytes()))
ix=save(ROOT/'preparation/source-index002.json',index)
closure=json.loads((ROOT/'preparation/current-closure-metadata001.json').read_text())
assert closure['rows'][-1]['module']==MODULE
closure['rows'][-1]['source']=sp
closure['rows'][-1]['authority']={'kind':'current_source_only','intake':ip,'peer':'PENDING'}
closure['current_source_history']={'original_source':pin(old.encode()),'current_source':sp,'delta':delta,
    'original_failed_gate':pin(failed.read_bytes()),'original_failed_log':pin(log.read_bytes()),
    'current_native_status':'NOT_STARTED','current_source_peer':'PENDING'}
cp=save(ROOT/'recovery/minimal-closure002.json',closure)
copies=[]
for row in closure['rows']:
    rel=row['module'].replace('.','/')+'.lean'
    origin=source if row['module']==MODULE else ROOT/'native/sources001'/rel
    raw=origin.read_bytes();assert pin(raw)==row['source']
    assert not origin.is_symlink() and origin.stat().st_nlink==1 and stat.S_IMODE(origin.stat().st_mode)==0o444
    dest=ROOT/'native/sources002'/rel;dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists()
    with dest.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
    dest.chmod(0o444);assert pin(dest.read_bytes())==row['source']
    copies.append({'origin':str(origin),'destination':str(dest),'identity':row['source']})
copy_pin=save(ROOT/'recovery/source-copy002.json',{'sources':copies,'count':130,
    'existing_exact_parent_objects_reused':129,'parent_proof_invocations':0})
plan=json.loads((ROOT/'recovery/gate-plan001.json').read_text())
plan.update(source=sp,expected_parent_closure=cp,source_only_intake=ip,source_only_index=ix)
pp=save(ROOT/'recovery/gate-plan002.json',plan)
old_driver=(ROOT/'recovery/run_gate001.py').read_text()
new_driver=old_driver.replace('001','002')
assert new_driver.replace('002','001')==old_driver
driver=ROOT/'recovery/run_gate002.py';assert not driver.exists();driver.write_text(new_driver);driver.chmod(0o444)
dd=save(ROOT/'recovery/driver-delta002.json',{'old':pin(old_driver.encode()),'current':pin(new_driver.encode()),
    'old_complete_text':old_driver,'current_complete_text':new_driver,'edit':{'old':'001','new':'002','occurrences':old_driver.count('001')},
    'forward_exact':True,'reverse_exact':True,'policy_changes':[]})
ep=save(ROOT/'preparation/native-envelope002.json',{'schema':'AOneFiveNineEleven.NativePreparation.v2',
    'source':sp,'intake':ip,'index':ix,'source_delta':delta,'closure':cp,'source_copies':copy_pin,'plan':pp,
    'driver':pin(new_driver.encode()),'driver_delta':dd,'original_failed_gate':pin(failed.read_bytes()),
    'gate_status':'NOT_STARTED','invocation':'flock -x /dev/shm/p196_2fda_native149/native-heavy.lock python3 '+str(driver)})
print(json.dumps({'source':sp,'delta':delta,'intake':ip,'index':ix,'envelope':ep}))
