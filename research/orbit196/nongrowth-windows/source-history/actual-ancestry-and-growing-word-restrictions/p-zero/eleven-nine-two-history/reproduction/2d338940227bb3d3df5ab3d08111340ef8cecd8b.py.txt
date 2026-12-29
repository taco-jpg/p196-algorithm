from pathlib import Path
import hashlib,json,os,stat
ROOT=Path('/workspace/scratch/p196-manager365-native-recovery/recovered153-cap-eleven-nine-two')
MODULE='P196.Actual196TwoFourteenPZeroAOneElevenNine'
def pin(b):
 return dict(blob=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),sha256=hashlib.sha256(b).hexdigest(),bytes=len(b))
def save(path,value):
 raw=(json.dumps(value,indent=2)+'\n').encode();path.parent.mkdir(parents=True,exist_ok=True)
 assert not path.exists(),str(path);path.write_bytes(raw);return pin(raw)
old=(ROOT/'source001/P196/Actual196TwoFourteenPZeroAOneElevenNine.lean').read_text()
groups=[
 ('open Actual196FourteenSourceNineReturnSlice\n','open Actual196FourteenSourceNineReturnSlice (nongrowing_eighteen_upper_one_impossible)\n'),
 ('    (a z : Nat) (ha : a < 19) (hz : z < 2)\n','    (a z : Nat) (_ha : a < 19) (hz : z < 2)\n'),
 ('    ElevenNineTwoEarlierHistory t L d e v n := by\n  obtain','    ElevenNineTwoEarlierHistory t L d e v n := by\n  have hkeep := hports\n  obtain'),
 ('  exact ⟨hports,f,K,wordPrefix (columnSum f K) 4,\n','  exact ⟨hkeep,f,K,wordPrefix (columnSum f K) 4,\n')
]
new=old;edits=[]
for a,b in groups:
 assert new.count(a)==1,a
 edits.append({'old':a,'new':b,'occurrences':1});new=new.replace(a,b)
back=new
for e in reversed(edits):
 assert back.count(e['new'])==1
 back=back.replace(e['new'],e['old'])
assert back==old
sp=pin(new.encode());src=ROOT/'source002/P196/Actual196TwoFourteenPZeroAOneElevenNine.lean'
src.parent.mkdir(parents=True,exist_ok=True);assert not src.exists();src.write_text(new);src.chmod(0o444)
failure=ROOT/'native/gate001/result.json';log=ROOT/'native/gate001/strict-build.log'
assert json.loads(failure.read_text())['status']=='FAILED_ELEVEN_NINE_TWO_STRICT'
delta={'schema':'AOneElevenNineTwo.ObservedRepair.v1','old_source':pin(old.encode()),'current_source':sp,'old_complete_text':old,'current_complete_text':new,'edits':edits,'forward_exact':True,'reverse_exact':True,'failed_gate':pin(failure.read_bytes()),'failed_log':pin(log.read_bytes()),'statement_changes':[],'public_binder_alpha_changes':[{'declaration':'nine_lower_zero_upper_one_cases','old':'ha','new':'_ha'}],'scope':'Fix only observed namespace ambiguity, unused-binder warning, and consumed hypothesis name; no new mathematical assumption or endpoint.'}
dp=save(ROOT/'preparation/source-repair002.json',delta)
intake=json.loads((ROOT/'preparation/source-intake001.json').read_text())
intake.update(schema='AOneElevenNineTwo.SourcePreparation.v2',source=sp,previous_source_intake=pin((ROOT/'preparation/source-intake001.json').read_bytes()),observed_repair=dp,original_failed_gate=pin(failure.read_bytes()),original_failed_log=pin(log.read_bytes()))
intake['counts']['historical_failed_strict_invocations']=1
ip=save(ROOT/'preparation/source-intake002.json',intake)
index=json.loads((ROOT/'preparation/source-index001.json').read_text());index.update(schema='AOneElevenNineTwo.SourceInputIndex.v2',intake=ip)
index['artifacts'].update(source=sp,observed_repair=dp,original_source=pin(old.encode()),original_failed_gate=pin(failure.read_bytes()),original_failed_log=pin(log.read_bytes()))
ixp=save(ROOT/'preparation/source-index002.json',index)
closure=json.loads((ROOT/'recovery/minimal-closure001.json').read_text())
assert closure['rows'][-1]['module']==MODULE
closure['rows'][-1]['source']=sp
closure['current_source_history']={'original_source':pin(old.encode()),'delta':dp,'original_failed_gate':pin(failure.read_bytes())}
cp=save(ROOT/'recovery/minimal-closure002.json',closure)
source_copies=[]
for row in closure['rows']:
 rel=row['module'].replace('.','/')+'.lean'
 source=src if row['module']==MODULE else ROOT/'native/sources001'/rel
 raw=source.read_bytes();assert pin(raw)==row['source']
 assert source.stat().st_nlink==1 and not source.is_symlink() and stat.S_IMODE(source.stat().st_mode)==0o444
 dest=ROOT/'native/sources002'/rel;dest.parent.mkdir(parents=True,exist_ok=True);assert not dest.exists()
 with dest.open('xb') as f:f.write(raw);f.flush();os.fsync(f.fileno())
 dest.chmod(0o444);assert pin(dest.read_bytes())==row['source']
 source_copies.append({'from':str(source),'to':str(dest),'identity':row['source']})
copy_pin=save(ROOT/'recovery/source-copy002.json',{'schema':'AOneElevenNineTwo.SourceCopy.v2','sources':source_copies,'count':129,'existing_exact_objects_reused':128,'parent_proof_invocations':0})
plan=json.loads((ROOT/'recovery/gate-plan001.json').read_text());plan.update(source=sp,expected_parent_closure=cp,source_only_intake=ip,source_only_index=ixp)
pp=save(ROOT/'recovery/gate-plan002.json',plan)
old_driver=(ROOT/'recovery/run_gate001.py').read_text();new_driver=old_driver.replace('001','002')
assert new_driver.replace('002','001')==old_driver
driver=ROOT/'recovery/run_gate002.py';assert not driver.exists();driver.write_text(new_driver);driver.chmod(0o444)
dd=save(ROOT/'recovery/driver-delta002.json',{'old':pin(old_driver.encode()),'current':pin(new_driver.encode()),'old_complete_text':old_driver,'current_complete_text':new_driver,'edit':{'old':'001','new':'002','occurrences':old_driver.count('001')},'forward_exact':True,'reverse_exact':True,'policy_changes':[]})
envelope={'schema':'AOneElevenNineTwo.NativePreparationEnvelope.v2','source':sp,'source_intake':ip,'source_index':ixp,'source_repair':dp,'closure':cp,'source_copies':copy_pin,'plan':pp,'driver':pin(new_driver.encode()),'driver_delta':dd,'historical_failed_gate':pin(failure.read_bytes()),'new_native_gate':'NOT_STARTED','invocation':'flock -x /dev/shm/p196_2fda_native149/native-heavy.lock python3 '+str(driver)}
ep=save(ROOT/'preparation/native-envelope002.json',envelope)
print(json.dumps({'envelope':ep,'source':sp,'intake':ip,'index':ixp,'delta':dp,'closure':cp,'driver':pin(new_driver.encode())}))
