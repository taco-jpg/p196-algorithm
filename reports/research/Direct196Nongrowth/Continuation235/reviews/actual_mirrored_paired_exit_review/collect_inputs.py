#!/usr/bin/env python3
import hashlib,json,sys
from pathlib import Path
ROOT=Path('/workspace/scratch/ab208c869d0b');OUT=Path(__file__).parent
def guard(e,a):
 if e in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect'}:raise RuntimeError('DATA-only '+e)
sys.addaudithook(guard)
def pin(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
names={
 'current_packet':'research_cache/actual_mirrored_paired_exit_r1/SOURCE_PACKET.json',
 'original_packet':'research_cache/actual_mirrored_paired_exit/SOURCE_PACKET.json',
 'parent_source':'research_cache/remaining12_delimiter_r1/ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredInlet.lean.txt',
 'parent_audit':'research_cache/remaining12_delimiter_r1/ImportedAudit.lean.txt',
 'parent_source_review':'research_cache/remaining12_delimiter_review/REVIEW.json',
 'parent_original_review':'research_cache/remaining12_original_review/ORIGINAL_12_REVIEW.json',
 'paired_source':'research_cache/fourteen_physical_core_native/attempt1/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.lean',
 'helper_source':'research_cache/actual_remaining_native/12/attempt2/work/P196/Direct196Nongrowth/ElevenSixFourteenCoupledPrefix.lean',
 'nat_basic':'runtime_recovery/runtime36/lean4/src/lean/Init/Data/Nat/Basic.lean',
 'original_activation':'research_cache/actual_mirrored_paired_exit_native/attempt1/ACTIVATION.json'}
files={}
for k,rel in names.items():
 p=ROOT/rel;b=p.read_bytes();files[k]={'local_path':str(p),**pin(b),'content':b.decode(),'whole_text_actually_read':True}
sp=json.loads((ROOT/'research_cache/odd_seven_corridor/SOURCE_PACKET.json').read_text());raw=sp['files']['context/ACCEPTED_SUPPLIER_RECORDS.json']['content'];row=json.loads(raw)['accepted']['five_four_mirrored_paired_first_exit2']
supplier={'qualification':'Existing accepted-record projection from the complete previously authenticated5e2b source packet, not a new native or binary intake.','packet':pin((ROOT/'research_cache/odd_seven_corridor/SOURCE_PACKET.json').read_bytes()),'member':pin(raw.encode()),'record':row}
fd=ROOT/'research_cache/actual_mirrored_paired_exit_native/attempt1';module=json.loads(files['original_activation']['content'])['module'];rel=module.replace('.','/')
absences={n:not (fd/n).exists() for n in ['work/'+rel+'.olean','evidence/replay.json','evidence/replay.log','evidence/audit.json','evidence/audit.log']}
x={'schema':'p196-actual13-paired-r1-independent-source-input-v1','files':files,'existing_supplier':supplier,'original_failure_absences':absences,'execution':{'native':0,'provider_original':0,'ref_actions':0}}
b=(json.dumps(x,ensure_ascii=False,indent=2)+'\n').encode();(OUT/'INPUTS.json').write_bytes(b);print(json.dumps({'inputs':pin(b),'native':0}))
