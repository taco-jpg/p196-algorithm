from pathlib import Path
import json, hashlib, gzip, os

ROOT=Path(__file__).parent
MODULE='OneEightLow111OneFourReturnReduction'
def rawpin(b):
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
      'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write_json(p,j): p.write_text(json.dumps(j,indent=2,ensure_ascii=False)+'\n')

frame=Path('/workspace/scratch/uniform-future-nine-frame-0001/FutureNineFrame.lean')
(ROOT/'reference/FutureNineFrame.lean').write_bytes(frame.read_bytes())
q4peer=Path('/workspace/scratch/audit-u1-q4-odd-return-independent-review195-0001/packet/INDEPENDENT_SOURCE_REVIEW.json')
(ROOT/'reference/Q4_PARENT_GENUINE_SOURCE_REVIEW.json').write_bytes(q4peer.read_bytes())
cutdesc=Path('/workspace/scratch/cap-normal-sixteen-sixrows-future-cut-first-native-0001/CHECKED_PUBLICATION_COMPLETE.json')
(ROOT/'reference/CHECKED_FUTURE_CUT_PUBLICATION.json').write_bytes(cutdesc.read_bytes())
review_carrier=json.loads(gzip.decompress(Path('/workspace/scratch/uniform-u14-review-recovery195/FULL_PACKET.json.gz').read_bytes()))
for row in review_carrier['files']:
    if row['path']=='review/INDEPENDENT_SOURCE_REVIEW.json':
        (ROOT/'reference/CANONICAL_FILTER_GENUINE_SOURCE_REVIEW.json').write_text(row['content'])

old=(ROOT/'history/uncompiled_draft01'/(MODULE+'.lean')).read_text()
new=(ROOT/'draft'/(MODULE+'.lean')).read_text()
addition=(ROOT/'RETURN_STEP_PROOF.lean.part').read_text()
marker='\n#check same_low111_one_q_four_same_witness_reduction\n'
queries='#check same_q4_five_existing_return_step\n#print axioms same_q4_five_existing_return_step\n'
assert new.count('\n'+addition+marker)==1
inverse=new.replace('\n'+addition+marker,marker,1).replace(queries,'',1)
assert inverse==old
write_json(ROOT/'DRAFT_EXTENSION_INVERSE.json',{
 'status':'PASS_EXACT_UNCOMPILED_DRAFT_EXTENSION','before':rawpin(old.encode()),'after':rawpin(new.encode()),
 'inserted_complete_public_declaration':addition,'inserted_queries':queries,'full_inverse_exact':True,
 'proof_or_native_execution_in_draft_history':False,
 'preassembly_part_typo_correction':{'old':'(hQ : Admissible L (nextColumns (nextColumns U L) L) L))',
   'new':'(hQ : Admissible L (nextColumns (nextColumns (nextColumns U L) L) L))',
   'scope':'Only an unassembled newly written return-step part; no previous candidate or native result changed.'}})

source_pin=rawpin((ROOT/'draft'/(MODULE+'.lean')).read_bytes())
audit_pin=rawpin((ROOT/'draft'/(MODULE+'Audit.lean')).read_bytes())
scope={
 'status':'SOURCE_ONLY_UNCOMPILED','module':MODULE,'namespace':'P196.Research.'+MODULE,
 'author':'uniform_gluing','source':source_pin,'audit':audit_pin,
 'public_arities':[26,10,26],'original26_telescope_preserved':True,'new_caller_premises':0,
 'same_finish_base_run':True,'complete_parent_first_conjunct':True,
 'direct_imports':[
  {'module':'OneEightLow111OneFourOddReturn','status':'SOURCE_ONLY_UNCOMPILED',
   'source_commit':'90e23eedb2e1ee9fd8d7e6e23e68d5aab3812675','readback_commit':'6834df1d2ef72b51275a186b38318cdc049a087f',
   'root':'research/checkpoints/low111-u1-q4-odd-return-source195',
   'genuine_review':'798e6cfe58146cebf9d0fcc64c9606825ec13997','genuine_readback':'f226950abd9520e85bf22dfda85ab7e42267d47e'},
  {'module':'OneEightLow111UpperCanonicalFilter','status':'SOURCE_ONLY_UNCOMPILED_AT_RETAINED_AUTHORITY',
   'source_commit':'c543acf78ef5e694f56f9dd5af949abd1d02e485','readback_commit':'6fedb24298572b17e59858c65b36d9839e0ed62c',
   'root':'research/checkpoints/upper-canonical-filter-source195',
   'genuine_review':'355445299671219df074867a22334dfbf94cba85','genuine_readback':'689b355186fe2661e5e94b37c72e0625116a4354',
   'review_involvement_disclosed':'uniform_gluing reviewed this prior supplier; the new source still requires a different reviewer.'},
  {'module':'NormalSixteenSixRowsFutureCut','status':'THREEPASS_CHECKED_COMPONENT_REUSED',
   'checked_commit':'e0b285fc2154d086b278afa291147b2d3a4fc4b3','readback_commit':'25e06e2ee122bcd24eb6b8624e58021267cbe13c',
   'root':'research/checkpoints/f86-normal-sixteen-sixrows-future-cut-checked','replayed_here':False}],
 'other_reuse':[
  'same_six_matched_seven_high111_impossible: exact retained public exclusion, no new proof credit.',
  'same_matched_large_zero_low_two_high_zero_impossible: exact retained public exclusion, no canonical-future premise.',
  'same_upper_four_low_zero_successor: complete existing P-only successor result, same returned endpoint.',
  'same_head_ten_upper_reflected_zero: retained public source API; full Reflected literal admission remains pending after its latest failed audit.',
  'NineZeroLowFutureTransition is used only at the original low-Q-one boundary, never substituted at the new low-Q-zero endpoint.'
 ],
 'remaining_open':['base9 Q14/Q15 continuation','base5 successor branches with Q not equal to9','full A-ancestor phase reintegration'],
 'native_runs':0,'controller_runs':0,'old_source_suites_repeated':0,'finite_enumerations':0,
 'new_object':None,'native_acceptance':False,'independent_current_review':None,
 'publication_status':'LOCAL_COMPLETE_ROOT_CENTRAL_PUBLICATION_PENDING','P196':'UNDECIDED'}
write_json(ROOT/'SOURCE_SCOPE.json',scope)

selected=[
 'ASSEMBLE_SOURCE.py','CHECK_CURRENT_SOURCE_DATA.py','SEAL_LOCAL_SOURCE.py',
 'FUTURE_PROOFS.lean.part','ENDPOINT_PROOFS.lean.part','REFINEMENT_PROOF.lean.part',
 'PUBLIC_PROOF.lean.part','RETURN_STEP_PROOF.lean.part','REENTRY_ANALYSIS.md',
 'SOURCE_ASSEMBLY.json','CURRENT_SOURCE_DATA_REPORT.json','PUBLIC_INTERFACES.json',
 'DRAFT_EXTENSION_INVERSE.json','SOURCE_SCOPE.json']
selected += [str(p.relative_to(ROOT)) for p in sorted((ROOT/'draft').iterdir())]
selected += [str(p.relative_to(ROOT)) for p in sorted((ROOT/'reference').iterdir())]
selected += [str(p.relative_to(ROOT)) for p in sorted((ROOT/'history/uncompiled_draft01').iterdir())]
packet=ROOT/'packet';packet.mkdir(exist_ok=False)
files=[]
for rel in selected:
    p=ROOT/rel; b=p.read_bytes(); dest=packet/rel;dest.parent.mkdir(parents=True,exist_ok=True)
    os.link(p,dest)
    files.append({'path':rel,'binding':rawpin(b),'content':b.decode()})
readback=[]
for row in files:
    b=(packet/row['path']).read_bytes()
    assert rawpin(b)==row['binding'] and b.decode()==row['content']
    readback.append({'path':row['path'],**row['binding'],'whole_readback':True})
readback_body={'status':'PASS_COMPLETE_LOCAL_WHOLE_READBACK','files':readback,'native_runs':0,
 'remote_publication':None,'source_status':'SOURCE_ONLY_UNCOMPILED'}
write_json(ROOT/'LOCAL_READBACK.json',readback_body)
raw=(json.dumps({'status':'SOURCE_ONLY_UNCOMPILED','files':files},indent=2,ensure_ascii=False)+'\n').encode()
compressed=gzip.compress(raw,mtime=0)
(ROOT/'FULL_PACKET.json.gz').write_bytes(compressed)
restored=json.loads(gzip.decompress(compressed))
assert len(restored['files'])==len(files)
for row in restored['files']:
    assert rawpin(row['content'].encode())==row['binding']
descriptor={'status':'LOCAL_COMPLETE_SOURCE_ONLY_UNCOMPILED','packet_directory':str(packet),
 'source':{'path':'draft/'+MODULE+'.lean',**source_pin},
 'audit':{'path':'draft/'+MODULE+'Audit.lean',**audit_pin},
 'public_arities':[26,10,26],'whole_body_count':len(files),
 'current_data':rawpin((ROOT/'CURRENT_SOURCE_DATA_REPORT.json').read_bytes()),
 'readback':{'path':str(ROOT/'LOCAL_READBACK.json'),**rawpin((ROOT/'LOCAL_READBACK.json').read_bytes())},
 'compressed_carrier':{'path':str(ROOT/'FULL_PACKET.json.gz'),**rawpin(compressed)},
 'expanded_carrier':rawpin(raw),'source_only':True,'native_runs':0,'old_suites_repeated':0,
 'remote_publication':None,'current_independent_review':None}
write_json(ROOT/'LOCAL_COMPLETE.json',descriptor)
print(json.dumps(descriptor))
