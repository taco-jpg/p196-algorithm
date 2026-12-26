from pathlib import Path
import hashlib,json,shutil,subprocess,sys
P=Path(__file__).resolve().parent
def pin(raw):
 b=raw.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read(n):return(P/n).read_text()
def save(n,v):(P/n).write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
meta=json.loads(read('ENDPOINTS.json'))
provenance={
 'schema':'p196-source-provenance-v1','module':meta['module'],
 'literal_imports':['P196.Direct196Nongrowth.OneLowTwoBackEightDeparture'],
 'parent':{'packet_git_blob':'beb99a01204fab334a30fb2592dbdc8e713320a4','packet_bytes':486979,'packet_sha256':'95ae0ae4f96ff23482d903162d2f92eb1561f8f5da5ee738f43da39b52ad0b4c','source':pin(read('context/OneLowTwoBackEightDeparture.lean.txt')),'source_review_git_blob':'97e0010954d7e9434bcb8bc23cf2a64403027826','source_review_checks':206,'source_review_findings':19,'native_status':'Root reported original attempt1 all three stages PASS with unchanged source; this author did not execute, collect, or admit that original. Formal custody/admission remains Root-owned.','reported_result_path':'/workspace/scratch/ab208c869d0b/research_cache/eight_departure_native/attempt1/RESULT.json'},
 'root_boundary':{'source_owner':'55959f463db0809c544a9009fd816739ad6db07d','source_git_blob':'139d6701dc53c4101444fd641a96917c2d38aa4b','source':pin(read('context/OneLowTwoBackBoundary.lean.txt')),'role':'Exact public point body is an inverse-bound adapter template; no acceptance is inherited by changed premises or result.'},
 'room_helper':{'packet_git_blob':'ce9ccacce6ac2c2f6af8d8911f385cf4b947dfb4','source':pin(read('context/OneLowTwoBackOddDeparture.lean.txt')),'helper':'room_from_zero_low_one_back','review_git_blob':'b5b45b526a3f77cda7b55b0951ec86c6eb68aacd','review_checks':279,'review_findings':20,'status':'Literal source-reviewed private-body copy only. No imported object or native acceptance is claimed.'},
 'actual_history':{'packet_git_blob':'cc80841a2829be4eb350802fc255224cdb07195a','source_git_blob':'5b3fb39c6157860461d4780755f8e8a26abbd4a4','source':pin(read('context/OneTenZeroElevenAdvance.lean.txt')),'endpoint':'one_ten_zero_paired_eleven_advance','role':'Held SAME-branch u0=1/u1=7 supply, source-only caller context; neither is invented by this packet.'},
 'foundation':{'source_owner':'14af1030b46be34fa35823937e2e884699071665','source':pin(read('context/LychrelDigitSums.lean.txt')),'role':'Exact admissibility/reflection/carry interfaces; no old compilation.'},
 'copied_private_helpers':json.loads(read('COPIED_HELPERS.json')),
 'point_adapter':{'path':'POINT_ADAPTER.json','reversible_edits':12},
 'scope':{'public_endpoints':3,'argument_counts':[15,24,32],'whole_selected_parent':True,'same_selected_witness':True,'original_n_and_pairs':'Preserved in caller; this module introduces no replacement witness.','added_actual_u1_premise':False,'remaining_strict_states':['U4/T9/R9/Q9; next low001/back110; E1/10','U7/T14/R9/Q9; next low011/back010; E4/13'],'selected_equality':'All original alternatives and Q10/11/14 rows retained.'},
 'status':'Complete source candidate with data-only author checks; independent source review and new native verification pending.',
 'native_execution_by_author':False,'provider_original_acquisition':False,'ref_or_main_mutation':False,
 'git_pin_semantics':'File Git IDs are computed identities unless accompanied by a separately returned create_blob receipt. The final packet receives its own genuine creation/readback record outside this file.'
}
provenance['revision']='V2_ALIAS_REPAIR'
provenance['repair']=json.loads(read('REPAIR.json'))
provenance['original_packet_git_blob']='cc5d58fda4de6c2d7f133ad614beb89b69268948'
provenance['original_native_status']='Observed Root original attempt1 compile exit1 with four alias errors; no original object/replay/audit acceptance. Repaired source has no native execution by this author.'
save('PROVENANCE.json',provenance)
names=[
 'OneLowTwoBackThreeAdvance.lean.txt','ImportedAudit.lean.txt','ENDPOINTS.json','CONSTRUCTION.json',
 'Definitions.lean.inc','PrivateScalar.lean.inc','PrivatePhysical.lean.inc','PublicPoint.lean.inc',
 'PublicPhysical.lean.inc','PublicSelected.lean.inc','SelectedProof.lean.inc','COPIED_HELPERS.json','POINT_ADAPTER.json',
 'build_source.py','check_source.py','freeze_packet.py','AUTHOR_CHECKS.json','PROOF.md','PROVENANCE.json',
 'context/ParentConstruction.json','context/ParentImportedAudit.lean.txt','context/OneLowTwoBackEightDeparture.lean.txt',
 'context/OneLowTwoBackBoundary.lean.txt','context/OneTenZeroElevenAdvance.lean.txt',
 'context/OneLowTwoBackOddDeparture.lean.txt','context/LychrelDigitSums.lean.txt']
names+=['REPAIR.json','history/ORIGINAL_SOURCE.lean.txt','history/ORIGINAL_SELECTED_PROOF.lean.inc','history/ORIGINAL_PUBLIC_SELECTED.lean.inc','history/ORIGINAL_AUTHOR_CHECKS.json','history/compile.log','history/compile.json','history/ROOT_ORIGINAL_RESULT.json']
target=P/'reproduction_workspace'
target.mkdir(exist_ok=True)
for n in names:
 q=target/n;q.parent.mkdir(parents=True,exist_ok=True);q.write_text(read(n))
report_before=read('AUTHOR_CHECKS.json')
completed=subprocess.run([sys.executable,str(target/'check_source.py')],cwd=target,text=True,capture_output=True)
(P/'REPRODUCTION_STDOUT.txt').write_text(completed.stdout)
(P/'REPRODUCTION_STDERR.txt').write_text(completed.stderr)
assert completed.returncode==0,completed.stderr
assert (target/'AUTHOR_CHECKS.json').read_text()==report_before
outputs=['OneLowTwoBackThreeAdvance.lean.txt','ImportedAudit.lean.txt','ENDPOINTS.json','CONSTRUCTION.json','AUTHOR_CHECKS.json']
for n in outputs:assert (target/n).read_text()==read(n),n
save('REPRODUCTION.json',{'schema':'p196-data-source-reproduction-v1','command':['python','check_source.py'],'exit_code':completed.returncode,'input_count':len(names),'input_pins':{n:pin(read(n)) for n in names},'exact_outputs':{n:pin(read(n)) for n in outputs},'stdout':pin(completed.stdout),'stderr':pin(completed.stderr),'complete_report_byte_equal':True,'executed':'Python source generator/checker only. No Lean, native checker, provider or ref operation.','source_status':'SOURCE_ONLY_PENDING_NATIVE'})
names+=['REPRODUCTION.json','REPRODUCTION_STDOUT.txt','REPRODUCTION_STDERR.txt']
files={n:{'content':read(n),**pin(read(n))} for n in names}
author=json.loads(read('AUTHOR_CHECKS.json'))
packet={'schema':'p196-complete-source-packet-v1','task':'SAME strict-U3 following profile and actual-history U6 boundary exclusion','module':meta['module'],'status':'source-only; author data checks passed; independent review and native verification pending','source_path':'OneLowTwoBackThreeAdvance.lean.txt','audit_path':'ImportedAudit.lean.txt','full_endpoint_count':3,'endpoint_argument_counts':[15,24,32],'file_count':len(files),'source':pin(read('OneLowTwoBackThreeAdvance.lean.txt')),'audit':pin(read('ImportedAudit.lean.txt')),'author_check':{'checks':author['checks_passed'],'findings':author['findings_count'],'path':'AUTHOR_CHECKS.json',**pin(read('AUTHOR_CHECKS.json'))},'reproduction_path':'REPRODUCTION.json','native_status':'NOT_RUN_BY_AUTHOR','acceptance_status':'NOT_CLAIMED','files':files}
packet['revision']='V2_ALIAS_REPAIR'
packet['original_packet_git_blob']='cc5d58fda4de6c2d7f133ad614beb89b69268948'
packet['exact_proof_substitutions']=4
packet['full3_audit_unchanged']=True
save('SOURCE_PACKET.json',packet)
save('SOURCE_PACKET_PIN.json',{**pin(read('SOURCE_PACKET.json')),'created_git_blob':False,'full_remote_readback':False})
print(json.dumps({'file_count':len(files),'packet':pin(read('SOURCE_PACKET.json')),'checks':author['checks_passed'],'findings':author['findings_count'],'source':packet['source'],'audit':packet['audit']}))
