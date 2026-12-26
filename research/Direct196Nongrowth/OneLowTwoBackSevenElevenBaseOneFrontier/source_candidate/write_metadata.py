from pathlib import Path
import json,hashlib
P=Path(__file__).resolve().parent
def read(n):return(P/n).read_text()
def pin(s):
 b=s.encode();return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(n,x):(P/n).write_text(json.dumps(x,indent=2,ensure_ascii=False)+'\n')
m=json.loads(read('ENDPOINTS.json'));c=json.loads(read('CONSTRUCTION.json'))
receipt=json.loads(read('context/GenericPublicationReceipt.json')) if (P/'context/GenericPublicationReceipt.json').exists() else None
save('PROVENANCE.json',{'schema':'p196-seven-eleven-base-one-frontier-provenance-v1','module':m['module'],'source':m['source'],'audit':m['audit'],'status':'SOURCE_ONLY_NATIVE_PENDING','parent_packet':'ed0645756f042df94b413e17a3114a07f09440b7','parent_source':pin(read('context/FiniteCorridor.lean.txt')),'generic_source':pin(read('context/BaseOneStop.lean.txt')),'generic_packet':receipt['packet']['sha'] if receipt else 'PENDING_CREATION_RECEIPT','public_argument_counts':[32],'actions':{'native':0,'provider_original':0,'ref_main':0,'new_scalar_table':0,'acceptance_claim':False},'public_domain':'Exact original32 bytes and order, with the entire ed064 result retained.','first_digit':'The original hFirst:u0=1 discharges the new generic conclusion guard internally.','same_witness':'Every existing currentStop with the exported parent fields is refined universally. No stop is selected again.','prior_parent_binding':'ed064 ->8190 ->13600; no new native result is inferred.'})
save('FRONTIER.json',{'whole_parent':'SevenElevenBaseOneSelectedProgress','original_arguments':c['parent_arguments'],'same_currentStop_fields':['i+10≤currentStop','currentStop≤selected','currentStop<E','Frame base1','U in4/6/8','selected equality implies U8'],'retained_profile':'BaseOneStopProfile','u4_successor_result':'Entire BaseOneAdvancedComplete plus BaseOneSurvivingDeparture','selected_E_result':'BaseOneEndpointDeparture','guard_discharged_by_original_argument':'hFirst:u0=1','added_domain_hypotheses':0,'native_status':'PENDING'})
(P/'PROOF.md').write_text('''# Original32 endpoint frontier

The complete ed064 result is retained. The public domain is exactly the existing original32 contract, including hFirst:u0=1. The same universal currentStop fields used previously supply the new25-argument generic endpoint. Its leading-digit guard is discharged with hFirst, so the current U4 branch receives the complete successor profiles even when selected=E.

The old stop, selected certificate, origin, earlier equality cases, ordered paired witnesses and guarded return all remain. No new witness selection, scalar proof or domain hypothesis is introduced. The actual remaining departures are U4, U7 or U8 at the first successor; at the ancestor endpoint the following U7/U8 or U13 branches remain explicit. This source does not replace those alternatives by an unsupported return guard.

The full audit expands the complete old parent and new profiles with hygienic local binders. Python data reproduction only is authorized here; native/admission status remains pending.
''')
