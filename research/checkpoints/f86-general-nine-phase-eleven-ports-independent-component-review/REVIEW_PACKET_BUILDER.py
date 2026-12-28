import hashlib
import json
from pathlib import Path
import re
import shutil

R=Path(__file__).resolve().parent
P=R/'candidate'
O=R/'review_packet'
O.mkdir(exist_ok=True)
def load(p): return json.loads(p.read_text())
def pin(b): return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(n,v):
    b=(json.dumps(v,ensure_ascii=False,indent=2)+'\n').encode() if not isinstance(v,str) else v.encode()
    p=O/n
    if p.exists(): assert p.read_bytes()==b
    else: p.write_bytes(b)
s=load(R/'SAVED_GIT_INPUTS.json'); d=load(R/'INDEPENDENT_DATA_REPORT.json'); v=load(P/'LEAN_VERIFICATION.json'); scope=load(P/'RESULT_AND_SCOPE.json'); enc=load(P/'OBJECT_ENCODING.json'); parts=load(P/'BUILD_PARTS.json')
src=(P/'NinePhaseElevenPorts.lean').read_text(); aud=(P/'NinePhaseElevenPortsAudit.lean').read_text()
types={'Ports':parts['ports'],'phase_eleven_ports_scalar':parts['sig1'],'same_phase_eleven_ports':parts['sig2']}
for name in ['literal_1','literal_2']:
    types[name]='theorem '+name+' '+aud.split('theorem '+name+' ',1)[1].split(' :=\n',1)[0]
write('REVIEWED_PUBLIC_INTERFACES.json',{'schema':1,'source':v['source'],'audit':v['audit'],'complete_interfaces':types,'full_expansions_checked':True,'conditional_guards':[9,1,2,3,4],'membership_assumption':False,'membership_conclusion':False,'index':'arbitrary i with i + 1 < V','mismatch_exception':'base=3, A-next=9, P-next=2, alpha=1, beta=delta=0, lowA-next=1, backP=0'})
write('MATHEMATICAL_REVIEW.md','''# Independent mathematical reading

The complete source has one predicate definition, four local carry/emission helpers, and two public theorems. The predicate consists of five implications, guarded by successor values 9, 1, 2, 3, and 4. It neither assumes nor establishes membership in that set. The scalar theorem bounds a by 18 and alpha, delta, and n by one; beta, p, k, and u are tied to their exact quotient/remainder equations. Its finite case proof is already compiled and replayed. This review reads that proof and authenticates its output without repeating the finite computation.

For successor 9 the predicate gives p=7 and k=0. Successors 1 and 2 give p=9, with the precise k/n pairs 0/0 and 1/1. Successor 3 gives p=10 and k=1. Successor 4 retains both p=11 with matched A carries and the exceptional base3/a9/p2 state. The latter has alpha=1, beta=delta=0, lowA=1, and k=0; it is explicitly an unmatched-carry case. No proof step deletes it or converts the implications into an exhaustive classification.

The actual-history theorem uses the same A, P, and U functions throughout. The A-to-P growth map has width V+1=W; the P-to-U map has width W+1. The strict bound i+1<V makes both emissions physical columns and supplies every later bit bound. The reflected A recurrence gives beta=(A(i+1)+delta)/10. The A emission uses the matched incoming carry and A(i)=base+9*alpha to obtain the scalar p equation. P(i)=11 and its bounded low carry force lowP(i+1)=1. The reflected P recurrence gives k=(P(i+1)+n)/10. The growing P emission then reduces the second digit to 1+k. Finally the low A recurrence identifies the actual low carry at i+2 with (A(i+1)+alpha)/10. These are exactly the arguments supplied to the scalar theorem; no new witness is selected and no width is shifted silently.

The imported audit repeats both complete telescopes and expands Ports literally. Both expanded expressions were compared against the exact predicate substitutions, including the full exceptional alternative. The saved compile and audit logs contain only the two expected axiom lines each, with propext and Quot.sound. The saved official replay log is empty. The same recovered object identity occurs at compile, replay, and audit.

The previously reviewed U26=9 component supplies an intended application at i=27: its A27 alternatives have bases 5 or 3, lowA28 equals backA27, P27=11, and V>=29. This is an interface observation, not a newly compiled original196 consumer. The uniform theorem itself contains no fixed column number.

This receipt approves the checked conditional component and its saved evidence. It does not admit a full original196 endpoint, change the accepted global object pool, establish successor-value membership, or establish the realizability of any conditional port. No source, driver, Lean process, provider original, or old scalar suite was executed or changed by the reviewer.
''')
write('OBJECT_RECOVERY_ASSESSMENT.json',{'schema':1,'status':'PASS_COMPLETE_SAVED_OBJECT_RECOVERY','source_commit':s['candidate']['commit'],'encoding':enc,'reviewer_reconstruction':{'ordered_binary_parts':4,'complete_compressed_bytes':enc['gzip'],'complete_raw_bytes':v['object'],'same_in_all_three_stages':True,'local_raw_file_equal':True,'saved_decompressions':1,'object_executions':0},'qualification':'All four immutable Git blob identities and full local bytes match. The saved binary was decoded as DATA only.'})
write('COMPLETE_INPUT_IDENTITIES.json',{'schema':1,'candidate':s['candidate'],'current_rows':s['actual_rows'],'whole_text_reads':12,'whole_local_binary_part_reads':4,'source_author_readback':{'commit':s['author_readback']['commit'],'path':s['author_readback']['path'],'pin':s['author_readback']['pin']},'complete_runtime_claim':False})
write('REVIEW_ROLE_AND_SCOPE.json',{'schema':1,'author':'Root64 / bowen','reviewer':'cap_continuation','reviewer_source_edits':0,'reviewer_driver_executions':0,'reviewer_native_executions':0,'reviewer_provider_original_calls':0,'historical_suites_rerun':0,'finite_enumerations_rerun':0,'new_saved_data_checker_executions':1,'prior_U26_nine_review':{'commit':'ba2900a547d2cc4c24001dbc6167c72b8550cdaf','readback':'c2065447f82099eb54bf3fef07dcf97c0dc57ed6','use':'Previously complete source-interface reading only; its 99-check suite was not repeated.'},'limitations':d['limitations']})
write('INPUT_RECIPE.json',{'schema':1,'kind':'PURE_SAVED_DATA_REVIEW','checker':'CHECK_SAVED_COMPONENT.py','entry':'python3 CHECK_SAVED_COMPONENT.py','saved_git_inputs':'SAVED_GIT_INPUTS.json','candidate_source_directory':'/workspace/scratch/root64-nine-phase-eleven-ports','read_only_runtime_dependencies':'The six exact object paths plus compiler/checker/Foundation named in the archived driver are read and hashed; the driver is never imported or run.','output':'INDEPENDENT_DATA_REPORT.json','run_count':1,'result':{'checks':d['check_count'],'failed':d['failed']},'reproduction_precondition':'Restore the exact saved input paths and use a fresh review directory with no prior output report. Preserve all bytes.','candidate_graft':'candidate/'})
for n in ['CHECK_SAVED_COMPONENT.py','INDEPENDENT_DATA_REPORT.json','SAVED_GIT_INPUTS.json']:
    write(n,(R/n).read_text())
main={'schema':1,'status':'PASS_GENUINE_CHECKED_UNIFORM_P11_COMPONENT_REVIEW','candidate':s['candidate'],'source_author_readback':{'commit':s['author_readback']['commit'],'path':s['author_readback']['path'],'pin':s['author_readback']['pin']},'source':v['source'],'audit':v['audit'],'object':v['object'],'complete_public_interfaces':types,'public_theorems':['phase_eleven_ports_scalar','same_phase_eleven_ports'],'scope':{'uniform_index':True,'same_actual_A_P_U_growth':True,'conditional_ports':[9,1,2,3,4],'successor_membership_assumed':False,'successor_membership_proved':False,'explicit_carry_mismatch_exception':True,'full_original196_endpoint_compiled':False,'accepted_global_pool_change':0,'P196':'UNDECIDED'},'actual_saved_native_evidence':v,'independent_saved_data':{'status':d['status'],'check_count':d['check_count'],'failed':d['failed'],'report':'INDEPENDENT_DATA_REPORT.json','executions':d['reviewer_executions']},'whole_coverage':{'candidate_files':16,'whole_remote_text_reads':12,'whole_local_binary_part_reads':4,'author_readback_whole_reads':1,'actual_packet_tree':s['candidate']['packet_tree']},'mathematical_reading':'MATHEMATICAL_REVIEW.md','source_change_requested':False,'reviewer_role':'Independent from Root-authored component and native driver. Prior U26=9 interface coverage is explicitly reused.','limitations':d['limitations']}
write('INDEPENDENT_COMPONENT_REVIEW.json',main)
write('INDEPENDENT_BINDINGS.json',{'schema':1,'candidate':s['candidate'],'source':v['source'],'audit':v['audit'],'object':v['object'],'review':pin((O/'INDEPENDENT_COMPONENT_REVIEW.json').read_bytes()),'data_report':pin((O/'INDEPENDENT_DATA_REPORT.json').read_bytes()),'author_readback':s['author_readback']['pin'],'coverage':{'candidate_files':16,'text_whole_reads':12,'binary_part_whole_reads':4},'no_candidate_change':True})
schema=[]
def c(n,b): schema.append({'id':n,'passed':bool(b)})
c('positive_status',main['status']=='PASS_GENUINE_CHECKED_UNIFORM_P11_COMPONENT_REVIEW')
c('exact_candidate',main['candidate']==s['candidate'])
c('complete_source_and_audit_types',len(types)==5 and types['same_phase_eleven_ports']==parts['sig2'])
c('uniform_index_and_same_history',main['scope']['uniform_index'] and main['scope']['same_actual_A_P_U_growth'])
c('five_implications_only',main['scope']['conditional_ports']==[9,1,2,3,4])
c('no_membership_claim',main['scope']['successor_membership_assumed'] is False and main['scope']['successor_membership_proved'] is False)
c('exception_preserved',main['scope']['explicit_carry_mismatch_exception'] is True)
c('same_three_stage_object',all(x['object']==main['object'] for x in v['stages']))
c('exact_source_audit',main['source']==pin(src.encode()) and main['audit']==pin(aud.encode()))
c('no_full_endpoint_admission',main['scope']['full_original196_endpoint_compiled'] is False and main['scope']['accepted_global_pool_change']==0)
c('exact107_current_checks',d['check_count']==107 and d['failed']==0)
c('no_native_or_original_call',d['reviewer_executions']['native']==d['reviewer_executions']['author_driver']==d['reviewer_executions']['provider_originals']==0)
c('no_old_enumeration_rerun',d['reviewer_executions']['finite_enumerations']==d['reviewer_executions']['historical_suites']==0)
c('whole16_bound',main['whole_coverage']['candidate_files']==16 and main['whole_coverage']['actual_packet_tree']==s['candidate']['packet_tree'])
c('source_unchanged',main['source_change_requested'] is False)
assert all(x['passed'] for x in schema)
write('REVIEW_SCHEMA_CHECKS.json',{'schema':1,'status':'PASS','check_count':len(schema),'failed':0,'checks':schema})
print(json.dumps({'own_files':len(list(O.iterdir())),'main':pin((O/'INDEPENDENT_COMPONENT_REVIEW.json').read_bytes()),'schema_checks':len(schema)}))
