from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
P = ROOT / 'packet' if (ROOT / 'packet').is_dir() else ROOT
def fp(text):
    b = text.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),
            'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def header(text, name):
    m = re.search(r'^theorem ' + re.escape(name) + r'\b', text, re.M)
    assert m
    end = text.index(' :=',m.end())
    return text[m.end():end]
records=[]
def check(name,value):records.append({'name':name,'pass':bool(value)})
carrier=(P/'ExistingNeutralBandRunSupplier.lean').read_text()
audit=(P/'ExistingNeutralBandRunSupplierAudit.lean').read_text()
mapping=json.loads((P/'EXACT_DECLARATION_EXTRACTION.json').read_text())
delta=json.loads((P/'CONSUMER_IMPORT_DELTA.json').read_text())
foundation=json.loads((P/'FOUNDATION_COMPATIBILITY.json').read_text())
scope=json.loads((P/'SCOPE.json').read_text())
lookup=json.loads((P/'LOOKUP_SCOPE_AND_LIMITS.json').read_text())
check('carrier whole identity',fp(carrier)==mapping['carrier_source'])
check('literal audit whole identity',fp(audit)==mapping['carrier_audit'])
check('exactly13 copied declarations',len(mapping['declarations'])==13)
check('sole canonical Foundation import',re.findall(r'^import (.+)$',carrier,re.M)==['P196.Foundations.LychrelDigitSums'])
check('no Foundation declarations recopy',not re.search(r'^namespace (?:DecimalDigits|FoldedDecimal|Lychrel196)\b',carrier,re.M))
check('no private ID guessing','_private.' not in carrier and '_private.' not in audit)
check('no proof holes',not re.search(r'\b(?:sorry|admit|axiom|unsafe|run_cmd|native_decide)\b',carrier+'\n'+audit))
interface={}
for full,row in mapping['declarations'].items():
    src=(P/'reference'/(row['original_module'].replace('.','/')+'.lean')).read_text()
    body=row['declaration'];span=row['original_span']
    check(full+': original whole source pin',fp(src)==row['original_source'])
    check(full+': exact recorded source interval',src[span['start_character']:span['end_character_exclusive']]+'\n'==body)
    check(full+': exact declaration pin',fp(body)==row['declaration_binding'])
    check(full+': whole declaration copied exactly once',carrier.count(body)==1)
    check(full+': public visibility retained',row['visibility']=='public' and not body.startswith('private '))
    check(full+': dependencies are selected names',all(d in mapping['declarations'] for d in mapping['retained_dependency_edges'][full]))
    ns,name=full.rsplit('.',1)
    check(full+': namespace present',('namespace '+ns+'\n') in carrier and ('end '+ns+'\n') in carrier)
    if full in mapping['selected_public_interface']:
        old_header=header(src,name);new_header=header(carrier,name)
        check(full+': full source telescope/conclusion exact',old_header==new_header)
        literal_header=header(audit,'literal_'+name)
        interface[full]={'source_header':new_header,'source_header_binding':fp(new_header),
                         'literal_header':literal_header,'literal_header_binding':fp(literal_header),
                         'exact_existing_proof':row['declaration_binding']}
        check(full+': source axiom query','#print axioms '+full in carrier)
        check(full+': literal axiom query','#print axioms literal_'+name in audit)
check('four complete literal declarations',len(re.findall(r'^theorem literal_',audit,re.M))==4)
check('band literal equality uses Iff.rfl','PaperBandBudgets.Band q a b s ↔ (∀ i, a ≤ i → i < b → q i = s) := Iff.rfl' in audit)
check('band mirror complete application','exact PaperBandBudgets.band_mirror q L a b s ha hb hr' in audit)
check('band carry complete application','exact PaperBandBudgets.band_carry q L a b s ha hab hb hr i hi hj' in audit)
check('neutral output complete application','exact PaperBandBudgets.nine_run_no_overflow q L a b ha hab hb hr hg' in audit)
old=(P/'reference/UNADAPTED_CONSUMER.lean').read_text()
new=(P/'proposed_consumer/LowerFirstExitCarryPorts.lean').read_text()
old_audit=(P/'reference/UNADAPTED_CONSUMER_AUDIT.lean').read_text()
new_audit=(P/'proposed_consumer/LowerFirstExitCarryPortsAudit.lean').read_text()
operation=delta['operations'][0]
check('consumer old identity',fp(old)==delta['old'])
check('consumer new identity',fp(new)==delta['new'])
check('one import occurrence',old.count(operation['old'])==1 and new.count(operation['new'])==1)
check('exact one-line forward',old.replace(operation['old'],operation['new'],1)==new)
check('exact whole inverse',new.replace(operation['new'],operation['old'],1)==old)
check('complete literal consumer audit unchanged',old_audit==new_audit and fp(new_audit)==delta['audit_before_and_after'])
check('no executable authority',delta['activation'] is False and delta['native_authority'] is None and delta['new_object'] is None)
check('canonical Foundation logical name',foundation['current_foundation_object']['module']=='P196.Foundations.LychrelDigitSums')
check('exact accepted Foundation object',foundation['current_foundation_object']['binding']['bytes']==13922984 and foundation['current_foundation_object']['binding']['sha256']=='a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4')
check('physical object was authenticated',foundation['physical_existing_object_matches'] is True)
check('complete Foundation source',fp((P/'reference/FOUNDATION_SOURCE.lean').read_text())==foundation['foundation_source'])
check('no new namespace overlaps Foundation',foundation['namespace_collisions_with_complete_foundation_source']==[])
check('no separate Foundation module inferred',foundation['separate_Foundation_module_in_current_input_map'] is False)
check('bounded lookup not global absence',lookup['global_nonexistence_claim'] is False)
check('source hashes not inflated to native credit','Global source hash membership is not evidence' in lookup['saved_report_search']['qualification'])
check('no copied proof rewritten',mapping['copied_proof_bodies_changed']==0)
check('no new run theorem credited',mapping['new_mathematical_claims']==0 and scope['new_mathematical_result_claimed_for_copied_supplier'] is False)
check('no native action',scope['native_executions']==0 and mapping['native_executions']==0)
check('no resource reset',scope['original153_consumed_seconds']=='1177.128410577997596' and scope['original153_residual_seconds']=='22.871589422002404' and scope['new_resource_allowance'] is False)
check('original packet preserved',scope['source_736b_and_readback_0f644_remain_immutable'] is True)
check('P196 remains undecided',scope['P196']=='UNDECIDED')
result={'schema':1,'status':'PASS_SOURCE_DATA_ONLY' if all(r['pass'] for r in records) else 'FAILED_SOURCE_DATA',
        'checks':len(records),'failed':sum(not r['pass'] for r in records),'records':records,
        'proof_or_native_execution':False,'qualification':'Exact source reuse/import/interface checks only; carrier and consumer remain uncompiled.'}
(P/'PUBLIC_INTERFACE_BINDINGS.json').write_text(json.dumps({'schema':1,'selected_interfaces':interface,'type_alias_definitions':{n:mapping['declarations'][n]['declaration'] for n in ['PaperBulkArithmetic.ConstantRun','PaperBandBudgets.Band','PaperBandBudgets.kappa']}},indent=2,ensure_ascii=False)+'\n')
(P/'SOURCE_DATA.json').write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:result[k] for k in ['status','checks','failed']}))
if result['failed']:
    print(json.dumps([r for r in records if not r['pass']],indent=2));raise SystemExit(1)
