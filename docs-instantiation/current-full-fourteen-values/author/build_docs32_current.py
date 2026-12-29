from p196_io import *
import copy

BASE=ROOT/'docs32/before'
RECORDS=BASE/'records/after'

def read(path): return json.loads(path.read_bytes())
def put(name,value):
    return save('docs32/current-source/'+name,value if isinstance(value,bytes) else encode(value))
def apply(body,spans):
    out=[]; pos=0
    for s in spans:
        a=s['old'].encode(); b=s['new'].encode(); p=s['offset']
        assert p>=pos and body[p:p+len(a)]==a
        out.extend((body[pos:p],b)); pos=p+len(a)
    return b''.join(out+[body[pos:]])
def inverse(spans):
    out=[]; delta=0
    for s in spans:
        out.append({'offset':s['offset']+delta,'old':s['new'],'new':s['old']})
        delta+=len(s['new'].encode())-len(s['old'].encode())
    return out

old_docs_body=(RECORDS/'inputs/docs32-correspondence.before.json').read_bytes()
old_docs=json.loads(old_docs_body)
old_norm_body=(RECORDS/'inputs/docs32-normalized.before.json').read_bytes()
old_norm=json.loads(old_norm_body)
old_contract_body=(RECORDS/'inputs/existing-native-value-contract.json').read_bytes()
old_contract=json.loads(old_contract_body)
old_prefix=old_docs['files'][3]['source_to_current'][0]['new']
FIELDS=['full_execution','full_artifact_identity','full_original_report_identity',
 'full_literal_audit_acceptance','full_independent_acceptance','incoming_full_type_audit_identity',
 'twelve_full_type_audit_identity','fourteen_full_type_audit_identity','one_low_full_type_audit_identity',
 'full22_full_type_audit_identity','native_packaging_execution','native_output_export_receipt',
 'composition_validation_identity','current_native_identity_acceptance']
assert len(FIELDS)==len(set(FIELDS))==14
native_source={'commit':'00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1','tree':'cf93856c95ce7cdbc468fee77003b0610adbdadd'}
scope={'modules':7492,'projects':685,'endpoint_entries':13362,'mathematical_inputs':8181,'native_inputs':8185}
fixed={'native_source':native_source,'current_scope':scope,'compiler_policy':'lean419-compiler-explicit-j1-v1',
 'required_fresh_official_replays':7492,'accepted_unchanged_count_required':0,'expected_native_package_outputs':7}
publication=old_prefix[old_prefix.index('### Publication gate evidence'):]
command='python3 tools/check_composed_evidence.py --root . --baseline docs/audit/history/full_current_b1e3256.tar --extension docs/audit/history/native_delta_one_low_three.json --include-inputs'
assert publication.count(command)==1
publication=publication.replace(command,'python3 tools/check_composed_evidence.py --root . --baseline docs/audit/history/full_current_canonical.tar --include-inputs')
prefix='''# Verification evidence

## Current active verification

**Native evidence and publication checks have separate acceptance scopes.** Complete native coverage requires successful compilation, official kernel replay and the axiom audit of every registered endpoint for the exact mathematical inputs. The current route verifies the complete subject-layout source identified below. The original `Decimal196Conjecture` remains unresolved.

The [authoritative obligation table](OPEN_PROBLEMS.md#authoritative-obligation-table) names the remaining exact mathematical and formalization obligations, links each to its source and established statements, and preserves its hypotheses. It keeps the original196 all-time question, actual orbit entry, First228 physical witness and source-to-physical realization, and conditional transport obligations separate. [FORMALIZATION_BACKLOG](FORMALIZATION_BACKLOG.md) is a generated document-coverage queue; its counts do not identify missing theorems or discharge those obligations. Unreviewed, incorrect, failed and conditional source classifications retain their stated meanings.

Run `python3 tools/verify.py` from the repository root for a full invocation; the report option and source-only checks are described [below](#reproduce-the-active-checks). The [canonical composed-evidence consumer](../tools/check_composed_evidence.py), invoked with the baseline TAR and `--include-inputs`, checks the actual current import closure, registry contracts, source identities and complete mathematical-input map. Every current module and endpoint needs an accepted original execution scope. Counts, renamed modules or publication metadata do not supply that scope.

### Native evidence for the subject-layout source

The full native source is commit `00e9c97a41d83ffadd6df6d20d6f8a0c3079adf1`, tree `cf93856c95ce7cdbc468fee77003b0610adbdadd`: **7,492 modules, 685 registered projects, 13,362 endpoint entries and 8,181 mathematical inputs**. The four additional native side inputs bring the native input total to 8,185. A later documentation or archival candidate is covered only after its complete mathematical and native input identities match this frozen source. Its 36,503 tracked files are a historical source census, not the later repository's file count.

The explicit compiler policy is `lean419-compiler-explicit-j1-v1`, using `leanprover/lean4:v4.19.0`. Official compiler/checker identities, exact argument delivery, resource limits and original runtime receipts are separately bound. Acceptance requires **7,492 fresh official kernel replays and zero inherited replay acceptance**. Authenticated build progress from an unsuccessful run may be restored only under the separately reviewed exact-source continuation contract. Failed runs, artifacts and cache markers retain their actual outcomes. A cache save, restore or compilation step alone establishes no kernel-replay or final repository acceptance. Any prior replay ledger is excluded from fresh acceptance.

Five fresh imported full-type audits on that same current run are required: incoming profiles, Twelve, Fourteen, OneLowTwoBackBoundary, and the Full22 four-nongrowing nine/ten/eleven profile theorem. Each retains its exact source, successful original phase, complete log, endpoint statements, full argument lists and allowed-axiom checks. Earlier OneLow corridor/departure audits are retained only with exact source/dependency equivalence and their original accepted literal scopes; they add no current modules or replay credit. Every carry, width, actual-history, selected-index, predecessor and outgoing-condition hypothesis remains explicit. A conditional theorem does not supply an actual196 construction satisfying its hypotheses.

| Evidence role | Exact location and acceptance boundary |
| --- | --- |
| Full current native evidence | `docs/audit/history/full_current_canonical.tar` retains the complete original full report and explicitly derived metadata. The full consumer validates the frozen source and every required current native phase. |
| Current receipt | [Current composed receipt](audit/lean_ci_verification.json) binds the admitted original scope and derived current metadata. |
| Current input map | [Mathematical-input manifest](audit/lean_input_manifest.json) contains all 8,181 mathematical inputs; the identity consumer must match every tuple. |
| Current composition | [Complete canonical result](audit/current_composition_validation.json) is the unchanged successful schema2 output of the actual current-root check. |

The package has **seven outputs: three replacements and four additions**. It preserves the three previous current records as byte-exact historical copies, installs the full native TAR, and writes the three current evidence records. No ordered extension report or eighth output is admitted. The previous baseline/extension proposal and unsuccessful executions retain their historical identities and outcomes; they supply no current replay credit. Successful helper and outer outcomes, complete original custody, exact remote readbacks and actual installation are separate required facts. Derived packaging records do not rewrite the original canonical schema2 result.

The following fourteen fields are filled only from independently accepted originals and admitted package outputs before accounting and the final source freeze: five full-run records, five fresh audit identity bundles and four packaging/current-identity records. A null field prevents publication. Final candidate hashes and publication-gate decisions remain external so this document needs no post-freeze rewrite.

```json
'''+encode({**fixed,**dict.fromkeys(FIELDS)}).decode()+'''```

'''+publication

docs=copy.deepcopy(old_docs)
docs.update(status='SOURCE_TEMPLATE_CURRENT_FULL_SCOPE_THIRTEEN_HISTORICAL_ADOPTIONS_THREE_PENDING_DOCUMENTS',author_task='/root',
 observed_current_source={'commit':'519f1ffb5a9a4868c71b824c4a32bb43157fd259','tree':'018c02a9838fca4323db63120d76270a2e1e3cdc'},
 preserved_previous_source_scopes=copy.deepcopy(old_docs['source_scopes']),
 source_scopes={'full':native_source,'current_counts':scope,'ordered_extension':None,'inherited_replay_credit':0},
 preserved_previous_correspondence=identity(old_docs_body),
 newer_live_documents_preserved=read(ROOT/'docs32/current-observation.json'))
docs['acceptance_boundary'].pop('active_env_r3_producer_selector',None)
docs['acceptance_boundary'].pop('extension_native_acceptance',None)
docs['acceptance_boundary'].update(five_current_full_type_audits=None,retained_R3_literal_audits_add_replay_credit=False)
docs['notes'].append('Only the pending VERIFICATION template changes. All fifteen other rows and historical adoption receipts remain literal. Newer OPEN_PROBLEMS and CURRENT_STATE bodies belong to subsequent accounted components and must never be reset to these historical outputs.')
row=docs['files'][3]; before=row['before']['complete_utf8'].encode()
row['source_to_current'][0]['new']=prefix
after=apply(before,row['source_to_current']); back=inverse(row['source_to_current'])
assert apply(after,back)==before
row['inverse_content_edits']=back; row['after']={**identity(after),'complete_utf8':after.decode()}
for i,s in enumerate(row['source_change_spans']):
    f=row['source_to_current'][i]; b=back[i]
    s.update(before=f['old'],after=f['new'],before_offset_utf8=f['offset'],after_offset_utf8=b['offset'],before_bytes=len(f['old'].encode()),after_bytes=len(f['new'].encode()))
assert len(row['source_change_spans'])==28
assert all(docs['files'][i]==old_docs['files'][i] for i in range(16) if i!=3)
docs_pin=put('docs32-correspondence.template.json',docs)
document_pin=put('VERIFICATION.template.md',after)

carrier=read(BASE/'current-combined-carrier.json'); old_index=carrier.pop('archive139_source_index')
assert carrier==old_docs
index_body=(BASE/'current-C30-index.json').read_bytes(); assert encode(old_index)==index_body
combined_body=encode({**docs,'archive139_source_index':old_index})
combined_pin=put('combined-carrier.template.json',combined_body)
envelope=len(combined_body)-docs_pin['bytes']; assert envelope==13583662 and len(combined_body)<=16777216
norm=copy.deepcopy(old_norm)
norm.update(status='SOURCE_DATA_TEMPLATE_CURRENT_FULL_NATIVE_ACCEPTANCE_REQUIRED',author='/root')
norm['pending_subset']['current_preimages_observed_at']='519f1ffb5a9a4868c71b824c4a32bb43157fd259'
norm['adoption_precondition']='Preserve all16 historical accounting rows and exact prior adoptions. Adopt only three pending documents after successful current7492-module full evidence, five fresh full-type audits, seven-output installation and independent acceptance. Fill fourteen current native values, preserve both E17 after bodies and later OPEN_PROBLEMS/CURRENT_STATE components. No new component slot, additive extension, inherited replay credit or post-Final11 rewrite.'
norm['components'][0]['source']=combined_pin
entry=norm['components'][0]['entries'][3]
entry.update(after={**document_pin,'mode':'100644'},source_change_spans=copy.deepcopy(row['source_change_spans']),
 source_correspondence={'direct_blob':combined_pin['git_blob'],'identity':combined_pin,'complete_literal_readback':False})
assert all(norm['components'][0]['entries'][i]==old_norm['components'][0]['entries'][i] for i in range(16) if i!=3)
norm_pin=put('docs32-normalized.template.json',norm)

selectors={r['field']:r['source_record_selector'] for r in old_contract['allowed_value_substitutions'] if not r['field'].startswith('extension_')}
base_selector='/binding/full/original_evidence/final-full-gate.json/literal_type_audits/'
audit_selectors=['fresh_prior_literal_audits/0','fresh_prior_literal_audits/1','fresh_prior_literal_audits/2',
 '{new_literal_audit,actual_new_phase,actual_new_log,observed_axioms}','fresh_full22_literal_audit']
selectors.update({f:base_selector+s for f,s in zip(FIELDS[5:10],audit_selectors)})
roles=['fresh-incoming-full-type-audit','fresh-twelve-full-type-audit','fresh-fourteen-full-type-audit','one-low-full-type-audit','full22-full-type-audit']
requirements={
 'full_execution':'Successful original provider run/job and actual outer outcome for exact current00e9 source; restored compilation progress supplies no replay acceptance.',
 'full_artifact_identity':'Exact complete successful-run ZIP descriptor, all bytes/member CRC/provider custody and independent acceptance. The failed52378968694 one-ZIP scope is consumed; no reacquisition.',
 'full_original_report_identity':'Unmodified successful FULL report:7492 modules,7492 fresh official replays,0 accepted unchanged,685 projects,13362 endpoints,8181 mathematical inputs.',
 'full_literal_audit_acceptance':'Original successful final-full-gate, five fresh audits, all exact historical literal originals and source-equivalent retained R3 literal scopes. No additive extension or inherited replay credit.',
 'full_independent_acceptance':'Genuine independent and Root acceptance of native8185/math8181 identities, explicit-j1 runtime, full phase/stream/provider/artifact originals.',
 'native_packaging_execution':'Successful separately reviewed current seven-output consumer, original phase/log and actual caller exit0 with complete owned-process cleanup.',
 'native_output_export_receipt':'Successful seven-output export, whole remote readback tuples/modes and separate Root actual-installation acceptance; preserve full TAR and three historical records.',
 'composition_validation_identity':'Unmodified successful schema2 current-source result:7492 modules,8181 inputs,685 projects,13362 endpoints,empty errors,complete map,no additive extension.',
 'current_native_identity_acceptance':'Actual identity-consumer success plus independent8181-input and seven-output installation acceptance on the same source; original stdout and source guards.'}
for f,role in zip(FIELDS[5:10],roles):
    requirements[f]='Same successful current FULL run: exact '+role+'.json and complete '+role+'.log, source-contract identity, full theorem arguments, allowed axioms and independent acceptance.'
allowed=[]
for f in FIELDS:
    needle=('  "'+f+'": null').encode(); assert after.count(needle)==1
    allowed.append({'field':f,'template_literal':'null','value_offset_utf8':after.index(needle)+len(needle)-4,'value_bytes':4,'actual_value':None,'source_record_selector':selectors[f],'required_evidence':requirements[f]})
contract={'schema':'p196.docs32.current-full-native-value-contract.v2','status':'SOURCE_ONLY_ALL_FOURTEEN_CURRENT_NATIVE_VALUES_UNBOUND','author_task':'/root',
 'preserved_predecessor_contract':identity(old_contract_body),'preserved_predecessor_SOURCE':identity((BASE/'source-packet.json').read_bytes()),
 'template':document_pin,'complete_correspondence':docs_pin,'normalized_component_template':norm_pin,
 'fixed_expected_metadata':{**fixed,**dict.fromkeys(FIELDS)},'allowed_value_substitutions':allowed,
 'substitution_mode':'Simultaneous UTF-8 null substitutions in the fixed first prefix. Preserve27 historical-link spans, all15 unrelated rows and both E17 pairs. Recompute whole forward/inverse to genuine31ee. Actual acceptance remains external.',
 'current_native_interfaces':{'current_pre_continuation_consumer':identity((BASE/'current-native-consumer.py').read_bytes()),'continuation_producer_SOURCE':None,'continuation_consumer_SOURCE':None,'no_actual_runtime_claim':True},
 'newer_live_documents_preserved':read(ROOT/'docs32/current-observation.json'),
 'adoption_gates':['Require7492 fresh official replays and all13362 endpoint axiom audits under exact8185 native inputs; accepted_unchanged_count0.',
 'Require five fresh full-type bundles plus every retained literal audit with all hypotheses.',
 'Require reviewed current packaging, seven-output success, whole remote readbacks and actual installation; no eighth output or extension.',
 'Keep14 fields null until each named original is independently accepted. Intended executions or failed caches establish no acceptance.',
 'Adopt only three pending rows. Preserve13 historical adoptions and later OPEN_PROBLEMS/CURRENT_STATE bodies in their accounted components.',
 'Attach unchanged current C30 index within16MiB, separately bind native31, recompute final plan/input, accounting and catalogs.',
 'Freeze candidate, pass all Final11 gates, independently review actual state, then publish main.'],
 'actual_native_values':None,'actual_instantiated_after':None,'actual_pending_document_adoption':None,'actual_accounting':None,'actual_Final11':None,'actual_publication':None}
contract_pin=put('existing-native-value-contract.json',contract)
partition=read(BASE/'latest-partition.json')
partition.update(schema='p196.accounting.current-full-docs32-source-partition.v2',preserved_predecessor_partition=identity((BASE/'latest-partition.json').read_bytes()),docs32_base=docs_pin,combined_docs32_carrier_template=combined_pin)
partition['capacity'].update(bytes=combined_pin['bytes'],headroom_bytes=16777216-combined_pin['bytes'],complete_current_docs32_bytes=docs_pin['bytes'],unchanged_C30_envelope_bytes=envelope,maximum_actual_docs32_correspondence_bytes=16777216-envelope,
 required_actual_condition='Complete final docs32 bytes +13583662 must be <=16777216; separate native31 must be <=16777216. Authenticate whole bytes/readbacks and actual plan/input. No future size, acceptance or result follows from a template.')
partition['preserved_fixed_binder_composition']=partition.pop('fixed_binder_composition')
partition['current_binder_composition']={'current_small_docs':docs_pin,'current_normalized':norm_pin,'current_value_contract':contract_pin,'current_C30_index':identity(index_body),'current_combined_template':combined_pin,'actual_fourteen_values':None,'actual_final_carrier':None,'executable_SOURCE_review':None}
partition_pin=put('existing-partition-contract.json',partition)

helper=(RECORDS/'docs32_bind.js').read_text()
old_fixed=helper[helper.index('const FIXED = '):helper.index('\nconst FIELDS = ')]
fixed_inputs={'docs':docs_pin,'normalized':norm_pin,'contract':contract_pin,'partition':partition_pin}
helper=helper.replace(old_fixed,'const FIXED = '+encode(fixed_inputs).decode().rstrip()+';')
old_fields=helper[helper.index('const FIELDS = '):helper.index('\nfor (const identity')]
helper=helper.replace(old_fields,'const FIELDS = '+encode(FIELDS).decode().rstrip()+';')
helper=helper.replace('MAX_DOCS = 3322762, ENVELOPE = 13454454','MAX_DOCS = 3193554, ENVELOPE = 13583662')
helper=helper.replace('p196.docs32.fourteen-value-input.v1','p196.docs32.fourteen-value-input.v2')
helper_pin=put('docs32_bind.js',helper.encode())
tests=(RECORDS/'test_docs32_bind.js').read_text()
assert tests.count('13454454')==1 and tests.count('13454453')==1
tests=tests.replace('13454454','13583662').replace('13454453','13583661')
stale_mutation="input.contract.replace('\"value_offset_utf8\": 8651','\"value_offset_utf8\": 8652')"
current_mutation="input.contract.replace('\"value_offset_utf8\": '+contract.allowed_value_substitutions[0].value_offset_utf8,'\"value_offset_utf8\": '+(contract.allowed_value_substitutions[0].value_offset_utf8+1))"
assert tests.count(stale_mutation)==1
tests=tests.replace(stale_mutation,current_mutation)
tests_pin=put('test_docs32_bind.js',tests.encode())
values={'schema':'p196.docs32.fourteen-value-input.v2','values':dict.fromkeys(FIELDS)}
values_pin=put('native-values.template.json',values)
synthetic={'schema':values['schema'],'values':{f:{'fixture_only':True,'field':f,'ordinal':i,'text':'unicode proof α 和 😀','accepted_native_result':False} for i,f in enumerate(FIELDS)}}
synthetic_pin=put('native-values.synthetic.json',synthetic)
result={'schema':'p196.docs32.current-full-source-authoring.v1','status':'SOURCE_CREATED_NATIVE_VALUES_UNBOUND',
 'current_canonical':docs['observed_current_source'],'frozen_native':native_source,'scope':scope,
 'identities':{'helper':helper_pin,'tests':tests_pin,'docs':docs_pin,'normalized':norm_pin,'contract':contract_pin,'partition':partition_pin,'document_template':document_pin,'combined_template':combined_pin,'values_template':values_pin,'synthetic_values':synthetic_pin},
 'counts':{'fields':14,'real_native_values_bound':0,'correspondence_rows':16,'unrelated_rows_unchanged':15,'source_spans':28,'historical_link_spans_unchanged':27,'canonical_files_mutated':0,'original_acquisitions':0},
 'capacity':{'envelope_bytes':envelope,'combined_bytes':len(combined_body),'headroom_bytes':16777216-len(combined_body),'unchanged_limit_bytes':16777216},
 'prior_SOURCE_preserved':identity((BASE/'source-packet.json').read_bytes()),'independent_review':None,'native_acceptance':None}
pin=put('authoring.json',result)
print(json.dumps({'result':pin,**result}),flush=True)
