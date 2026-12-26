"""Create local packet identities and one new cross-record binding comparison.

Only bytes and JSON metadata are read. No source is parsed or executed. The
completed input/source validators and independent source review are not rerun.
"""
import hashlib
import json
from pathlib import Path

BASE = Path('/workspace/scratch/41adaf5a294f/authentic_caller_offline')
DELIVERY = BASE/'local_delivery_manifest.json'

def pin(raw):
    return {'bytes':len(raw),'sha256':hashlib.sha256(raw).hexdigest(),
            'git_blob':hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest()}

def rawpin(relative):
    return pin((BASE/relative).read_bytes())

def read(relative):
    return json.loads((BASE/relative).read_bytes())

def write(relative, value):
    path=BASE/relative
    path.parent.mkdir(parents=True,exist_ok=True)
    with path.open('x') as f:
        json.dump(value,f,indent=2);f.write('\n')
    return rawpin(relative)

def inventory():
    return [{'path':str(p.relative_to(BASE)),**pin(p.read_bytes())}
            for p in sorted(BASE.rglob('*')) if p.is_file() and p!=DELIVERY]

def main():
    if DELIVERY.exists() or (BASE/'validation/final_packet_binding_0001.json').exists():
        raise SystemExit('Finalization already retained; do not replay.')
    source=rawpin('existing_runtime_caller_gate.py')
    contract_pin=rawpin('caller_contract.json')
    contract=read('caller_contract.json')
    original=read('independent_source_review/manual_source_review_0001.json')
    correction=read('independent_source_review/correction_addendum_0001.json')
    checks=read('validation/new_source_data_comparisons_0001.json')
    inputs=read('validation/input_custody_comparisons_0001.json')
    pairs=[
        ('current_source_equals_new_text_comparison',source,checks['source_pin']),
        ('current_source_equals_independent_narrow_review',source,correction['corrected_source']['pin']),
        ('current_contract_equals_new_text_comparison',contract_pin,checks['contract_pin']),
        ('original_review_exactly_retained',rawpin('independent_source_review/manual_source_review_0001.json'),
         {k:correction['original_review'][k] for k in ('bytes','sha256','git_blob')}),
        ('reviewed_draft_exactly_retained',rawpin('history/source_draft_0002.py.txt'),original['reviewed_source']['pin']),
        ('corrected_review_snapshot_equals_current_source',rawpin('independent_source_review/corrected_source_0001.py.txt'),source),
    ]
    comparisons=[{'label':name,'actual':actual,'expected':expected,'pass':actual==expected}
                 for name,actual,expected in pairs]
    binding={
        'schema':'p196.authentic_caller.final_local_packet_binding.v1',
        'status':'PASS' if all(r['pass'] for r in comparisons) else 'FAIL_RETAINED',
        'invocations':1,'checks':len(comparisons),'comparisons':comparisons,
        'scope':'New final packet-to-retained-review/validator identity bindings only.',
        'completed_validator_or_review_replays':0,'subject_parses_or_calls':0,
        'provider_or_runtime_operations':0,'execution_authorized':False,'P196':'UNRESOLVED'}
    binding_pin=write('validation/final_packet_binding_0001.json',binding)
    if binding['status']!='PASS':
        print(json.dumps({'status':binding['status'],'comparison_pin':binding_pin},indent=2))
        return
    source_manifest={
        'schema':'p196.authentic_caller.local_source_manifest.v1',
        'status':'INERT_SOURCE_ONLY_LOCAL_UNPUBLISHED',
        'P196':'UNRESOLVED','root_directory':str(BASE),
        'source':{'path':'existing_runtime_caller_gate.py',**source},
        'contract':{'path':'caller_contract.json',**contract_pin},
        'input_handoff':inputs['handoff_pin'],'exact_raw_input_records':24,
        'rows':inventory(),'manifest_self_excluded':True,
        'future_review_request_checkpoint_handoff_and_delivery_index_not_yet_created':True,
        'actual':contract['actual'],'source_only':True,'execution_authorized':False,
        'remote_publication':None,'new_Lean_theorems':0,'whole_native_CNF_equivalence':False}
    source_manifest_pin=write('source_manifest.json',source_manifest)
    review_request={
        'schema':'p196.authentic_caller.root_source_review_request.v1',
        'status':'LOCAL_INERT_CALLER_SOURCE_REVIEW_REQUEST_RUNTIME_NON_AUTHORIZING',
        'P196':'UNRESOLVED','source':source,'contract':contract_pin,
        'source_manifest':source_manifest_pin,
        'new_source_data_comparison':rawpin('validation/new_source_data_comparisons_0001.json'),
        'final_packet_binding':binding_pin,
        'independent_original_review':rawpin('independent_source_review/manual_source_review_0001.json'),
        'independent_correction_addendum':rawpin('independent_source_review/correction_addendum_0001.json'),
        'independent_findings':['F01 retained mutable authority exposure','F02 terminal local-marker ambiguity'],
        'current_independent_finding_status':correction['status'],
        'required_review_scope':[
            'Review the new caller source and retained correction history; never rerun accepted adapter validators.',
            'Keep SOURCE_ONLY true, Root slots null, and all actual fields unbound.',
            'Treat controller integration, authentic import/ownership evidence and concrete process caps as missing requirements, not provided capabilities.',
            'Review one-call durable reservation and bounded unchanged-byte custody without any genuine or artificial invocation.',
            'Require independent parent return/process-outcome reconciliation; local candidate markers remain downstream-ineligible.',
            'Preserve exact adapter and native encoder bytes and the missing published review-raw boundary.'
        ],
        'missing_requirements':contract['missing_requirements'],
        'actual':contract['actual'],'root_adoption':None,'source_only':True,
        'execution_authorized':False,'activation_owner':'Root','remote_publication':None}
    request_pin=write('review_request.json',review_request)
    progress={
        'schema':'p196.authentic_caller.offline_progress.v1',
        'status':'SOURCE_PREPARATION_COMPLETE_RUNTIME_GATE_UNBOUND_LOCAL_ONLY',
        'P196':'UNRESOLVED','source':source,'source_manifest':source_manifest_pin,
        'caller_contract':contract_pin,'review_request':request_pin,
        'parent_input':'/workspace/scratch/41adaf5a294f/root_offline_resume_c149/authentic_capture_caller_inputs.json',
        'parent_input_pin':inputs['handoff_pin'],
        'inherited_adapter':contract['adopted_exact_inputs']['adapter'],
        'inherited_encoder':contract['adopted_exact_inputs']['encoder'],
        'new_comparisons':{
            'input_custody':{'invocations':1,'checks':99,'passes':99},
            'source_literals_and_contract':{'invocations':1,'checks':checks['checks'],'passes':checks['passes'],'failures':checks['failures']},
            'final_packet_binding':{'invocations':1,'checks':6,'passes':6}
        },
        'independent_source_review':{
            'full_manual_reviews':1,'findings_preserved':2,'narrow_correction_reviews':1,
            'resolved_findings':['F01','F02'],'full_review_repeated':False,
            'original':rawpin('independent_source_review/manual_source_review_0001.json'),
            'correction_addendum':rawpin('independent_source_review/correction_addendum_0001.json')
        },
        'preserved_source_drafts':2,'missing_requirements':[r['id'] for r in contract['missing_requirements']],
        'missing_published_root_adapter_review_body':contract['adopted_exact_inputs']['root_adapter_review_raw'],
        'snapshot_not_published_raw':True,
        'zero_operations':{
            'provider_calls':0,'runtime_probes':0,'subject_imports':0,'subject_source_parses':0,
            'subject_calls':0,'fixture_calls':0,'solver_calls':0,'normalizer_calls':0,
            'decoder_calls':0,'compiler_calls':0,'proof_calls':0,'original_intake_calls':0,
            'accepted_validator_replays':0,'activation_calls':0,'ref_mutations':0
        },
        'actual':contract['actual'],'actual_parent_reconciliation':None,'root_adoption':None,
        'source_only':True,'execution_authorized':False,'activation_owner':'Root',
        'provider_hold':'NO_PROVIDER_REQUEST_PROBE_RETRY_ALTERNATE_ACCESS_OR_PUBLICATION',
        'prior_subject_runtime':'UNKNOWN_CLOSED_DO_NOT_REPROBE',
        'remote_publication':None,
        'continuation':'Root may review this local source packet. This packet cannot authorize a native call; missing genuine runtime/control/ownership/request evidence remains missing.'}
    progress_pin=write('offline_progress.json',progress)
    handoff=f'''# Authentic existing-runtime caller: local handoff

**Source preparation is complete. Runtime activation remains unauthorized, and P196 is unresolved.**

The new caller source is `{source['bytes']}` bytes, SHA256 `{source['sha256']}`, Git-blob identity `{source['git_blob']}`. These are local computed identities, not a remote commit or publication.

## Deliverables

| File | Bytes | SHA256 |
| --- | ---: | --- |
| existing_runtime_caller_gate.py | {source['bytes']} | `{source['sha256']}` |
| caller_contract.json | {contract_pin['bytes']} | `{contract_pin['sha256']}` |
| source_manifest.json | {source_manifest_pin['bytes']} | `{source_manifest_pin['sha256']}` |
| review_request.json | {request_pin['bytes']} | `{request_pin['sha256']}` |
| offline_progress.json | {progress_pin['bytes']} | `{progress_pin['sha256']}` |

The complete local delivery index is `local_delivery_manifest.json`. The exact unchanged adapter and encoder, other supplied inputs and all histories are under `source_inputs/`. No subject file was imported, parsed, compiled or executed.

## Prepared boundary

The source remains inert behind `SOURCE_ONLY = True` and three null Root authority/controller slots. It prepares genuine existing-runtime/callsite and original function/object binding, a durable never-reused one-call reservation, and bounded unchanged-byte output custody. It neither constructs a learner nor changes the adapter/native methods. The original solver effects can occur only in a later independently approved genuine invocation; no such invocation is supplied or performed here.

The external controller is a missing integration requirement. There is no concrete runtime, supervisor, ownership lease, process limit, request, invocation ID or capture. Nine missing requirements are explicit in the contract. The prior Root adapter-review snapshot remains provenance only: its 3,428-byte published raw body is missing and was not reconstructed. All actual runtime/caller/request/invocation/capture/checker/certificate/activation slots are null.

## Evidence and corrections

One new input-custody comparison passed 99 checks for 24 exact raw records. One new caller source/text/data comparison passed {checks['passes']}/{checks['checks']} checks. Six new final packet-to-review/validator identity comparisons passed. The old 255 author and 115 Root adapter checks were not rerun.

An independent manual source review retained two findings. F01 exposed mutable approved metadata to the controller; the corrected source captures a fixed authority digest, detaches controller arguments/receipts and rechecks retained metadata after control boundaries. F02 allowed a local completion marker before possible cleanup failure; every current local marker and return now remains downstream-ineligible and requires genuine parent return/process-outcome reconciliation. A narrow independent correction addendum resolves both findings without repeating the full review. The original review, both prior source drafts and exact reviewed/corrected snapshots are preserved.

Text checks are not Python syntax acceptance, runtime testing, authenticated ownership, operating-system enforcement, genuine capture evidence, kernel acceptance or whole-CNF equivalence. A local record cannot authorize downstream consumption by itself.

## Continuation

Provider operations remain on hold, and the earlier subject-runtime attempt remains closed UNKNOWN without a probe. Root alone owns future activation and original acquisition. No provider/ref/publication, subject/fixture/runtime/solver/decoder/compiler/proof/original action or accepted-validator replay occurred. Continue from `offline_progress.json`, retain all current source/claim boundaries, and do not fill null actuals with examples or synthetic evidence.
'''
    with (BASE/'HANDOFF.md').open('x') as f:f.write(handoff)
    delivery={'schema':'p196.authentic_caller.local_delivery_manifest.v1',
              'status':'LOCAL_ONLY_INERT_SOURCE_AND_EVIDENCE','P196':'UNRESOLVED',
              'root_directory':str(BASE),'rows':inventory(),'self_excluded':True,
              'remote_publication_claimed':False,'source_only':True,'execution_authorized':False}
    delivery['file_count']=len(delivery['rows'])
    delivery_pin=write('local_delivery_manifest.json',delivery)
    print(json.dumps({'status':progress['status'],'source':source,'source_manifest':source_manifest_pin,
                      'review_request':request_pin,'offline_progress':progress_pin,
                      'delivery':delivery_pin,'delivery_files':delivery['file_count'],
                      'new_check_counts':[99,checks['checks'],6],
                      'handoff':str(BASE/'HANDOFF.md')},indent=2))

if __name__=='__main__':
    main()
