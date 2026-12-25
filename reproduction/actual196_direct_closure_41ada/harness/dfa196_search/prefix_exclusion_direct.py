"""Preserve the original 213 prefix units in the fully recovered constraint set.

The previous continuation validates its original bytes unchanged. The new
input must contain every inherited word, chain and implication and match the
pinned complete-history recovery receipt. No new arithmetic is searched.
"""
import json
from pathlib import Path
import prefix_exclusion_continuation as previous
from resume_protocol import enc, put, require, sha
from warm_ice_probes import canonical_word
from prefix_exclusion_adapter import (REPORT_PATH,REPORT_SHA,CERTIFICATE_SHA,
    CORE_SOURCE,CORE_SOURCE_SHA,CORE_OBJECT,CORE_OBJECT_SHA,CORE_RECEIPT,
    CORE_RECEIPT_SHA,CORE_MODULE,ENDPOINT,check_core_gate)
import four_case_adapter

WORK=Path(__file__).resolve().parent.parent
BINDING_PATH=WORK/'dfa196_search/direct_closure_binding.json'
BINDING=json.loads(BINDING_PATH.read_text())
DATASET_SHA=BINDING['samples']['sha256']
PARENT_QUERY_SHA=BINDING['final_logical_query_sha256']
PARENT_DATASET='native_artifact_recovery/continuation/actual196_after_actions4589_short19_samples.json'


def check_binding():
    require(json.loads(BINDING_PATH.read_text())==BINDING,'Binding changed after import')
    require(BINDING['schema']=='p196-original-full-closure-continuation-v1'
            and BINDING['states']==21 and BINDING['completed_refinements']==6805,
            'Wrong full-closure continuation binding')
    for name in ('samples','cache','recovery_receipt'):
        pin=BINDING[name];raw=(WORK/pin['path']).read_bytes()
        require(len(raw)==pin['bytes'] and sha(raw)==pin['sha256'],'Binding bytes differ: '+name)
    r=json.loads((WORK/BINDING['recovery_receipt']['path']).read_bytes())
    require(r['schema']=='p196-sparse-ice-recovered-cursor-v1' and r['status']=='PASS'
            and r['run']==51563774211 and r['inherited_refinements']==4935
            and r['newly_completed_refinements']==1870 and r['total_completed_refinements']==6805,
            'Complete native21 recovery did not pass')
    require(r['native_state_reused'] is False and r['lean_theorem'] is False
            and r['mathematical_status']=='P196_UNRESOLVED','Recovery scope differs')
    h=r['history']
    require(h['iteration']==1869 and h['committed_queries_checked']==1870
            and h['completed_journals_present']==1870 and h['extra_complete_refinement'] is True
            and h['unchanged_audit_history'] is True,
            'A complete journal or original history audit is missing')
    require(h['query_sha256']=='5027c89611aff604c8a457f1cb273477229c0c4dc3a9e18ecc1a25cec3761507'
            and r['final_logical_query_sha256']==PARENT_QUERY_SHA,
            'Recovered final logical cursor differs')
    for name in ('samples','cache'):
        require(r[name]['sha256']==BINDING[name]['sha256'] and r[name]['bytes']==BINDING[name]['bytes'],
                'Recovery output pin differs: '+name)
    return r


def check_four_case_gate():
    expected=BINDING['four_case_gate']
    report=(WORK/expected['report_path']).read_bytes()
    sources={m:(WORK/p).read_bytes() for m,p in expected['source_paths'].items()}
    return four_case_adapter.check_gate(report,sources,expected)


def validate_inputs(sample_bytes,certificate_bytes,report_bytes,cfg):
    check_binding()
    require(sha(sample_bytes)==cfg['dataset_sha256']==DATASET_SHA,'Recovered dataset changed')
    require(cfg.get('direct_closure_binding_sha256')==sha(BINDING_PATH.read_bytes()),'Binding pin differs')
    old_raw=(WORK/PARENT_DATASET).read_bytes()
    old_cfg=dict(cfg,dataset_sha256=previous.DATASET_SHA)
    rows,old_pos,old_neg,prefixes,labels=previous.validate_inputs(old_raw,certificate_bytes,report_bytes,old_cfg)
    old=json.loads(old_raw);data=json.loads(sample_bytes)
    require(data['base']==10 and data['seed']==196,'Recovered base/seed changed')
    pos=[canonical_word(w) for w in data['positives']]
    neg={canonical_word(r['fold']):r['integers'] for r in data['negative_chains']}
    edges={tuple(map(canonical_word,e)) for e in data['implications']}
    counts=BINDING['evidence_counts']
    require(len(set(pos))==len(pos)==counts['positives']==31 and set(pos)==old_pos,
            'Positive set changed')
    require(len(neg)==len(data['negative_chains'])==counts['negatives']
            and set(neg)==set(map(canonical_word,data['negatives'])) and set(pos).isdisjoint(neg),
            'Recovered negative labels differ')
    require(old_neg<=set(neg),'An inherited negative word was lost')
    for row in old['negative_chains']:
        require(neg[canonical_word(row['fold'])]==row['integers'],'Inherited negative evidence changed')
    require(len(edges)==len(data['implications'])==counts['implications'],'Recovered edge count differs')
    require({tuple(map(canonical_word,e)) for e in old['implications']}<=edges,'Inherited closure edges lost')
    provenance=data['continuation_provenance']
    require(provenance['completed_refinements_preserved']==6805
            and provenance['inherited_completed_refinements']==4935
            and provenance['newly_completed_refinements']==1870
            and provenance['final_logical_query_sha256']==PARENT_QUERY_SHA
            and provenance['parent_samples_sha256']==previous.DATASET_SHA
            and provenance['original_run']==51563774211
            and provenance['native_search_state_reused'] is False
            and provenance['no_new_arithmetic_probes'] is True,
            'Recovered provenance differs')
    return rows,set(pos),set(neg),prefixes,labels


def apply_prefix_exclusions(learner,cfg,sample_bytes,certificate_bytes,report_bytes,workspace,record_path):
    rows,pos,neg,prefixes,labels=validate_inputs(sample_bytes,certificate_bytes,report_bytes,cfg)
    proof=check_core_gate(workspace)
    require(learner.k==cfg['states'] and set(learner.positive)==pos and set(learner.negative)==neg,
            'Learner differs from recovered constraints')
    data=json.loads(sample_bytes)
    for row in data['negative_chains']:
        require(learner.negative[canonical_word(row['fold'])]==row['integers'],'Learner chain differs')
    require(set(learner.implications)=={tuple(map(canonical_word,e)) for e in data['implications']},
            'Learner lost a recovered closure edge')
    require(prefixes|set(labels)<=set(learner.prefixes),'Required inherited prefix absent')
    top,count=learner.ids.top,len(learner.cnf);literals=[]
    for row in rows:
        key=('s',tuple(row['candidate_prefix']),row['fixed_label'])
        fixed=('s',tuple(row['base_prefix']),row['fixed_label'])
        for existing in (key,fixed):
            number=learner.ids.obj2id.get(existing)
            require(type(number)is int and 0<number<=top and learner.ids.obj(number)==existing,
                    'Existing prefix variable identity differs')
        literal=-learner.ids.obj2id[key];row['clause']=[literal];literals.append(literal)
    require(len(set(literals))==len(literals)==213 and learner.ids.top==top,'Unexpected clause/variable count')
    record=dict(schema='p196-exact-prefix-exclusions-recovered-superset-v1',status='VALIDATED_PENDING_INSERTION',
        config_sha256=sha(enc(cfg)),report_sha256=REPORT_SHA,dataset_sha256=DATASET_SHA,
        parent_dataset_sha256=previous.DATASET_SHA,certificate_sha256=CERTIFICATE_SHA,
        recovery_receipt_sha256=BINDING['recovery_receipt']['sha256'],
        proof=proof,witnesses=rows,planned_clauses=213,variables_before=top,clauses_before=count,
        inherited_exclusions_used=0,query_domain_changed=False,lean_theorem=False,p196_status='UNRESOLVED')
    put(record_path,record)
    for literal in literals:learner.clause([literal])
    require(learner.ids.top==top and len(learner.cnf)==count+213,'Unexpected insertion effects')
    record.update(status='APPLIED',added_clauses=213,added_variables=0,variables_after=top,clauses_after=len(learner.cnf))
    put(record_path,record)
    return dict(clauses=213,variables=0,report_sha256=REPORT_SHA,core_receipt_sha256=CORE_RECEIPT_SHA,
        inherited_exclusions_used=0,query_domain_changed=False,legacy_subset_preserved=True,
        recovered_dataset_sha256=DATASET_SHA,retained_completed_refinements=6805)
