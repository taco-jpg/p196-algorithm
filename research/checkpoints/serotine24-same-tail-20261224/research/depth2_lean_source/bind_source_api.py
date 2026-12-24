#!/usr/bin/env python3
"""Read-only exact dependency/API binding. No Lean, checker, or graph query."""
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ACCEPTED = Path('/tmp/p196-r24-depth2-accepted')
WORK = Path('/workspace/scratch/ee28969dc423/completewidth/depth2_saved_filter')

def pin(p):
    b = p.read_bytes()
    return {'path': str(p), 'sha256': hashlib.sha256(b).hexdigest(), 'bytes': len(b)}

intake = json.loads((ACCEPTED / 'intake.json').read_text())
modules = json.loads((ACCEPTED / 'modules.json').read_text())
assert pin(ACCEPTED / 'intake.json')['sha256'] == 'a7272b72b83aee76b1cfe912ddcae6243c6524dac86c5c6378e6471a06b19f07'
assert len(modules) == len(intake['pairs']) == 103
closure = set()
pending = ['P196.NeutralNineCap.EightBulkBaseDomainCache']
verified = {}
while pending:
    name = pending.pop()
    if name in closure:
        continue
    closure.add(name)
    row = modules[name]
    sp, op = ACCEPTED / row['source'], ACCEPTED / row['object']
    s, o = pin(sp), pin(op)
    assert s['sha256'] == row['source_sha256'], name
    assert o['sha256'] == row['object_sha256'], name
    assert s['sha256'] == intake['pairs'][name]['sources']['sha256'], name
    assert o['sha256'] == intake['pairs'][name]['lib']['sha256'], name
    source_imports = []
    for line in sp.read_text().splitlines():
        m = re.match(r'^import\s+(.+)$',line)
        if m:
            source_imports.extend(x for x in m.group(1).split() if x.startswith('P196.'))
    declared = [x for x in row['imports'] if x.startswith('P196.')]
    assert source_imports == declared, (name,source_imports,declared)
    pending.extend(declared)
    verified[name] = {'source': s, 'object': o, 'imports': source_imports}
assert closure == set(modules), 'Manifest contains unreferenced or missing P196 imports.'

receipts = {}
for name, expected in intake['additional_four_original_receipts'].items():
    folder = ACCEPTED / 'receipts' / name.replace('.','_')
    p = folder / 'target.json'
    receipt = json.loads(p.read_text())
    assert pin(p)['sha256'] == expected['sha256'], name
    assert receipt['module'] == name
    assert receipt['status'] == 'passed' and receipt['stage'] == 'complete'
    assert receipt['source_sha256'] == verified[name]['source']['sha256']
    assert receipt['object_sha256'] == verified[name]['object']['sha256']
    for k in ['source_unchanged','object_unchanged','object_unchanged_after_replay','strict_object_and_replayed_object_identical']:
        assert receipt[k] is True, (name,k)
    stages = {}
    for stage in ['build','replay','endpoint_audit']:
        log = pin(folder / (stage + '.log'))
        actual = receipt[stage]
        assert actual['exit_code'] == 0 and actual['status'] == 'passed'
        assert actual['wall_timeout'] is False
        assert log['sha256'] == actual['log_sha256'] == expected['stages'][stage]['sha256']
        stages[stage] = {'exit_code': 0, 'log': log}
    assert receipt['axioms'] == expected['axioms']
    receipts[name] = {'receipt': pin(p), 'stages': stages, 'axioms': receipt['axioms']}

apis = {
 'P196.NeutralNineCap.EightBulkFiniteCertificate': {
   'symbols': ['Vertex','Edge','Domain','ExactCache','candidateSuccessors','successors_complete'],
   'use': 'Original phase/Step relation and exact complete target enumeration. The new proof consumes successors_complete directly.',
 },
 'P196.NeutralNineCap.EightBulkBaseDomain': {
   'symbols': ['domain','base_covers'],
   'use': 'Canonical ID722*t+38*x+2*y+b and cover of every bounded two-cell row with a binary bit. No reproof of domain completeness.',
 },
 'P196.NeutralNineCap.EightBulkBaseDomainCache': {
   'symbols': ['raw_eq','cache'],
   'use': 'Accepted exact cache makes finite transition checks use the original physical-prefix expression.',
 },
 'P196.NeutralNineCap.EightBulkPrefixLift': {
   'symbols': ['Step','two_cell_step_iff'],
   'use': 'Endpoint retains original prefix Step; depth2 agrees exactly with the existing TwoColumnGraph relation.',
 },
 'P196.UniformCapGluing.First228': {
   'symbols': ['N76UniformCapGluing.table_shape'],
   'use': 'Existing frame high-inlet bound, preserved by rightFrameAt. No new finite frame census.',
 },
}
for name,row in apis.items():
    row.update(verified[name])
    row['accepted_provenance'] = modules[name].get('provenance')
    if name in receipts:
        row['actual_original_receipt'] = receipts[name]

source = HERE / 'P196/NeutralNineCap/EightBulkWidthTwoActualInletPathExclusion.lean'
text = source.read_text()
assert not re.search(r'^\s*(?:axiom|opaque\s+.*:=\s*by\s+sorry)\b',text,re.M)
assert not re.search(r'\b(?:sorry|admit|native_decide)\b',text)
theorems = re.findall(r'^theorem\s+(\w+)',text,re.M)
assert len(theorems) == 31
record = {
 'status': 'EXACT_SOURCE_API_BINDING_PASS_NOT_A_LEAN_COMPILATION',
 'author': '/root/dependency_audit',
 'independent_mathematical_review': 'Parent is reviewing separately; this author binding does not claim independence.',
 'source': pin(source), 'generator': pin(HERE / 'build_lean_draft.py'),
 'accepted_intake': pin(ACCEPTED / 'intake.json'), 'accepted_modules': pin(ACCEPTED / 'modules.json'),
 'transitive_source_object_pairs_verified': len(closure),
 'transitive_import_lists_matched_to_actual_sources': len(closure),
 'additional_original_passed_receipts_verified': len(receipts),
 'prior_acceptance_origin': intake['accepted169_manifest_origin_commit'],
 'stale_classification_note': 'Historical classification strings are retained. The four actual matching passed-target receipts establish the repaired/source-cache acceptance; no rebuild or new proof credit is inferred from intake.',
 'apis': apis,
 'coverage_review': {
   'scope': 'Inspected native154 original-target sources and exact accepted relevant cycle/return/certificate APIs. This is not an exhaustive search of all repositories or agents.',
   'existing_identical_exclusion_found': False,
   'existing_cycles': 'EightBulkTwoColumnCycles has independent source bits; the saved opening bit0 is different from original physical highIn0=1. It is not the requested actual-inlet exclusion.',
   'existing_returns': 'EightBulkPrefixReturn projects full Accept hypotheses to a prefix walk; it supplies no concrete Step-only width2 exclusion.',
   'existing_rank_consumers': 'FiniteCertificate.checkedGraph and PrefixCertificateWalk need complete graph checks and path cover. They do not themselves establish this concrete exclusion.',
   'source_vertex_cover': 'BaseDomain.base_covers already supplies every bounded pair and binary bit and is reused.',
 },
 'saved_computation': {
   'result': pin(WORK / 'query001/result.json'),
   'review_binding': pin(WORK / 'query001_review_binding.json'),
   'forward_result': pin(WORK / 'forward001/result.json'),
   'forward_domains': pin(WORK / 'forward001/domains.json'),
   'not_a_formal_premise': True,
 },
 'endpoint_names': ['NeutralNineCap.EightBulkWidthTwoActualInletPathExclusion.'+n for n in theorems],
 'statement_scope': {
   'start_phase': 0, 'edges': 23, 'rows': 24, 'free_width': 2,
   'coefficient_bounds': 'Every coefficient is at most18.',
   'bits': 'Each source inlet is exactly original rightFrameAt phase.highIn.',
   'shared_middle_row': True,
   'Accept_premise': False, 'terminal_premise': False, 'guard_premise': False,
   'arbitrary_width_claim': False, 'P196_verdict': False,
 },
 'compile_status': 'PENDING; all31 theorem declarations remain source-only.',
 'compiler_calls': 0, 'checker_calls': 0, 'graph_queries': 0, 'proof_credit': 0,
}
(HERE / 'source_api_binding.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps({'status':record['status'],'pairs':len(closure),'original_receipts':len(receipts),'review':pin(HERE / 'source_api_binding.json')}))
