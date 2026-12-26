#!/usr/bin/env python3
"""Replay the complete builder using already-frozen exact inverse recipes.

This avoids rerunning the expensive diff-matching search. Every reused recipe is
applied in both directions to freshly recomputed whole bodies before use. All
source/context validators and the prepared-control model execute again.
"""
import argparse
from copy import deepcopy
import importlib.util
import json
from pathlib import Path
import sys
sys.dont_write_bytecode = True
from retry_common import dump, pin, require

ROOT = Path(__file__).resolve().parent


def run(frozen, output):
    expected_raw = (frozen / 'CONTROLLER_PROPOSAL.json').read_bytes()
    expected = json.loads(expected_raw)
    delta = json.loads(expected['files']['r1/CONTROLLER_DELTA.json']['content'])
    recipes = [r for r in delta['recipes'] if r['kind'] == 'exact_forward_inverse_spans']
    recipes.append(json.loads((frozen / 'WORKFLOW_INVERSE_RECIPE.json').read_bytes()))
    index = {(r['original']['sha256'], r['current']['sha256']): r for r in recipes}
    require(len(index) == len(recipes), 'Unique complete recipe identities')
    used = []
    def recorded_recipe(before, after):
        key = (pin(before)['sha256'], pin(after)['sha256'])
        require(key in index, 'Freshly generated body has no frozen exact recipe')
        r = index[key]
        require(pin(before) == r['original'] and pin(after) == r['current'], 'Complete recipe byte identities')
        s = before.decode()
        for e in reversed(r['edits']):
            i = e['original_offset'];require(s[i:i+len(e['before'])] == e['before'], 'Forward exact span')
            s = s[:i] + e['after'] + s[i+len(e['before']):]
        require(s.encode() == after, 'Forward exact whole bytes')
        for e in reversed(r['edits']):
            i = e['current_offset'];require(s[i:i+len(e['after'])] == e['after'], 'Inverse exact span')
            s = s[:i] + e['before'] + s[i+len(e['after']):]
        require(s.encode() == before, 'Inverse exact whole bytes')
        used.append(key)
        return deepcopy({k:r[k] for k in ('offset_units','original','current','edits')})
    require(not output.exists(), 'Fresh replay output directory required')
    spec = importlib.util.spec_from_file_location('replayed_generic3_r1_builder', ROOT/'build_retry.py')
    builder = importlib.util.module_from_spec(spec);spec.loader.exec_module(builder)
    builder.inverse_recipe = recorded_recipe
    builder.build(output)
    require(set(used) == set(index) and len(used) == len(index), 'All frozen recipes replayed exactly once')
    actual_raw = (output/'CONTROLLER_PROPOSAL.json').read_bytes()
    require(actual_raw == expected_raw, 'Whole proposal reproduced byte-for-byte')
    for name in ('PREPARATION_MODEL_COMPLETE.json','WORKFLOW.yml','WORKFLOW_INVERSE_RECIPE.json','BUILD_RESULT.json'):
        require((output/name).read_bytes() == (frozen/name).read_bytes(), 'Complete replay artifact identical: ' + name)
    checker_spec = importlib.util.spec_from_file_location('replayed_generic3_r1_checker', ROOT/'check_retry.py')
    checker = importlib.util.module_from_spec(checker_spec);checker_spec.loader.exec_module(checker)
    checker.run(output, output/'AUTHOR_DATA_REVIEW.json')
    original_report = (ROOT/'reports/AUTHOR_DATA_REVIEW.json').read_bytes()
    require((output/'AUTHOR_DATA_REVIEW.json').read_bytes() == original_report, 'Whole actual3157+12 author report reproduced exactly')
    record = {'schema':'p196-generic3-r1-complete-reproduction-v1',
              'status':'WHOLE_CONTROLLER_MODEL_WORKFLOW_AND_REAL_PYTHON_REPORT_BYTE_IDENTICAL',
              'program':pin(Path(__file__).read_bytes()),'proposal':pin(actual_raw),
              'author_report':pin(original_report),'recorded_exact_recipes_replayed':len(used),
              'payload_tree':expected['payload_tree'],'payload_files':expected['payload_file_count'],
              'prepared_control':expected['prepared_control'],'workflow':{k:expected['workflow'][k] for k in ('bytes','sha256','git_blob')},
              'method':'All original builder semantics/data validators rerun. Expensive diff matching is replaced solely by applying and reversing the already frozen exact recipes against regenerated bodies.',
              'qualification':'No old binary/trace bodies read or fabricated. Descriptor-only model is not a positive actual-copy receipt. Hosted original byte guards remain unchanged.',
              'execution':{'native':0,'provider_original':0,'old_binary_reads':0,'refs':0}}
    (ROOT/'reports/COMPLETE_REPRODUCTION.json').write_bytes(dump(record))
    print(json.dumps({'reproduction':pin(dump(record)),'status':record['status']}))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--frozen',type=Path,default=ROOT/'frozen')
    p.add_argument('--output',type=Path,default=ROOT/'reproduced')
    a=p.parse_args();run(a.frozen,a.output)
