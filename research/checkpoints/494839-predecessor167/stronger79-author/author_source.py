"""Exact source adaptation only. Never calls the mathematical query."""
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
OLD = BASE / 'root_third65_resume_preparation/resume_third_column_to65.js'


def pin(raw):
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest(),
            'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest()}


old = OLD.read_text()
assert pin(old.encode())['git_blob'] == '3a34caced3dc57d58d012dcd1e601ebc04551f92'
current = old
edits = []


def change(name, before, after):
    global current
    assert current.count(before) == 1, (name, current.count(before))
    edits.append({'name': name, 'before': before, 'after': after})
    current = current.replace(before, after)


def region(name, start, end, replacement):
    a = current.index(start)
    b = current.index(end, a)
    change(name, current[a:b], replacement)


def fragment(name):
    return (HERE / 'regions' / (name + '.txt')).read_text()


change('signature_and_two_authenticated_terminal_inputs',
       'function resumeThirdColumnTo65(flat,leftRows,firstBase,firstDelta,twoBase,twoDelta,thirdBase,thirdDelta,lateBase,projection,resumes,limits={}) {',
       'function reopenThirdColumnThrough79(flat,leftRows,firstBase,firstDelta,twoBase,twoDelta,thirdBase,thirdDelta,lateBase,projection,resumes,terminal79,terminalJoin,limits={}) {')
change('exact_two_free65_histories',
       'assert(Array.isArray(resumes)&&resumes.length>=1&&resumes.length<=8,"one to eight exact same-horizon history inputs");',
       'assert(Array.isArray(resumes)&&resumes.length===2,"exact two authenticated free65 histories, in chronological order");')
anchor = ' assert(resumedDecisions.size===resumeLast.counts.unique_decisions&&resumedDecisions.size<549,"strict remaining work");\n'
change('authenticated_terminal_table_and_saved_join', anchor, anchor + fragment('terminal_input'))
region('stronger_horizon_counters', ' const counters={', ' const started=', fragment('counters'))
change('distinct_resource_identity', 'STOP=Symbol("THIRD65_RESOURCE_BOUNDARY")', 'STOP=Symbol("THIRD79_RESOURCE_BOUNDARY")')
region('future_negative_reuse_and_exact_terminal', ' function future(', ' function forced(', fragment('future'))
region('same_forced_carries_negative_reuse', ' function forced(', ' function witness(', fragment('forced'))
region('new_stronger_witness', ' function witness(', ' function verifySavedPositive(', fragment('witness'))
region('retained_12_positive_witnesses', ' function verifySavedPositive(', ' const decisions=', fragment('verify_positive'))
region('retain_280_negative_and_12_positive', ' for(const d of thirdBase.future_decisions){\n   const p=projected.get', ' function check(', fragment('retain_initial'))
change('append_original79_witness_to_new_positive',
'''       found={...q,incoming_context:a.context,incoming_context_index:n,
         path22_to65:witness(a.old_index,q.x22,q.y22,q.z22,code)};break;''',
'''       const path22_to65=witness(a.old_index,q.x22,q.y22,q.z22,code),end=path22_to65[43].state;
       const terminal=terminal65Info(...end);
       assert(terminal.feasible&&terminalPaths.has(terminal.root_index),"new positive joins exact79 witness");
       found={...q,incoming_context:a.context,incoming_context_index:n,path22_to65,
         terminal65_prefix:terminal.prefix,terminal79_root_index:terminal.root_index,
         path65_to79:terminalPaths.get(terminal.root_index)};break;''')
change('completed_reopen_counter', 'counters.reopened_positive_decisions++;active=null;', 'counters.completed_reopened_decisions++;active=null;')
change('stronger_record_provenance', 'before_phase65_resume:r.retained_future.slice()', 'before_stronger79_reopening:r.retained_future.slice()')
change('distinct_export_schema', 'schema:"P196.sparse-third-column-resume-through65.v1"', 'schema:"P196.sparse-third-column-reopening-through79.v1"')
change('explicit_exported_terminal_dependency',
'''   saved_incoming_reuse:{contexts:4,context_triples:25382,preimages:146,candidate_indices:533546,assignments_recomputed:0},''',
'''   saved_incoming_reuse:{contexts:4,context_triples:25382,preimages:146,candidate_indices:533546,assignments_recomputed:0},
   terminal_reuse:{phase:65,checked_horizon:79,complete_universe:6859,positive_prefixes:45,
     retained_free65_negative_decisions:280,retained_verified79_positive_decisions:12,
     invalidated_free65_chosen_positives:149,previously_unresolved_free65_decisions:108,
     original_pending_cursor:resumeCursor,terminal_query_replays:0},''')
old_qualification = current[current.index('   qualification:"Necessary width>=15'):current.index('\n   old_one_column_query_replays:')]
new_qualification = '''   qualification:"Necessary width>=15 continuation of the original136 original15 contexts. The unchanged three-column recurrence runs only22..65; its terminal predicate is exact membership in the45 complete phase65 four-prefixes admitting a guarded partial-prefix path through79. All completed free65 negatives remain reusable, including complete pending-candidate predecessors. Free65 positive states only order both alternatives; they never shortcut the stronger endpoint. Exactly12 complete saved decision witnesses join the audited79 table and are retained;149 other chosen positives remain unresolved alongside108 earlier unknowns. SAME incoming phase21 assignments and SAME c22,c23,c24 codes are retained. No55/56/57 profile is assumed. All new positive witnesses include the exact original65..79 witness. No outgoing79, scalar endpoint or whole cap is asserted. Exported memo_extension and forced_extension contain ONLY fresh classifications for the stronger endpoint; all earlier free65 inputs and this result must be retained for a future continuation. Interrupted states are not negative and unresolved record alternatives remain retained. Finite completeness and actual-row Lean proofs remain separate.",'''
change('complete_stronger_horizon_qualification', old_qualification, new_qualification)

back = current
for edit in reversed(edits):
    assert back.count(edit['after']) == 1, edit['name']
    back = back.replace(edit['after'], edit['before'])
assert back == old
forward = old
for edit in edits:
    assert forward.count(edit['before']) == 1, edit['name']
    forward = forward.replace(edit['before'], edit['after'])
assert forward == current
new_raw = current.encode()
(HERE / 'reopen_third_column_through79.js').open('xb').write(new_raw)
inverse = {'schema': 'P196.third79-exact-source-inverse.v1', 'predecessor': pin(old.encode()), 'current': pin(new_raw),
           'operation_count': len(edits), 'operations': edits, 'whole_forward_exact': True, 'whole_inverse_exact': True,
           'query_invocations': 0, 'native_invocations': 0}
(HERE / 'SOURCE_INVERSE.json').open('x').write(json.dumps(inverse, ensure_ascii=False, indent=2) + '\n')
print(json.dumps({'source': pin(new_raw), 'inverse': pin((HERE / 'SOURCE_INVERSE.json').read_bytes()), 'operations': len(edits), 'query_invocations': 0}))
