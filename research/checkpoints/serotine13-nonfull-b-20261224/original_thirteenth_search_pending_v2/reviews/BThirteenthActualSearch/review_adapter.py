"""Static binding/full-type checks accompanying the independent proof review."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
source = ROOT / 'BThirteenthActualSearch.lean.txt'
audit = ROOT / 'BThirteenthActualSearch.ImportedAudit.lean.txt'
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert sha(source) == 'c350fa8b24964dd8a761f2559b666afb8e1e305e83f88e3db066d35491b7ff30'
assert sha(audit) == 'b3b12ab162efdc12d951752f251fc8bab082703a5fe5a3f7ea9bd1d6edee5600'
s, a = source.read_text(), audit.read_text()
names = ['actual_thirteen_search_reachable', 'actual_thirteen_center_flush',
         'actual_thirteen_qualified', 'actual_late_canonical_history_qualified']
assert re.findall(r'^theorem (\w+)', s, re.M) == names
normalize = lambda x: re.sub(r'\s+', '', re.sub(r'\b_(h\w*)\b', r'\1', x))
examples = dict((name, body) for body, name in re.findall(r'example\s*:\s*(.*?)\s*:=\s*(\w+)', a, re.S))
assert set(examples) == set(names)
types = {}
for name in names:
    h = re.search(r'theorem ' + name + r'\b(.*?) := by', s, re.S).group(1)
    depth = 0
    for i, c in enumerate(h):
        if c == '(': depth += 1
        elif c == ')': depth -= 1
        elif c == ':' and depth == 0: break
    else: raise AssertionError(name)
    full = '∀ ' + h[:i] + ',' + h[i+1:]
    assert normalize(full) == normalize(examples[name]), name
    types[name] = hashlib.sha256(normalize(full).encode()).hexdigest()
assert re.findall(r'^#print axioms (\S+)', a, re.M) == ['P196Research13.BThirteenthActualSearch.' + n for n in names]
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', s)
prior = (ROOT / 'historical/BThirteenthActualSearch.digit_bound_fixed_23d7.lean.txt').read_text()
expected = prior
for text in ['by simp [width13]; omega', 'by simp [node13,grammarAt]; omega', 'by simp; omega']:
    expected = expected.replace(text, text.replace('; omega', ' <;> omega'))
assert s == expected

api_paths = [
 'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet/accepted_research_sources/DeltaOneTripleOverflowActual.lean.txt',
 'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet/accepted_research_sources/DeltaOneTripleOverflowDefs.lean.txt',
 'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet/accepted_research_sources/P196Research13/BTwelfthResidueSignature.lean.txt',
 'nonfull_b_thirteenth_canonical_run51687877016/evidence/frozen_packet/sources/P196Research13/BTwelfthCanonicalResidue.lean.txt',
 'p196_twelfth_recovery/original_5000/accepted_physical_sources/Agent107TransducerDefs.lean',
 'p196_thirteenth_large_width_search/BThirteenthLargeWidthSearchSpec.lean.txt',
]
receipt = {
 'schema': 'p196-r13-independent-conditional-search-adapter-review-v1',
 'status': 'PASS_SOURCE_API_FULL_TYPES_NATIVE_PENDING',
 'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
 'source_sha256': sha(source), 'audit_sha256': sha(audit),
 'review_script_sha256': sha(__file__), 'public_endpoints': names,
 'alpha_normalized_full_type_sha256': types,
 'api_sources': [{'path': p, 'sha256': sha(WORK / p)} for p in api_paths],
 'pending_dependency': 'BThirteenthLargeWidthSearchSpec; source completeness is reviewed, native acceptance is not asserted.',
 'proof_review': [
  'All13 rows retain the same q family and complete successor joins; source widths2k+[1,1,2,2,2,3,3,3,3,4,5,5,5,5] and clock0100100011000 agree.',
  'Pair-step bounds follow from every source width>=2k+1. Initial states, feed completeness and grammar-step APIs are reused exactly.',
  'Source third coefficient remains coupled to prefix[5,14,a] with a in[2,3,7,8]; no relaxed independent first-three selection is introduced.',
  'The residue singleton-append rule and capped depth recurrence preserve the source word along the same path.',
  'Odd/even terminal composition retains all13 ports, two final pair outputs and the final odd centre; prepend bounds use k>=1.',
  'Canonical source at t-13 supplies the same middle digit and mod11 condition. The accepted digit bound<=9 is explicitly converted to<10.',
  'Target B prefix supplies both terminal11 letters; supplied final centre0 remains explicit. No fullgraph closure or original196 exclusion is asserted.',
  'The26 proof-only simp sequencing corrections prevent omega from being invoked after simp closes a goal. All definitions, public types and audit bytes are unchanged from23d7.'
 ],
 'native_processes': 0, 'graph_queries': 0, 'inverse_queries': 0, 'orbit_evaluations': 0,
 'limitations': ['This is source/API review, not Lean compilation or official kernel acceptance.']
}
out = ROOT / 'independent_source_review.json'
out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': receipt['status'], 'receipt_sha256': sha(out), 'path': str(out)}))
