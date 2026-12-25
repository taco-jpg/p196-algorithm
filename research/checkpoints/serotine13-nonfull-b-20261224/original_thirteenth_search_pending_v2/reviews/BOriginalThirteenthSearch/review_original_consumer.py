"""Static type and source-identity checks for the independent source review."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, re

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
sha = lambda p: hashlib.sha256(Path(p).read_bytes()).hexdigest()
source = ROOT / 'BOriginalThirteenthSearch.lean.txt'
audit = ROOT / 'BOriginalThirteenthSearch.ImportedAudit.lean.txt'
assert sha(source) == '5f18b00758b7a958487ee6c60b27047d601bf5a08e67abb8fde25eb6e16ef7cc'
assert sha(audit) == 'ab5391e0cfb5b58a2d36852b920224c3b8a3bec5e7a99935f94567e5058e4e27'
s, a = source.read_text(), audit.read_text()
names = ['canonical_ordinary_history_search', 'actual_original_sharp_thirteenth_search_split']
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
assert re.findall(r'^#print axioms (\S+)', a, re.M) == ['P196Research13.BOriginalThirteenthSearch.' + n for n in names]
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b', s)
original_audit = (ROOT / 'historical/BOriginalThirteenthSearch.ImportedAudit.initial_282456b5.lean.txt').read_text()
assert a.replace('open P196Research13\n', '', 1) == original_audit

catalog = json.loads((WORK / 'p196_next_sharp_sources_inventory_v1/source_identity_catalog.json').read_text())['modules']
catalog = {r['module']: r for r in catalog}
fetched = []
for name, module, ref, blob in [
 ('ZeroGapBThirdActual','P196.Direct196Overflow.ZeroGapBThirdActual','b22aec9e3fb24a372f956535e3ce1804ea1648ae','b3fc6f701f185b67faf2d4f074ffcee8270c7add'),
 ('BFourthActual','P196.Direct196Overflow.BFourthActual','5f7ca5743b0879454e566107c80a7f2755373e4e','9f50fea582d9b421f4e058e7e77351bec0567108'),
 ('PalindromeBridge','P196.Agent104P620Witness.PalindromeBridge','240955fc8ea8bfb34f6e5d9c3ed514f440b2516e','0d9ed78cb9e12252b4e6564e61e362d4a36b5f81')]:
    p = ROOT / 'accepted_api_sources' / (name + '.lean.txt')
    old = catalog[module]
    assert sha(p) == old['source']['sha256'] and p.stat().st_size == old['source']['bytes']
    body = p.read_bytes()
    assert hashlib.sha1(b'blob ' + str(len(body)).encode() + b'\0' + body).hexdigest() == blob
    fetched.append({'module': module, 'ref': ref, 'git_blob_sha': blob,
                    'source_sha256': sha(p), 'accepted_object': old['object'],
                    'accepted_key': old['accepted_kernel_key'], 'evidence': old['evidence']})
paths = [
 'p196_original_sharp_guard/review_sources/LychrelDigitSums.lean.txt',
 'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet/accepted_research_sources/P196Research13/BDeltaOneEleventhNongrowth.lean.txt',
 'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet/accepted_research_sources/P196Research13/BDeltaOneNinthClock.lean.txt',
 'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet/accepted_research_sources/P196Research13/BDeltaOneEarlierClock.lean.txt',
 'nonfull_b_fourteenth_provenance_run51691883935/evidence/frozen_packet/accepted_research_sources/DeltaOneTripleOverflowActual.lean.txt',
 'p196_thirteenth_original_history/BDeltaOneThirteenthHistory.lean.txt',
 'p196_original_time119/BOriginalTime119.lean.txt',
 'p196_thirteenth_actual_search_adapter/BThirteenthActualSearch.lean.txt',
]
receipt = {
 'schema': 'p196-r13-independent-original-search-consumer-review-v1',
 'status': 'PASS_SOURCE_API_FULL_TYPES_NATIVE_PENDING',
 'reviewed_at_utc': datetime.now(timezone.utc).isoformat(),
 'source_sha256': sha(source), 'audit_sha256': sha(audit),
 'review_script_sha256': sha(__file__), 'public_endpoints': names,
 'alpha_normalized_full_type_sha256': types,
 'exact_original_api_bindings': fetched,
 'other_reviewed_source_bindings': [{'path': p, 'sha256': sha(WORK / p)} for p in paths],
 'proof_review': [
  'The accepted representation_next equality is used in its correct orientation; canonical_unique transports both reflected digits inside the exact target width.',
  'Accepted predecessor tuple destructuring was checked against original Third/Fourth and accepted Ninth/Eleventh APIs, including SevenHistory field widths and carries.',
  'The14 selected original canonical rows occur at t-13+j. Offsets from2m are[5,5,6,6,6,7,7,7,7,8,9,9,9,9]; source carries are0100100011000.',
  'All13 full joins are derived from canonical representations of adjacent original196 times. Independently selected existential witnesses are identified by uniqueness, never merely by matching prefixes.',
  'The SAME e13 supplied to the ordinary theorem supplies q0 and its source prefix. The final target row is the supplied d; accepted global overflowing-palindrome centre0 is transported at m+4.',
  'The original sharp hypotheses are unchanged. Pending Time119 supplies t>=125,m>=23; the accepted13-history disjunction preserves the complementary growth branch and invokes the conditional adapter only on the nongrowth branch.',
  'No closure of the finite discovered graph, absence of qualified states, or proof of P196 is claimed.',
  'Only the global imported-audit namespace opening changed. Both complete theorem types and source bytes are unchanged; proof binders in anonymous examples use underscore names.'
 ],
 'pending_dependencies': ['BOriginalTime119', 'BThirteenthLargeWidthSearchSpec', 'BThirteenthActualSearch'],
 'native_processes': 0, 'inverse_queries': 0, 'physical_queries': 0, 'orbit_evaluations': 0,
 'limitations': ['Source/API/full-type review is not Lean compilation or official kernel acceptance.']
}
out = ROOT / 'independent_source_review.json'
out.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps({'status': receipt['status'], 'receipt_sha256': sha(out), 'path': str(out)}))
