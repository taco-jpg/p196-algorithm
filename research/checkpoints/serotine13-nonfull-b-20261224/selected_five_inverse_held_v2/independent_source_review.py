"""Static source/identity review only; never import either numerical engine."""
from pathlib import Path
import ast, datetime, hashlib, json, re

ROOT = Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

old = (ROOT / 'reviewed_versions/v1/discover_selected_five.py').read_text()
new = (ROOT / 'discover_selected_five.py').read_text()
line = "            assert file_hash(OUT / prior['report']) == prior['report_sha256']\n"
assert new.count(line) == 1
assert new.replace(line, '', 1) == old
assert sha(ROOT / 'discover_selected_five.py') == 'aa3228d4e783bc8f2ae2f71ae797523f8435291dc316a6c439bfd5f5ce55fbf5'
pins = json.loads((ROOT / 'pins.json').read_text())
oldpins = json.loads((ROOT / 'reviewed_versions/v1/pins.json').read_text())
assert pins['preparation_hold'] is True
assert {k:v for k,v in pins.items() if k != 'driver_sha256'} == {k:v for k,v in oldpins.items() if k != 'driver_sha256'}
assert pins['driver_sha256'] == sha(ROOT / 'discover_selected_five.py')
for name in ['engine','original_pins','terminal_labels','intersection_receipt']:
    assert sha(Path(pins[name]['path'])) == pins[name]['sha256']
tree = ast.parse(new)
assert not any(isinstance(n,ast.Call) and isinstance(n.func,ast.Attribute) and n.func.attr == 'nexts' for n in ast.walk(tree))
classes = [n for n in ast.walk(tree) if isinstance(n,ast.ClassDef) and n.name == 'Cache']
assert len(classes) == 1
assert [n.name for n in classes[0].body if isinstance(n,ast.FunctionDef)] == ['commit']
assert 'engine.Search.commit(self, kind, payload)' in new
assert "assert kind in CACHE_EVENTS" in new
assert "assert fifo_frame(self.state) == self.frozen_fifo" in new
assert "self.cache.component_table()" in new and "assert self.cache.state" not in new
labels = json.loads((ROOT / 'terminal_labels.json').read_text())
lean = (ROOT / 'BThirteenthSelectedFiveSpec.lean.txt').read_text()
audit = (ROOT / 'BThirteenthSelectedFiveSpec.ImportedAudit.lean.txt').read_text()
pattern = r'\{ label := (\d+), forwardId := (\d+), originalRootId := (\d+), centreDigit := (\d+), ports := \[(.*?)\] \}'
def records(text):
    out = []
    for a,b,c,d,ports in re.findall(pattern,text,re.S):
        states = [tuple(map(int,x)) for x in re.findall(r'\u27e8(\d+),(\d+),(\d+),(-?\d+),true\u27e9',ports)]
        assert len(states) == 13
        encoded = bytes(h | lo << 1 | hi << 2 | 8 | (delay + 1) << 4 for h,lo,hi,delay in states)
        out.append((int(a),int(b),int(c),int(d),encoded.hex()))
    return out
expected = [(r['terminal_label'],r['forward_id'],r['global_root_id'],r['centre_digit'],r['ports_hex']) for r in labels]
assert records(lean) == expected + expected
assert records(audit) == expected
assert lean.count('theorem selected_') == 2
assert audit.count('#print axioms ') == 2
assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide)\b',lean)
api = ROOT.parent / 'p196_thirteenth_backward_zero/BThirteenthBackwardZeroSpec.lean.txt'
assert 'theorem inverse_zero_path_complete {n : Nat} {ss ts : List State}' in api.read_text()
assert 'ss.map norm \u2208 backwardZeros n (ts.map norm)' in api.read_text()
receipt = {
  'status':'SOURCE_API_AND_IDENTITY_REVIEW_PASS_NATIVE_PENDING',
  'reviewer':'/root/frontier_audit', 'researcher':137,
  'utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
  'bindings':{n:{'bytes':(ROOT/n).stat().st_size,'sha256':sha(ROOT/n)} for n in [
    'discover_selected_five.py','pins.json','terminal_labels.json',
    'BThirteenthSelectedFiveSpec.lean.txt','BThirteenthSelectedFiveSpec.ImportedAudit.lean.txt']},
  'original_engine_sha256':pins['engine']['sha256'],
  'old_driver_preserved_sha256':sha(ROOT/'reviewed_versions/v1/discover_selected_five.py'),
  'review_script_sha256':sha(Path(__file__)),
  'reviewed_source_properties':[
    'Only original cache commit is overridden; unchanged query algorithms are inherited.',
    'Authoritative lock, complete empty answers, partial query cursors and FIFO frame are retained.',
    'Selected keys preserve terminal label; every ordered answer creates its same-label physical edge.',
    'Shared original836 component table is required complete before read-only reconstruction.',
    'Combined old plus selected stored node/edge caps and original disk/memory/time guards are retained.',
    'Closed selected report hash is now checked on resume; distinct global cache handoff preserves original window10.',
    'All65 state literals in source, theorem and full audit exactly match the saved five terminal records.',
    'Generic Lean membership retains SAME root record and delegates inverse_zero_path_complete.',
    'No terminal validity, global root coverage, finite height or P196 resolution is asserted.'
  ],
  'database_opens':0,'engine_imports':0,'physical_queries':0,'native_processes':0,
  'remaining_boundary':'Actual execution and both Lean endpoints remain unverified; reviewed evidence is source/data identity only.'
}
(ROOT/'independent_source_review.json').write_text(json.dumps(receipt,sort_keys=True,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'receipt_sha256':sha(ROOT/'independent_source_review.json'),'driver':pins['driver_sha256']}))
