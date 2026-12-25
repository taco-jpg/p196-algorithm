"""One source-only resume report-binding repair; no driver or DB import."""
from pathlib import Path
import ast
import difflib
import hashlib
import json
import shutil

O = Path(__file__).resolve().parent
driver = O / 'discover_selected_five.py'
pins_path = O / 'pins.json'
old = driver.read_text()
old_pins_bytes = pins_path.read_bytes()
assert hashlib.sha256(old.encode()).hexdigest() == '076feab528badfff425f2a03a7739b0725118c565147f2cf32c8d3fa42ef071f'
assert hashlib.sha256(old_pins_bytes).hexdigest() == 'ee9d139747ab273c41496c3b3d36904be2849b35bff2a150042880aa4b425456'
needle = "            prior = json.loads((OUT / 'latest.json').read_text())\n"
addition = "            assert file_hash(OUT / prior['report']) == prior['report_sha256']\n"
assert old.count(needle) == 1 and addition not in old
new = old.replace(needle, needle + addition, 1)
assert new.replace(addition, '', 1) == old
ast.parse(new)
history = O / 'reviewed_versions/v1'
history.mkdir(parents=True, exist_ok=False)
for name in ['discover_selected_five.py', 'pins.json', 'source_preflight.json',
             'MANIFEST.json', 'discover_selected_five.additive.diff']:
    shutil.copyfile(O / name, history / name)
driver.write_text(new)
pins = json.loads(old_pins_bytes)
assert pins['preparation_hold'] is True
new_hash = hashlib.sha256(new.encode()).hexdigest()
pins['driver_sha256'] = new_hash
pins_path.write_text(json.dumps(pins, indent=2) + '\n')
restored = dict(pins)
restored['driver_sha256'] = hashlib.sha256(old.encode()).hexdigest()
assert restored == json.loads(old_pins_bytes)
patch = ''.join(difflib.unified_diff(old.splitlines(keepends=True), new.splitlines(keepends=True),
                                   fromfile='reviewed_versions/v1/discover_selected_five.py',
                                   tofile='discover_selected_five.py'))
(O / 'resume_report_binding.diff').write_text(patch)
(O / 'discover_selected_five.additive.diff').write_text(''.join(difflib.unified_diff(
    [], new.splitlines(keepends=True), fromfile='/dev/null', tofile='discover_selected_five.py')))
receipt = {
    'status': 'HELD_SOURCE_ONLY_EXACT_ONE_ASSERTION_REPAIR',
    'cause': 'Independent source review found the selected latest report hash was not checked on resume.',
    'old_driver_sha256': hashlib.sha256(old.encode()).hexdigest(),
    'new_driver_sha256': new_hash,
    'old_pins_sha256': hashlib.sha256(old_pins_bytes).hexdigest(),
    'new_pins_sha256': hashlib.sha256(pins_path.read_bytes()).hexdigest(),
    'added_line': addition.strip(),
    'all_other_driver_bytes_unchanged': True,
    'only_pin_driver_sha256_changed': True,
    'preparation_hold': True,
    'original_v1_checkpoint': 'd7152fee9aa93aed4e4d556f60917977423be22c',
    'original_v1_preflight_sha256': 'f8d0f74be6a235beae9a3aa1b86858a806a8c4436b85995fb159ac481fb98da3',
    'lean_source_and_full_audit_unchanged': True,
    'driver_executions': 0, 'database_opens': 0, 'physical_queries': 0,
    'native_processes': 0,
    'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
(O / 'source_preflight.json').write_text(json.dumps(receipt, indent=2) + '\n')
(O / 'resume_report_binding_receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
print(json.dumps(receipt))
