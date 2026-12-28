import hashlib
import json
import pathlib
import re
import shutil

B = pathlib.Path(__file__).resolve().parent
parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-next-ancestor-0002')
row_parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-filter-0001')
mirror_root = pathlib.Path('/workspace/scratch/root64-forward-private14-full113/objects')
mirror_module = 'P196.Actual196NongrowthAdjacency.ZeroGapGrowingNineMirrorTailForcesHighCut'
mirror_object = mirror_root / pathlib.Path(mirror_module.replace('.', '/') + '.olean')
mirror_source = pathlib.Path('/workspace/scratch/root64-six-r98-original-20261225/evidence/r64-middle-eleven-twelve-through-seventeen-native/evidence/imports/P196/Actual196NongrowthAdjacency/ZeroGapGrowingNineMirrorTailForcesHighCut.lean')
old = (parent / 'NormalSixteenNextAncestor.lean').read_text()
old_audit = (parent / 'NormalSixteenNextAncestorAudit.lean').read_text()
module = 'NormalSixteenNineReturn'
old_name = 'same_u26_nine_one_nine_next_ancestor'
new_name = 'same_u26_nine_one_nine_repeated_nine_rows'


def header(s, name):
    start = s.index('theorem ' + name)
    return s[start:s.index(':=', start)].rstrip()


def split(h):
    depth = 0
    for i in range(h.index('('), len(h)):
        depth += (h[i] == '(') - (h[i] == ')')
        if h[i] == ':' and depth == 0:
            return h[:i], h[i + 1:].strip()
    raise ValueError('header')


def args(h):
    binders, _ = split(h)
    i, names = binders.index('('), []
    while i < len(binders):
        if binders[i] != '(':
            i += 1
            continue
        j, depth = i + 1, 1
        while depth:
            depth += (binders[j] == '(') - (binders[j] == ')')
            j += 1
        names.extend(binders[i + 1:j - 1].split(':', 1)[0].split())
        i = j
    return names


def declaration(s, name):
    start = s.index('private theorem ' + name)
    end = re.search(r'\n(?:private theorem|theorem|def) ', s[start + 1:])
    return s[start:start + 1 + end.start() if end else len(s)].rstrip() + '\n'


def fp(data):
    if isinstance(data, str):
        data = data.encode()
    return {'bytes': len(data), 'sha256': hashlib.sha256(data).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest(), 'mode': '100644'}


prefix = old[:old.index('private theorem row_bit')].replace('import NormalSixteenNineFilter',
    'import NormalSixteenNextAncestor\nimport ' + mirror_module, 1).replace(
    'namespace P196.Research.NormalSixteenNextAncestor', 'namespace P196.Research.' + module, 1)
prefix += 'open P196.Research.NormalSixteenNextAncestor\n\n'
copies = [(name, declaration(old, name)) for name in ['row_bit', 'row_low', 'row_high', 'row_grow']]
copies.append(('row_ng', declaration((row_parent / 'NormalSixteenNineFilter.lean').read_text(), 'row_ng')))
binders, parent_type = split(header(old, old_name))
_, parent_literal = split(header(old_audit, 'literal_' + old_name))
binders = binders.replace('theorem ' + old_name, 'theorem ' + new_name, 1)
appendix = '''(Q U L 30 = 9 → U 31 = 9 →
      A 31 = 6 ∧ P 31 = 16 ∧ 34 ≤ V ∧ 36 ≤ L ∧ carry (Q U L) 32 = 1 ∧
      NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33)) ∧
      (U 32 = 6 → P 32 = 9 ∧ Matched A V 32 3 ∧ carry P (W - 32) = 0) ∧
      (U 32 = 9 → P 32 = 11 ∧ Matched A V 32 5 ∧ carry P (W - 32) = 1))'''
helpers = (B / 'NEW_LEMMAS.lean.txt').read_text()
definition = helpers[:helpers.index('private theorem')].split(':=', 1)[1].strip()
substitution = {'u': 'U 32', 't': 'T U L 32', 'r': 'R U L 32', 'q': 'Q U L 32',
                'a': 'carry U (L - 33)', 'b': 'carry (T U L) (L - 33)', 'c': 'carry (R U L) (L - 33)'}
expanded = re.sub(r'\b(u|t|r|q|a|b|c)\b', lambda m: substitution[m.group(0)], definition)
row_call = '''NineReturnRows (U 32) (T U L 32) (R U L 32) (Q U L 32)
        (carry U (L - 33)) (carry (T U L) (L - 33)) (carry (R U L) (L - 33))'''
literal_appendix = appendix.replace(row_call, '(' + expanded + ')')
for base in [3, 5]:
    literal_appendix = literal_appendix.replace('Matched A V 32 ' + str(base),
        '(A 32 = ' + str(base) + ' + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32))')
actual_header = binders + ':\n    (\n    ' + parent_type + ') ∧\n    ' + appendix
source = prefix + '\n'.join(body for _, body in copies) + '\n' + helpers + '\n'
source += actual_header + ' := by\n' + (B / 'ACTUAL_BODY.lean.txt').read_text()
source += '\n#print axioms ' + new_name + '\nend P196.Research.' + module + '\n'
literal_header = binders.replace('theorem ' + new_name, 'theorem literal_' + new_name, 1)
literal_header += ':\n    (\n    ' + parent_literal + ') ∧\n    ' + literal_appendix
audit = 'import ' + module + '\nnamespace P196.Research.' + module + 'Audit\n'
audit += 'open DecimalDigits FoldedDecimal Lychrel196\nopen P196.Research.SeventeenOneHistory24 P196.Research.' + module + '\n'
audit += 'set_option autoImplicit false\nset_option Elab.async false\n\n' + literal_header + ' :=\n  '
audit += new_name + ' ' + ' '.join(args(actual_header)) + '\n\n#print axioms literal_' + new_name
audit += '\nend P196.Research.' + module + 'Audit\n'
for name, data in [(module + '.lean', source), (module + 'Audit.lean', audit)]:
    with (B / name).open('x') as f:
        f.write(data)
interfaces = {new_name: {'header': actual_header, 'argument_names': args(actual_header), 'literal_audit_header': literal_header}}
(B / 'PUBLIC_INTERFACES.json').write_text(json.dumps(interfaces, indent=2) + '\n')
(B / 'PARENT_CONCLUSION_RETENTION.json').write_text(json.dumps({
    'schema': 1, 'parent_commit': None, 'parent_readback': None,
    'parent_local_packet_tree': '3070bd73372bfddd8560167ad8210a04b9abdc28',
    'parent_source': fp(old), 'parent_audit': fp(old_audit),
    'parent_publication_qualification': 'The parent is a completed checked local component with a complete 50-file local seal. Immutable publication is pending the shared GitHub quota recovery; no commit is invented.',
    'source_conclusion': parent_type, 'literal_conclusion': parent_literal,
    'new_appendix': appendix, 'new_literal_appendix': literal_appendix,
    'only_added_hypotheses': [], 'argument_count': 51,
    'mathematical_scope': 'SAME P31=16/base6 continuation under Q30=9 and U31=9. Reuses the accepted mirror-tail theorem and existing future constraints; no old 17-row finite classifier or enumeration is repeated.'}, indent=2) + '\n')
(B / 'EXACT_PRIVATE_COPIES.json').write_text(json.dumps({
    'schema': 1, 'supplier_sources': {'NormalSixteenNextAncestor.lean': fp(old),
                                    'NormalSixteenNineFilter.lean': fp((row_parent / 'NormalSixteenNineFilter.lean').read_bytes())},
    'copies': [{'name': name, **fp(body), 'text': body} for name, body in copies],
    'reproven_mirror_tail': 0, 'old_finite_enumeration_runs': 0}, indent=2) + '\n')
root_run = pathlib.Path('/workspace/scratch/root64-forward-private14-full113/target_00/RUN.json')
root_report = json.loads(root_run.read_text())
object_key = mirror_module.replace('.', '/') + '.olean'
mirror_pin = fp(mirror_object.read_bytes())
assert mirror_pin['sha256'] == root_report['input_objects'][object_key]['sha256']
assert mirror_pin['bytes'] == root_report['input_objects'][object_key]['bytes']
mirror_text = mirror_source.read_text()
mirror_name = 'growing_nine_mirror_boundary_forces_high_output_cut'
(B / 'MIRROR_API_BINDING.json').write_text(json.dumps({
    'schema': 1, 'module': mirror_module, 'theorem': mirror_name,
    'complete_header': header(mirror_text, mirror_name),
    'source_path': str(mirror_source), 'source': fp(mirror_text),
    'object_path': str(mirror_object), 'object': mirror_pin,
    'existing_accepted_input_key': object_key,
    'saved_current_input_receipt_path': str(root_run), 'saved_current_input_receipt': fp(root_run.read_bytes()),
    'saved_receipt_status': root_report['status'], 'saved_input_record': root_report['input_objects'][object_key],
    'source_banner_qualification': 'The old source banner says SOURCE_ONLY_NATIVE_PENDING. Its saved object is an already accepted input in the unchanged 63-object pool; this task applies that existing checked object and does not rebuild or re-admit it.'}, indent=2) + '\n')
deps = json.loads((parent / 'INPUT_OBJECT_BINDINGS.json').read_text())
parent_object = parent / 'NormalSixteenNextAncestor.olean'
deps[str(parent_object)] = hashlib.sha256(parent_object.read_bytes()).hexdigest()
deps[str(mirror_object)] = mirror_pin['sha256']
(B / 'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps, indent=2) + '\n')
driver = (parent / 'verify_three_stages.py').read_text().replace('NormalSixteenNextAncestor', module)
driver = driver.replace("names=['same_u26_nine_one_nine_next_ancestor']", "names=['" + new_name + "']")
driver = driver.replace('str(foundation_root),str(runtime/', 'str(foundation_root),' + repr(str(mirror_root)) + ',str(runtime/')
(B / 'verify_three_stages.py').write_text(driver)
print(json.dumps({'source': fp(source), 'audit': fp(audit), 'argument_count': len(args(actual_header)),
                  'dependencies': len(deps), 'disk_free': shutil.disk_usage(B).free}))
