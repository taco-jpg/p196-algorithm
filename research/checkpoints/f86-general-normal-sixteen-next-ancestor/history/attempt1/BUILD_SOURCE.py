import hashlib
import json
import pathlib
import re
import shutil

B = pathlib.Path(__file__).resolve().parent
parent = pathlib.Path('/workspace/scratch/cap-normal-sixteen-nine-filter-0001')
old = (parent / 'NormalSixteenNineFilter.lean').read_text()
old_audit = (parent / 'NormalSixteenNineFilterAudit.lean').read_text()
module = 'NormalSixteenNextAncestor'
old_name = 'same_u26_nine_one_nine_nine_next_rows'
new_name = 'same_u26_nine_one_nine_next_ancestor'


def header(s, name):
    start = s.index('theorem ' + name)
    return s[start:s.index(':=', start)].rstrip()


def split(h):
    start, depth = h.index('('), 0
    for i in range(start, len(h)):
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


prefix = old[:old.index('private theorem row_bit')].replace(
    'import NormalSixteenTerminalRoom', 'import NormalSixteenNineFilter', 1).replace(
    'namespace P196.Research.NormalSixteenNineFilter', 'namespace P196.Research.' + module, 1)
prefix += 'open P196.Research.NormalSixteenNineFilter\n\n'
copies = [(name, declaration(old, name)) for name in ['row_bit', 'row_low', 'row_high', 'row_grow']]
binders, parent_type = split(header(old, old_name))
_, parent_literal = split(header(old_audit, 'literal_' + old_name))
binders = binders.replace('theorem ' + old_name, 'theorem ' + new_name, 1)
appendix = '''(Q U L 30 = 9 →
      1 ≤ A 31 ∧ A 31 ≤ 6 ∧ A 31 ≤ P 32 ∧ P 32 ≤ A 31 + 10 ∧
      A 31 ≤ U 32 ∧ U 32 ≤ A 31 + 9 ∧
      (Matched A V 32 (P 32 - A 31) ∨
       (A 32 = 9 ∧ P 32 = A 31 + 10 ∧ U 32 = 2 * A 31 + 2 ∧
        carry A (V - 32) = 1 ∧ carry A (V - 33) = 1 ∧ carry A 33 = 0)) ∧
      ((carry U (L - 32) = 1 ∨ U 31 = 9) →
        Matched A V 32 (P 32 - A 31) ∧ 34 ≤ V ∧ 36 ≤ L))'''
matched = '(A 32 = (P 32 - A 31) + 9 * carry A (V - 32) ∧ carry A 33 = carry A (V - 32))'
literal_appendix = appendix.replace('Matched A V 32 (P 32 - A 31)', matched)
actual_header = binders + ':\n    (\n    ' + parent_type + ') ∧\n    ' + appendix
source = prefix + '\n'.join(body for _, body in copies) + '\n' + (B / 'NEW_LEMMAS.lean.txt').read_text()
source += '\n' + actual_header + ' := by\n' + (B / 'ACTUAL_BODY.lean.txt').read_text()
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
    'schema': 1, 'parent_commit': 'e6ebad64d3d22e70ad78b28025ba536a7fdc4b71',
    'parent_readback': 'd75f9024e7fc96711dee455d8932e2267ee2d65d',
    'source_conclusion': parent_type, 'literal_conclusion': parent_literal,
    'new_appendix': appendix, 'new_literal_appendix': literal_appendix,
    'only_added_hypotheses': [], 'argument_count': 51,
    'mathematical_scope': 'SAME A/P/U ancestor transition from the already checked Q30=9 row31 alternatives. No new future-nine guard, realizability assumption, width premise, or finite enumeration.'}, indent=2) + '\n')
(B / 'EXACT_PRIVATE_COPIES.json').write_text(json.dumps({
    'schema': 1, 'supplier_commit': 'e6ebad64d3d22e70ad78b28025ba536a7fdc4b71',
    'supplier_file': 'NormalSixteenNineFilter.lean',
    'copies': [{'name': name, **fp(body), 'text': body} for name, body in copies],
    'generic_transfer': 'P196.Research.NineMatchedAncestorPorts.same_matched_ancestor_transfer',
    'generic_room': 'P196.Research.UniformOneBoundary.matched_terminal_room',
    'reproven_generic_transfers': 0, 'finite_enumerations': 0}, indent=2) + '\n')
deps = json.loads((parent / 'INPUT_OBJECT_BINDINGS.json').read_text())
parent_object = parent / 'NormalSixteenNineFilter.olean'
deps[str(parent_object)] = hashlib.sha256(parent_object.read_bytes()).hexdigest()
(B / 'INPUT_OBJECT_BINDINGS.json').write_text(json.dumps(deps, indent=2) + '\n')
driver = (parent / 'verify_three_stages.py').read_text().replace('NormalSixteenNineFilter', module)
driver = driver.replace("names=['future_nine_excludes_bad_next','same_u26_nine_one_nine_nine_next_rows']", "names=['" + new_name + "']")
driver = driver.replace("assert not obj.exists() and not report_path.exists()", "assert not obj.exists() and not report_path.exists()\nassert __import__('shutil').disk_usage(root).free >= 33554432")
(B / 'verify_three_stages.py').write_text(driver)
print(json.dumps({'source': fp(source), 'audit': fp(audit), 'argument_count': len(args(actual_header)),
                  'dependencies': len(deps), 'disk_free': shutil.disk_usage(B).free}))
