"""Split saved literal checks; no transition generation or search is performed."""
from pathlib import Path
import hashlib, json, re

ROOT = Path(__file__).resolve().parent
OUT = ROOT / 'forward-split'
SRC = OUT / 'sources' / 'P196' / 'N228Head1816'
SRC.mkdir(parents=True, exist_ok=True)
data_path = ROOT / 'data' / 'reduced_certificate.json'
data = json.loads(data_path.read_text())
LIMIT = 16
HEADER = '''namespace N228Head1816
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.RenewalPrefixBarrier
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate
open N76LiteralBridge
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
'''

def lit(x):
    return '[' + ','.join(map(lit, x)) + ']' if isinstance(x, list) else str(x)

ordered = []
def put(name, body, **metadata):
    text = body + '\nend N228Head1816\n'
    path = SRC / (name + '.lean.txt')
    path.write_text(text)
    endpoints = ['N228Head1816.' + x for x in re.findall(r'^theorem\s+(\w+)', text, re.M)]
    ordered.append(dict(module='P196.N228Head1816.' + name,
        relative_path=str(path.relative_to(OUT)),
        imports=re.findall(r'^import\s+(\S+)', text, re.M),
        sha256=hashlib.sha256(path.read_bytes()).hexdigest(), bytes=path.stat().st_size,
        endpoints=endpoints, **metadata))

put('SplitCore', 'import P196.N228Head1816.Transfer\n\n' + HEADER + '''
/-- Combining already proved checks performs no new transition evaluation. -/
theorem stepCheck_append_checked (f : Frame) (A B D : List (List Nat))
    (ha : stepCheck f A D = true) (hb : stepCheck f B D = true) :
    stepCheck f (A ++ B) D = true := by
  unfold stepCheck
  rw [List.all_append]
  exact Bool.and_eq_true_iff.mpr ⟨ha,hb⟩

#print axioms stepCheck_append_checked
''', role='symbolic_composition')

phase_modules = []
for t in range(4, 24):
    chunks_by_kind = {}
    imports = []
    for kind in ('direct', 'refresh'):
        rows = data['stages'][t][kind]
        if kind == 'refresh':
            rows = [p + [a] for p in rows for a in range(19)]
        chunks = []
        for j in range(0, len(rows), LIMIT):
            idx = j // LIMIT
            tag = f'{kind}{t:02}Chunk{idx:02}'
            module = f'Split{t:02}{kind.capitalize()}{idx:02}'
            row_group = rows[j:j+LIMIT]
            put(module, 'import P196.N228Head1816.SplitCore\n\n' + HEADER + f'''
def {tag} : List (List Nat) := {lit(row_group)}

theorem {tag}_checked :
    stepCheck (tableFrame {t}) {tag} states{t+1:02} = true := by
  decide +kernel

#print axioms {tag}_checked
''', role='bounded_literal_chunk', phase=t, kind=kind, source_prefix_count=len(row_group),
                saved_row_range=[j,j+len(row_group)])
            imports.append('P196.N228Head1816.' + module)
            chunks.append(tag)
        chunks_by_kind[kind] = chunks

    body = '\n'.join('import ' + x for x in imports or ['P196.N228Head1816.SplitCore'])
    body += '\n\n' + HEADER
    for kind, chunks in chunks_by_kind.items():
        source = f'direct{t:02}' if kind == 'direct' else f'(N228RootPrefix1817.extendOne refresh{t:02})'
        body += f'\ntheorem {kind}Check{t:02} :\n    stepCheck (tableFrame {t}) {source} states{t+1:02} = true := by\n'
        if chunks:
            parts = ' ++ '.join(chunks + ['[]'])
            body += f'  have hparts : {source} = {parts} := by rfl\n  rw [hparts]\n'
            for tag in chunks:
                body += f'  apply stepCheck_append_checked _ _ _ _ {tag}_checked\n'
            body += '  rfl\n'
        else:
            body += '  rfl\n'
    body += f'''
theorem step{t:02} (Q Z : List Nat) (hw : 5 ≤ Q.length)
    (hp : HasPrefix states{t:02} Q)
    (hE : Accept (tableFrame {t}) Q Z) : HasPrefix states{t+1:02} Z := by
  exact transfer_with_refresh (tableFrame {t}) direct{t:02} refresh{t:02} states{t+1:02}
    Q Z (by decide) (by decide) (by decide) (by decide) (by decide)
    directCheck{t:02} refreshCheck{t:02} hw hp hE
#print axioms directCheck{t:02}
#print axioms refreshCheck{t:02}
#print axioms step{t:02}
'''
    name = f'Phase{t:02}'
    put(name, body, role='phase_composition', phase=t)
    phase_modules.append('P196.N228Head1816.' + name)

for block in range(1,6):
    body = '\n'.join(f'import P196.N228Head1816.Phase{t:02}' for t in range(block*4,block*4+4))
    put(f'Certificate{block}', body + '\n\nnamespace N228Head1816\n', role='compatibility_import_wrapper')

# Original Opening proof and all original statements are preserved byte-for-byte.
opening = ROOT / 'sources/P196/N228Head1816/Opening.lean'
target = SRC / 'Opening.lean.txt'
target.write_bytes(opening.read_bytes())
text = target.read_text()
ordered.append(dict(module='P196.N228Head1816.Opening',relative_path=str(target.relative_to(OUT)),
    imports=re.findall(r'^import\s+(\S+)',text,re.M),
    sha256=hashlib.sha256(target.read_bytes()).hexdigest(),bytes=target.stat().st_size,
    endpoints=['N228Head1816.'+x for x in re.findall(r'^theorem\s+(\w+)',text,re.M)],role='unchanged_final_composition'))

manifest = dict(status='UNCOMPILED_SOURCE_ONLY', original_saved_certificate_sha256=hashlib.sha256(data_path.read_bytes()).hexdigest(),
    original_forward_run=51652642245, original_forward_commit='79420202fad215b4943f4e0c62834ed8b9f2c514',
    original_failure='Certificate1 compile: INTERNAL PANIC: out of memory under 8 GiB',
    resource_change=False, original_transition_evaluations=0, new_searches=0,
    maximum_literal_prefixes_per_chunk=LIMIT,
    accepted_modules_reused=['P196.N228RootPrefix1817.Refresh','P196.N228Head1816.Data',
        'P196.N228Head1816.Transfer','P196.N228Head1816.Certificate0'],
    original_failed_sources_preserved='sources/P196/N228Head1816/Certificate1.lean through Certificate5.lean',
    ordered_targets=ordered)
(OUT/'manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
print(json.dumps({'modules':len(ordered),'chunks':sum(x['role']=='bounded_literal_chunk' for x in ordered),
    'endpoints':sum(len(x['endpoints']) for x in ordered),'manifest_sha256':hashlib.sha256((OUT/'manifest.json').read_bytes()).hexdigest()}))
