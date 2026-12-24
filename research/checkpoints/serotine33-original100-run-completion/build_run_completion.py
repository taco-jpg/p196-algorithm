from pathlib import Path
import hashlib, json, re

work = Path('/workspace/scratch/28b42a0e9b1e/work')
root = work / 'lean/P196/Direct196History100'
names = ['NineRunExact', 'NineRunExistence', 'WholeProfile',
         'LongRunSecondScalar', 'NineRunShape', 'LongRunPhysical']
internal = {'P196.Direct196History100.' + n for n in names}
imports, sections, records, endpoints = set(), [], [], []
replacements = {
    '    SOURCE ONLY: this module has not passed its native acceptance gates.':
    '    Component originally drafted separately; final gates bind this grouped source.',
    '/-! UNVERIFIED SOURCE DRAFT: no Lean or checker execution has been launched.':
    '/-! Scalar component of the original100 coherent-run completion.',
    '/-! UNVERIFIED SOURCE DRAFT: no native acceptance gate has run.':
    '/-! Physical-shape component of the original100 coherent-run completion.',
}
for name in names:
    path = root / (name + '.lean')
    raw = path.read_text()
    lines, removed = [], []
    for line in raw.splitlines(keepends=True):
        if line.startswith('import '):
            module = line.strip().split()[1]
            if module not in internal:
                imports.add(module)
            removed.append(line.rstrip('\n'))
        else:
            content = line.rstrip('\n')
            lines.append(replacements.get(content, content) + ('\n' if line.endswith('\n') else ''))
    body = ''.join(lines)
    sections.append('-- BEGIN COMPONENT ' + name + '\n' + body + '\n-- END COMPONENT ' + name + '\n')
    eps = ['Direct196History100.' + n for n in re.findall(r'^#print axioms (\w+)', raw, re.M)]
    endpoints += eps
    records.append({'component': name, 'source_path': str(path),
                    'source_sha256': hashlib.sha256(raw.encode()).hexdigest(),
                    'removed_imports': removed,
                    'body_sha256_after_documented_comment_edits': hashlib.sha256(body.encode()).hexdigest(),
                    'endpoints': eps})
header = ('/-! Original100 coherent-run completion.\n'
          'Only new, previously uncompiled declaration bodies are grouped here.\n'
          'Completed scalar/physical/nine-run dependencies are imported unchanged.\n'
          'Acceptance status belongs to the exact source/object verification receipt. -/\n\n')
text = '\n'.join('import ' + m for m in sorted(imports)) + '\n\n' + header + '\n'.join(sections)
out = root / 'RunCompletion.lean'
out.write_text(text)
manifest = {'status': 'grouped_source_uncompiled', 'module': 'P196.Direct196History100.RunCompletion',
            'source_sha256': hashlib.sha256(text.encode()).hexdigest(),
            'source_bytes': len(text.encode()), 'accepted_imports': sorted(imports),
            'component_count': len(records), 'endpoint_count': len(endpoints),
            'comment_only_replacements': replacements, 'components': records}
(work / 'run_completion_grouping.json').write_text(json.dumps(manifest, indent=2) + '\n')
audit = 'import P196.Direct196History100.RunCompletion\n\n' + '\n'.join(
    '#check ' + n + '\n#print axioms ' + n for n in endpoints) + '\n'
(work / 'lean/RunCompletionAudit.lean').write_text(audit)
print(json.dumps({k: manifest[k] for k in ['status', 'source_sha256', 'source_bytes', 'component_count', 'endpoint_count']}, indent=2))
