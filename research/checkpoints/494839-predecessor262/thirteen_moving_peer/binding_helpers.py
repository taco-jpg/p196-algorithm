import hashlib
import re

def pin(value):
    b = value if isinstance(value, bytes) else value.encode()
    return {'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest(),
            'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest()}

def parse(text, module, path, wanted=None):
    namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
    starts = list(re.finditer(r'^(?P<mods>(?:(?:private|noncomputable|protected) )*)(?P<kind>theorem|def|abbrev|structure|instance)\b(?P<tail>[^\n]*)', text, re.M))
    result = []
    anon = 0
    for i, m in enumerate(starts):
        kind = m.group('kind')
        if kind == 'instance':
            anon += 1
            name = '@source_instance_' + str(anon)
        else:
            name = re.match(r'\s+([A-Za-z0-9_]+)', m.group('tail')).group(1)
        if wanted is not None and name not in wanted:
            continue
        end = starts[i + 1].start() if i + 1 < len(starts) else len(text)
        block = text[m.start():end]
        stop = re.search(r'^(?:#print axioms|end\b|/--|/-!)', block, re.M)
        if stop:
            block = block[:stop.start()]
        block = block.rstrip()
        end = m.start() + len(block)
        sep = re.search(r' where\n' if kind == 'structure' else r'\s+:=', block)
        assert sep, (module, name)
        record = {'module': module, 'name': name,
                  'qualified_name': None if kind == 'instance' else namespace + '.' + name,
                  'source_scoped_id': module + ':' + name, 'kind': kind,
                  'visibility': 'private' if 'private' in m.group('mods') else 'public',
                  'source_file': path, 'source': pin(text),
                  'span': {'char_start': m.start(), 'char_end': end,
                           'byte_start': len(text[:m.start()].encode()), 'byte_end': len(text[:end].encode())},
                  'full': block, 'type': block[:sep.start()], 'separator': sep.group(), 'body': block[sep.end():]}
        for field in ['full', 'type', 'body']:
            record[field + '_pin'] = pin(record[field])
        result.append(record)
    if wanted is not None:
        assert set(wanted) == {r['name'] for r in result}, (module, wanted)
    return namespace, result
