#!/usr/bin/env python3
"""Prepare frozen imported-type audits for the three new branch modules."""
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent
packet = root / 'branch1279'
plan = json.loads((root / 'gate-plan.json').read_text())
plan['scope'] = 'Only the new scalar, physical-transport, and original-history branch1279 modules'
plan['targets'] = []

def expected_type(header):
    depth = 0
    for i, char in enumerate(header):
        if char in '({[':
            depth += 1
        elif char in ')}]':
            depth -= 1
        elif char == ':' and depth == 0:
            binders, result = header[:i].strip(), header[i+1:].strip()
            return ('∀ ' + binders + ',\n' if binders else '') + result
    raise ValueError('No top-level theorem type separator')

def argument_names(header):
    depth = 0
    start = None
    names = []
    for i, char in enumerate(header):
        if char in '({[':
            if depth == 0:
                start = i + 1
            depth += 1
        elif char in ')}]':
            depth -= 1
            if depth == 0:
                binder = header[start:i]
                names.extend(binder.split(':', 1)[0].strip().split())
        elif char == ':' and depth == 0:
            return names
    raise ValueError('Missing declaration separator')

for short in ['Scalar', 'PhysicalTransport', 'Consumer']:
    source = packet / (short + '.lean.txt')
    body = source.read_bytes()
    text = body.decode()
    namespace = re.search(r'^namespace (\S+)', text, re.M).group(1)
    module = 'P196.Prefix10171.Branch1279.' + short
    opens = re.findall(r'^open .+$', text, re.M)
    blocks = ['import ' + module, 'namespace ' + namespace] + opens + [
        'set_option autoImplicit false', 'set_option Elab.async false']
    names = []
    for match in re.finditer(r'^(?:theorem|lemma) (\w+)(.*?)\s*:=\s*by', text, re.M | re.S):
        name, header = match.group(1), match.group(2)
        full = namespace + '.' + name
        names.append(full)
        blocks += ['example' + header + ' := @' + full + ' ' + ' '.join(argument_names(header)),
                   '#check @' + full, '#print axioms ' + full]
    assert names and len(names) == len(set(names))
    blocks.append('end ' + namespace)
    audit = packet / 'audits' / (short + '.lean.txt')
    audit.parent.mkdir(exist_ok=True)
    audit.write_text('\n\n'.join(blocks) + '\n')
    plan['targets'].append({'source': source.name, 'module': module,
        'sha256': hashlib.sha256(body).hexdigest(), 'bytes': len(body),
        'endpoints': names, 'audit': str(audit.relative_to(packet)),
        'audit_sha256': hashlib.sha256(audit.read_bytes()).hexdigest()})

if not (packet / 'gate.py').exists():
    (packet / 'gate.py').write_bytes((root / 'gate.py').read_bytes())
(packet / 'gate-plan.json').write_text(json.dumps(plan, indent=2) + '\n')
print(json.dumps([{'module': t['module'], 'sha256': t['sha256'],
                  'endpoints': len(t['endpoints'])} for t in plan['targets']]))
