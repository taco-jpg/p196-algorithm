#!/usr/bin/env python3
"""Assemble the U5 finite return and its three complete literal type audits.

This program operates on source text only. It never invokes Lean or a kernel checker.
"""
import argparse
import json
import re
from pathlib import Path
from data_parser import pin, decls, binders, expand

MODULE = 'P196.Direct196Nongrowth.OneLowTwoBackOddFiveReturn'
PARENT = 'P196.Direct196Nongrowth.OneLowTwoBackOddTerminalDepartures'
FRONTIER = 'P196.Direct196Nongrowth.OneLowTwoBackFirstDeparture'
NINE = 'P196.Direct196Nongrowth.OneLowTwoBackNineCorridor'
NOTEN = 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen'
PUBLIC = ['actual_low_one_zero_zero_back_one_one_one',
          'physical_odd_five_terminal_return',
          'selected_odd_five_terminal_return']
COPIES = {
    'context/Parent.lean.txt': [
        'back_equation', 'growth_identity', 'incoming_a_base',
        'matched_balance', 'matched_incoming', 'grown_width_lt',
        'predecessor_successor', 'strict_of_le_ne', 'matched_cases',
        'mismatch_nine_upper', 'fourteen_not_upper_nine',
        'stop_after_start', 'original_start_before_m'],
    'context/OneTenR1.lean.txt': ['nine_before_selected'],
    'context/SeventeenFollowing.lean.txt': ['bounded_low_one_zero_one_scalar'],
}


def alpha_definitions(definitions):
    """Rename every simple local let/quantifier binder before substitution.

    The frozen predicate corpus uses untyped comma-terminated quantifiers.
    Multiple binders such as ``exists j b`` must both be renamed. Unsupported
    binder syntax is rejected rather than silently expanded.
    """
    result, renamings = {}, {}
    corpus = '\n'.join(body for _, body in definitions.values())
    for name, (parameters, body) in definitions.items():
        locals_ = re.findall(r'\blet\s+([A-Za-z_][A-Za-z_0-9]*)', body)
        for match in re.finditer(r'[∀∃]\s*([^,]+),', body):
            raw = match[1].strip()
            if not re.fullmatch(r'[A-Za-z_][A-Za-z_0-9]*(?:\s+[A-Za-z_][A-Za-z_0-9]*)*', raw):
                raise ValueError('unsupported quantified binder in ' + name + ': ' + raw)
            locals_.extend(raw.split())
        locals_ = list(dict.fromkeys(locals_))
        if set(parameters) & set(locals_):
            raise ValueError('shadowed formal requires scoped alpha conversion: ' + name)
        mapping = {n: 'audit_' + name + '_' + n for n in locals_}
        if any(re.search(r'\b' + re.escape(v) + r'\b', corpus) for v in mapping.values()):
            raise ValueError('audit binder collision')
        changed = re.sub(r'\b[A-Za-z_][A-Za-z_0-9]*\b',
                         lambda m: mapping.get(m[0], m[0]), body)
        result[name] = (parameters, changed)
        renamings[name] = mapping
    return result, renamings


def build(root):
    read = lambda n: (root / n).read_text()
    write = lambda n, s: (root / n).write_text(s)
    save = lambda n, v: write(n, json.dumps(v, ensure_ascii=False, indent=2) + '\n')
    copied, origins = {}, {}
    for path, names in COPIES.items():
        content = read(path)
        parsed = decls(content)
        for name in names:
            assert name not in copied
            assert parsed[name]['private']
            copied[name] = parsed[name]['text']
            origins[name] = {'path': path, 'source': pin(content),
                             'declaration': pin(copied[name])}
    write('CopiedHelpers.lean.inc', '\n'.join(copied.values()))
    save('COPIED_HELPERS.json', {'bodies': copied, 'origins': origins})

    supplier = decls(read('context/FirstDeparture.lean.txt'))
    frontier = supplier['first_non_nine_reduced']
    frontier_args, frontier_premises, frontier_result = binders(frontier['header'])
    frontier_definition = ('def OddFiveReturnFrontier (e u : Nat → Nat) '
                           '(E L start selected : Nat) : Prop :=' +
                           frontier_result.rstrip() + '\n')
    write('Frontier.lean.inc', frontier_definition)

    parent_source = read('context/Parent.lean.txt')
    parent = decls(parent_source)['selected_odd_one_ten_terminal_departures']
    arguments, premises, conclusion = binders(parent['header'])
    addition = '''(u (i+1)=8 → i+2<selected →
    let m := ((i+1)+1)+1
    ∀ count, OddOneTenStop e u E L m selected count →
      let p := (m+2*count)+1
      p<selected → u p=5 → OddFiveTerminalProgress e u E L p selected)'''
    selected_type = premises + '\n  (' + conclusion.strip() + ') ∧\n  ' + addition
    write('Selected.lean.inc', 'theorem ' + PUBLIC[-1] + '\n    ' + selected_type +
          ' := by\n' + read('SelectedProof.lean.inc') + '\n')

    opens = re.findall(r'^open (.+)$', parent_source, flags=re.M)
    for namespace in [NINE, FRONTIER, PARENT]:
        if namespace not in opens:
            opens.append(namespace)
    header = 'import ' + PARENT + '\nimport ' + FRONTIER + '\n\n'
    header += ('/-! The strict U5 stop returns to the SAME-selected finite boundary.\n'
               'The p+1=selected arm is retained; the strict arm derives all room.\n'
               'The copied scalar is used with an auxiliary expression, never with\n'
               'the actual R-low-zero Q column as its R-low-one output. -/\n')
    header += 'namespace ' + MODULE + '\n' + ''.join('open ' + n + '\n' for n in opens)
    header += ('set_option autoImplicit false\nset_option Elab.async false\n'
               'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n')
    parts = ['Frontier.lean.inc', 'Definitions.lean.inc', 'CopiedHelpers.lean.inc',
             'Private.lean.inc', 'Physical.lean.inc', 'Transport.lean.inc', 'Selected.lean.inc']
    source = header + '\n'.join(read(n) for n in parts) + '\nend ' + MODULE + '\n'
    write('OneLowTwoBackOddFiveReturn.lean.txt', source)

    parsed = decls(source)
    inherited = json.loads(read('context/ParentConstruction.json'))
    known = {n: (v['parameters'], v['body'])
             for n, v in inherited['source_definitions'].items()}
    for path, names in {
        'context/NineCorridor.lean.txt': ['Frame'],
        'context/Boundary.lean.txt': ['BoundaryRows'],
    }.items():
        d = decls(read(path))
        for name in names:
            assert name not in known
            known[name] = (binders(d[name]['header'])[0], d[name]['body'])
    for name, d in parsed.items():
        if d['kind'] == 'def':
            assert name not in known
            known[name] = (binders(d['header'])[0], d['body'])
    auditknown, alpha = alpha_definitions(known)
    endpoints = []
    for name in PUBLIC:
        h = parsed[name]['header']
        args = binders(h)[0]
        full, order = expand(h, auditknown)
        example = ('example ' + full + ' := by\n  simpa only [' + ','.join(order) +
                   '] using (' + MODULE + '.' + name + ' ' + ' '.join(args) + ')\n')
        endpoints.append({'name': name, 'fully_qualified_name': MODULE + '.' + name,
                          'argument_count': len(args), 'argument_names': args,
                          'source_type': h, 'expanded_type': full,
                          'unfolded_definitions': order, 'complete_audit_example': example})
    audit = ('import ' + MODULE + '\n\n' + ''.join('open ' + n + '\n' for n in opens) +
             'open ' + MODULE + '\nset_option autoImplicit false\n\n')
    audit += '\n'.join(e['complete_audit_example'] for e in endpoints) + '\n'
    audit += ''.join('#print axioms ' + e['fully_qualified_name'] + '\n' for e in endpoints)
    write('ImportedAudit.lean.txt', audit)
    save('ENDPOINTS.json', {'module': MODULE, 'source': pin(source), 'audit': pin(audit),
                          'imports': [PARENT, FRONTIER], 'full_endpoint_count': len(PUBLIC),
                          'endpoints': endpoints, 'status': 'SOURCE_ONLY_NATIVE_PENDING'})
    save('CONSTRUCTION.json', {
        'module': MODULE, 'header': header, 'parts': parts,
        'part_pins': {n: pin(read(n)) for n in parts},
        'parent_arguments': arguments, 'literal_parent_premises': premises,
        'literal_parent_conclusion': conclusion, 'literal_new_consequence': addition,
        'frontier_supplier_arguments': frontier_args,
        'frontier_supplier_premises': frontier_premises,
        'literal_complete_frontier_conclusion': frontier_result,
        'source_definitions': {n: {'parameters': p, 'body': b}
                               for n, (p, b) in known.items()},
        'audit_definitions': {n: {'parameters': p, 'body': b}
                              for n, (p, b) in auditknown.items()},
        'audit_local_binder_renamings': alpha,
        'source': pin(source), 'audit': pin(audit),
    })
    supplier_paths = {
        FRONTIER + '.first_non_nine_reduced': 'context/FirstDeparture.lean.txt',
        NOTEN + '.actual_one_low_two_reflected_carries_lower_fourteen': 'context/NoTen.lean.txt',
        PARENT + '.selected_odd_one_ten_terminal_departures': 'context/Parent.lean.txt',
    }
    api = {}
    for fq, path in supplier_paths.items():
        raw = read(path)
        d = decls(raw)[fq.rsplit('.', 1)[-1]]
        assert not d['private']
        args = binders(d['header'])[0]
        api[fq] = {'context': path, 'source': pin(raw), 'argument_names': args,
                   'argument_count': len(args), 'complete_type': d['header']}
    save('API_MAP.json', {'public_calls': api, 'private_copies': origins,
                         'auxiliary_scalar_output_is_not_actual_Q': True,
                         'no_new_selected_room_or_future_Q_caller_premise': True})
    print(json.dumps({'source': pin(source), 'audit': pin(audit),
                      'arguments': [e['argument_count'] for e in endpoints],
                      'literal_helpers': len(copied)}))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('root', nargs='?', default='.')
    build(Path(parser.parse_args().root))
