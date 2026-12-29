"""Record-local map splices with full decoded comparison, without whole-map JSON copies."""
import itertools
import json
import re

FIELDS = re.compile(rb'(?m)^  ("(?:[^"\\]|\\.)*"): ')
ROW_END = re.compile(rb'(?m)^    }(,?)\n')
STREAMED = frozenset(('moves', 'edits', 'new_files'))


def need(ok, message):
    if not ok:
        raise ValueError(message)


def events(raw):
    """Decode every value; large record arrays are decoded one exact row at a time."""
    need(raw.startswith(b'{\n') and raw.endswith(b'}\n'), 'Map outer format')
    fields = list(FIELDS.finditer(raw))
    need(fields and fields[0].start() == 2, 'Map first field')
    seen = set()
    for number, match in enumerate(fields):
        key = json.loads(match.group(1))
        need(key not in seen, 'Duplicate top-level map key')
        seen.add(key)
        start = match.end()
        stop = fields[number + 1].start() if number + 1 < len(fields) else len(raw) - 2
        need(raw[stop - 1:stop] == b'\n', 'Map field newline')
        end = stop - 1
        if number + 1 < len(fields):
            need(raw[end - 1:end] == b',', 'Map field separator')
            end -= 1
        if key not in STREAMED:
            yield ('value', key, json.loads(raw[start:end]))
            continue
        need(raw[start:start + 1] == b'[' and raw[end - 1:end] == b']', 'Record array envelope')
        yield ('start', key)
        if raw[start:end] == b'[]':
            yield ('end', key, 0, start + 1)
            continue
        need(raw[start:start + 2] == b'[\n', 'Record array opening')
        cursor, index, last_end = start + 2, 0, start + 1
        while cursor < end - 1:
            need(raw[cursor:cursor + 6] == b'    {\n', 'Expected canonical record object')
            closing = ROW_END.search(raw, cursor)
            need(closing is not None and closing.end() <= end, 'Record object terminator')
            row_end = closing.start() + 5
            row = json.loads(raw[cursor:row_end])
            need(isinstance(row, dict), 'Map record must be an object')
            yield ('row', key, index, row, cursor, row_end)
            index += 1
            last_end = row_end
            cursor = closing.end()
            if closing.group(1):
                need(cursor < end - 1 and raw[cursor:cursor + 6] == b'    {\n', 'Trailing or malformed row comma')
            else:
                need(raw[cursor:end - 1] == b'  ', 'Record array closing indentation')
                cursor = end - 1
        yield ('end', key, index, last_end)


def decoded(event):
    if event[0] == 'row':
        return event[:4]
    if event[0] == 'end':
        return event[:3]
    return event


def archival_move_append(row, selector):
    """Permit only the fixed byte-identical implicit helper owner."""
    old = "tools/maintenance/run_organization_audits.py"
    new = "docs/history/infrastructure/organization-audits/run_organization_audits.py"
    literal = {"bytes": 4724,
               "sha256": "4c9134b9caa1daddf31aa77152007e122c25645163a4ae96455118fc793574d0",
               "git_blob": "3b186c8191f4132b4ec2e334ebc1edbca73f9175"}
    need(isinstance(row, dict) and selector == {"old_path": old, "new_path": new}
         and row.get("old_path") == old and row.get("new_path") == new,
         "Only the fixed implicit archival helper may append a move")
    for prefix in ("old", "new"):
        need(row.get(prefix + "_mode") == "100644"
             and type(row.get(prefix + "_bytes")) is int
             and row.get(prefix + "_bytes") == literal["bytes"]
             and row.get(prefix + "_sha256") == literal["sha256"]
             and row.get(prefix + "_blob") == literal["git_blob"],
             "Appended archival helper identity differs")
    need(row.get("reference_policy") == "historical"
         and row.get("immutable") is True and row.get("immutable_evidence") is True
         and row.get("content_status") == "byte-identical-reviewed-archive"
         and row.get("reason") ==
             "Preserve the exact original517 helper at its reviewed inactive archive path without inferring original execution.",
         "Appended archival helper disposition differs")
    followups = row.get("source_preservation_followups")
    need(isinstance(followups, list) and len(followups) == 1
         and isinstance(followups[0], dict), "Complete archival helper provenance required")
    record = followups[0]
    need(record.get("kind") == "reviewed-byte-identical-archival-baseline-relocation"
         and record.get("original_path") == old and record.get("before_current_path") == old
         and record.get("after_current_path") == new
         and record.get("identity") == {**literal, "mode": "100644"}
         and record.get("original_identity") == literal
         and record.get("content_bytes_unchanged") is True
         and record.get("one_hop_original_owner") is True
         and record.get("current_archival_payload_policy") == "historical"
         and record.get("current_archival_payload_immutable") is True
         and record.get("prior_baseline_content_inverse_preserved") is True
         and record.get("original_execution_status") == "UNKNOWN"
         and record.get("native_acceptance_claimed") is False,
         "Appended archival helper provenance differs")
    source = record.get("source")
    need(isinstance(source, dict)
         and source.get("kind") == "reviewed-current-component-correspondence"
         and source.get("old_runtime_execution_recreated") is False
         and isinstance(source.get("components"), list) and source["components"]
         and source["components"][-1] == {
             "name": "C45-research-navigation-and-historical-verification-infrastructure",
             "source": {"bytes": 320536,
                        "sha256": "add817c1c67e22610f5e44b67d781cd1437ea029e6a4760762be9ce6474498e1",
                        "git_blob": "ffb5638a6e16cede67b92ccbc2c2416815837f27"},
             "selector": "/operations/6"},
         "Appended archival helper lacks its exact reviewed source")


def update(old_map, overlay, packet, L):
    """Preserve unrelated bytes and independently compare every decoded JSON value."""
    operations, groups, matched = [], {}, {}
    for number, op in enumerate(overlay['operations']):
        collection, selector = op['collection'], op['selector']
        need(collection in STREAMED, 'Unsupported record collection')
        keys = tuple(sorted(selector))
        value = tuple(selector[k] for k in keys)
        bucket = groups.setdefault(collection, {}).setdefault(keys, {})
        need(value not in bucket, 'Duplicate operation selector')
        bucket[value] = number
        operations.append((op, json.loads(L.bind(packet, op['after'])),
                           json.loads(L.bind(packet, op['before'])) if 'before' in op else None))
    replacements, splices = {}, []
    append_rows = {'moves': [], 'edits': [], 'new_files': []}
    base, array_ends, applied, reused = None, {}, 0, 0
    for event in events(old_map):
        if event[:2] == ('value', 'base_commit'):
            base = event[2]
        if event[0] == 'end':
            array_ends[event[1]] = (event[2], event[3])
        if event[0] != 'row':
            continue
        _, collection, index, current, start, end = event
        for keys, bucket in groups.get(collection, {}).items():
            number = bucket.get(tuple(current.get(k) for k in keys))
            if number is None:
                continue
            need(number not in matched, 'Nonunique selected record')
            matched[number] = index
            op, after, before = operations[number]
            if current == after:
                reused += 1
                continue
            need(op['operation'] == 'replace' and current == before,
                 'Changed selected record: ' + str(op['selector']))
            raw_before = old_map[start:end]
            need(raw_before == L.render_row(before), 'Selected record byte preimage')
            splices.append({'offset': start, 'before': raw_before, 'after': L.render_row(after),
                            'collection': collection, 'selector': op['selector']})
            replacements[collection, index] = after
            applied += 1
    need(base == overlay['base_commit'], 'Original baseline changed')
    for number, (op, after, before) in enumerate(operations):
        if number in matched:
            continue
        need(op['operation'] == 'append' and op['collection'] in append_rows and before is None,
             'Selected replacement record absent')
        if op['collection'] == 'moves':
            archival_move_append(after, op['selector'])
        append_rows[op['collection']].append(after)
        applied += 1
    for collection, rows in append_rows.items():
        if not rows:
            continue
        count, offset = array_ends[collection]
        need(count > 0, 'Expected nonempty selected record array')
        splices.append({'offset': offset, 'before': b'',
                        'after': b',\n' + b',\n'.join(L.render_row(r) for r in rows),
                        'collection': collection, 'selector': {'append_paths': [r['new_path'] if collection == 'moves'
                                                       else r['path'] for r in rows]}})
    splices.sort(key=lambda x: x['offset'])
    pieces, inverse, cursor, delta = [], [], 0, 0
    for splice in splices:
        offset, before, after = splice['offset'], splice['before'], splice['after']
        need(offset >= cursor and old_map[offset:offset + len(before)] == before, 'Map splice overlap/preimage')
        pieces.extend((old_map[cursor:offset], after))
        inverse.append({'offset': offset + delta, 'before': after, 'after': before})
        cursor = offset + len(before)
        delta += len(after) - len(before)
    new_map = b''.join(pieces + [old_map[cursor:]])
    del pieces

    def expected_events():
        for event in events(old_map):
            if event[0] == 'row' and (event[1], event[2]) in replacements:
                yield event[:3] + (replacements[event[1], event[2]],)
            elif event[0] == 'end' and event[1] in append_rows:
                for index, row in enumerate(append_rows[event[1]], event[2]):
                    yield ('row', event[1], index, row)
                yield ('end', event[1], event[2] + len(append_rows[event[1]]))
            else:
                yield decoded(event)

    sentinel = object()
    compared = 0
    for expected, actual in itertools.zip_longest(expected_events(), (decoded(e) for e in events(new_map)), fillvalue=sentinel):
        need(expected == actual, 'Independent decoded full-map update mismatch')
        compared += 1
    cursor, old_cursor = 0, 0
    for splice in inverse:
        offset, before, after = splice['offset'], splice['before'], splice['after']
        need(new_map[offset:offset + len(before)] == before, 'Map inverse selected preimage')
        unchanged = new_map[cursor:offset]
        need(old_map[old_cursor:old_cursor + len(unchanged)] == unchanged, 'Map inverse unchanged segment')
        old_cursor += len(unchanged)
        need(old_map[old_cursor:old_cursor + len(after)] == after, 'Map inverse restored segment')
        old_cursor += len(after)
        cursor = offset + len(before)
    need(new_map[cursor:] == old_map[old_cursor:], 'Map inverse suffix')
    evidence = {'coordinate_unit': 'UTF8 bytes', 'map_before': L.ident(old_map), 'map_after': L.ident(new_map),
                'forward': [{**s, 'before': s['before'].decode(), 'after': s['after'].decode()} for s in splices],
                'inverse': [{**s, 'before': s['before'].decode(), 'after': s['after'].decode()} for s in inverse],
                'applied_operations': applied, 'already_identical_operations': reused,
                'all_other_map_bytes_preserved': True, 'full_inverse_exact': True,
                'decoded_update_matches_independent_expected_json': True,
                'decoded_comparison_method': 'Every top-level value and ordered record decoded and compared independently; no whole-map JSON copies.',
                'decoded_events_compared': compared}
    return new_map, evidence
