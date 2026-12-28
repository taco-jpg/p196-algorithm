"""SOURCE_ONLY_UNEXECUTED: endpoint-report separation for a future odd79 gate.

This file is not installed in any active controller. It delegates the original
axiom parser, bounded executor, hashes, timestamps and receipt writer to the
unchanged 3207a138 utility. The retained run_targets action body is derived by
five exact edits recorded in utility_run_targets_derivation.json.

The caller must authenticate this adapter, the unchanged utility, the selected
complete export map and its exact target bindings through current program pins
before invoking these APIs. This module performs no admission, acquisition,
restoration, scheduling, theorem selection or acceptance on its own.
"""
from pathlib import Path


def need(ok, label):
    if not ok:
        raise ValueError(label)


def endpoint_sets(binding):
    """Validate explicit names; no fallback silently equates the two sets."""
    full = binding["endpoints"]
    inline = binding["source_inline_axiom_names"]
    definitions = binding["definition_endpoints"]
    for names, label in ((full, "theorem exports"), (inline, "source inline names"),
                         (definitions, "definition signatures")):
        need(type(names) is list and all(type(n) is str and n and "." in n for n in names),
             "explicit fully qualified " + label)
        need(len(names) == len(set(names)), "unique " + label)
    need(bool(full) and bool(inline), "this prototype covers theorem-bearing source reporters")
    need(set(inline) <= set(full), "every source inline report is a complete theorem export")
    need(not set(definitions) & set(full), "definition signatures receive no theorem coverage credit")
    return list(full), list(inline)


def validate_selected_binding(binding, selected):
    """Called only with a separately authenticated exact export-map entry."""
    full, inline = endpoint_sets(binding)
    need(full == selected["theorem_exports"], "complete selected theorem exports")
    need(inline == selected["source_inline_axiom_names"], "exact original inline names")
    need(binding["definition_endpoints"] == selected["definition_signatures"],
         "exact separate definition signatures")
    need(binding["source_sha256"] == selected["source"]["sha256"],
         "unchanged selected mathematical source")
    need(binding["audit_sha256"] == selected["audit"]["sha256"],
         "complete selected full-type audit")
    need(selected["definition_theorem_credit"] == 0, "zero definition theorem credit")


def project_axioms(complete, names):
    """Preserve the existing parser's exact per-name axiom lists."""
    need(all(name in complete for name in names), "complete map contains every inline theorem")
    return {name: complete[name] for name in names}


def validate_axiom_reports(utility, binding, target, strict_text, imported_text, full_text):
    """Pure acceptance check; it never executes or parses official replay."""
    full, inline = endpoint_sets(binding)
    need(target["endpoints"] == full, "target retains complete theorem exports")
    need(target["source_inline_axiom_names"] == inline, "target retains exact inline coverage")
    strict = utility.audit_axioms(strict_text, inline)
    imported = utility.audit_axioms(imported_text, full)
    typed = utility.audit_axioms(full_text, full)
    need(strict == target["build_axioms"], "saved strict inline map")
    need(imported == target["axioms"] == typed, "complete imported and full-type maps agree")
    need(strict == project_axioms(imported, inline), "strict map equals complete-map restriction")
    return typed


def run_targets(utility, c, out, payload, compiler, checker, env, receipt, record, generated, check_inputs, execute=None):
    if execute is None:
        execute = utility.run
    sha, utc, atomic, audit_axioms = utility.sha, utility.utc, utility.atomic, utility.audit_axioms
    completed = []
    for index, name in enumerate(c['target_order']):
        check_inputs()
        assert completed == c['target_order'][:index]
        assert all(record['targets'][previous]['status'] == 'passed' for previous in completed)
        binding = c['targets'][name]
        full, inline = endpoint_sets(binding)
        assert all(dep in c['modules'] or dep in completed for dep in binding['imports'] if dep.startswith('P196.'))
        source, obj = payload / binding['source'], payload / binding['object']; obj.parent.mkdir(parents=True, exist_ok=True)
        target_receipt = out / ('target-' + str(index) + '.json')
        target = {'status': 'building', 'stage': 'strict_compile', 'module': name,
                  'source': str(source), 'source_sha256': binding['source_sha256'], 'object': str(obj),
                  'endpoints': binding['endpoints'], 'source_inline_axiom_names': list(inline),
                  'completed_predecessors': list(completed),
                  'predecessor_objects': {previous: generated[previous] for previous in completed}, 'started_utc': utc()}
        record['targets'][name] = target
        def save():
            atomic(target_receipt, target); atomic(receipt, record)
        save()
        try:
            action = execute('strict-build-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', '-o', str(obj), str(source)], out, env, payload / 'sources')
            record['actions'].append(action); target['build'] = action
            if obj.exists(): target['object_sha256'] = sha(obj)
            save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Strict compilation failed', name)
            assert obj.is_file() and obj.stat().st_size > 0
            generated[name] = sha(obj); obj.chmod(0o444); target['object_sha256'] = generated[name]
            target['build_axioms'] = audit_axioms(Path(action['log']).read_text(), inline)
            target.update(status='strict_build_pass_replay_pending', stage='official_same_object_replay')
            check_inputs(); save()
            action = execute('official-same-object-replay-' + str(index), [str(checker), name], out, env, payload / 'sources')
            record['actions'].append(action); target['replay'] = action
            target['object_unchanged_after_replay'] = sha(obj) == generated[name]; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Official replay failed', name)
            check_inputs()
            target.update(status='strict_build_and_replay_pass_audit_pending', stage='imported_endpoint_audit')
            audit = out / ('AuditTarget' + str(index) + '.lean')
            audit.write_text('import ' + name + '\n' + ''.join('#print axioms ' + e + '\n' for e in binding['endpoints']))
            target['audit_source_sha256'] = sha(audit); save()
            action = execute('audit-imported-endpoints-' + str(index), [str(compiler), '-j1', '-DwarningAsError=true', str(audit)], out, env, payload / 'sources')
            record['actions'].append(action); target['endpoint_audit'] = action; save()
            assert action['status'] == 'passed' and action['exit_code'] == 0, ('Endpoint audit failed', name)
            target['axioms'] = audit_axioms(Path(action['log']).read_text(), binding['endpoints'])
            assert project_axioms(target['axioms'], inline) == target['build_axioms'] and sha(audit) == target['audit_source_sha256']
            check_inputs()
            target.update(status='passed', stage='complete', source_unchanged=True, object_unchanged=True,
                          strict_object_and_replayed_object_identical=True, completed_utc=utc())
            completed.append(name); record['completed_targets'] = list(completed)
        except BaseException as error:
            target.update(status='failed', error=repr(error), completed_utc=utc())
            record['blocked_targets'] = c['target_order'][index + 1:]
            raise
        finally: save()
