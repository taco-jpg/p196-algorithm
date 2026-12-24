"""Bind pending imports only after genuine accepted evidence is supplied.

This preparation utility performs byte/evidence checks only. It never starts
Lean, a checker, a network request, or a Git mutation. A failed prerequisite
does not produce executable final pins.
"""
import argparse
from pathlib import Path
import copy
import hashlib
import json
import re
import zipfile


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(test, message):
    if not test:
        raise ValueError(message)


def parse_axioms(text):
    pattern = re.compile(r"'([^']+)'\s+(?:depends on axioms:\s*\[([^]]*)\]|"
                         r"does not depend on any axioms)")
    require(not pattern.sub('', text).strip(), 'complete genuine axiom output')
    rows = {}
    for match in pattern.finditer(text):
        require(match[1] not in rows, 'unique axiom endpoint')
        rows[match[1]] = [x.strip() for x in (match[2] or '').split(',') if x.strip()]
    return rows


def main():
    cli = argparse.ArgumentParser()
    cli.add_argument('--gate', required=True)
    cli.add_argument('--intake', required=True,
                     help='Owner-provided genuine artifact/run pin JSON plus local archive_path')
    cli.add_argument('--receipt', required=True)
    args = cli.parse_args()
    gate = Path(args.gate).resolve()
    require(not (gate / 'pins.json').exists(), 'do not overwrite finalized pins')
    p = json.loads((gate / 'pins.pending.json').read_text())
    require(p['preparation_hold'] is True and p['dependency_acceptance_complete'] is False,
            'original inactive preparation state')
    intake = json.loads(Path(args.intake).read_text())
    archive = Path(intake['archive_path']).resolve()
    pin = copy.deepcopy(intake['artifact_pin'])
    raw_zip = archive.read_bytes()
    require(sha(raw_zip) == pin['zip_sha256'], 'actual prerequisite archive digest')
    require(pin['expected_conclusion'] == 'success', 'completed successful remaining-two run')
    pending = {x['module']: x for x in p['pending_research_dependencies']}
    require(set(pending) == {'P196Research13.BTenthGrowthPrefixActual',
                            'P196Research13.BDeltaOneTenthNongrowth'},
            'only the exact two unresolved imports')
    additions = []
    sources_to_copy = []
    with zipfile.ZipFile(archive) as z:
        names = [x.filename for x in z.infolist() if not x.is_dir()]
        require(len(names) == len(set(names)), 'unique original evidence members')
        report_raw = z.read('receipt.json')
        oldpins_raw = z.read('pins.json')
        runner_raw = z.read('frozen_packet/runner.py')
        require(sha(report_raw) == pin['receipt_sha256'] and
                sha(oldpins_raw) == pin['pins_sha256'] and
                sha(runner_raw) == pin['runner_sha256'], 'original raw evidence identities')
        report, oldpins = json.loads(report_raw), json.loads(oldpins_raw)
        require(report['status'] == pin['aggregate_status'] and report['status'] != 'FAILED',
                'never relabel a failed prerequisite aggregate')
        require(str(report['workflow_run']) == str(pin['run_id']) and
                str(report['workflow_attempt']) == str(pin['run_attempt']) and
                report['workflow_commit'] == pin['source_commit'], 'original run/source/attempt')
        require(report['pins_sha256'] == sha(oldpins_raw) and
                report['runner_sha256'] == sha(runner_raw), 'executed original controller')
        require(oldpins['runtime'] == p['runtime'] and oldpins['dependencies'] == p['dependencies'],
                'unchanged accepted old imports/runtime')
        states = {x['module']: x for x in report['modules']}
        targets = {x['module']: x for x in oldpins['modules']}
        steps = {x['label']: x for x in report['steps']}
        require(len(states) == len(report['modules']) and len(steps) == len(report['steps']),
                'unique original stage/module records')
        require(set(targets) == set(pending) == set(states), 'exact two genuine fresh modules')
        for index, target in enumerate(oldpins['modules']):
            module = target['module']
            state = states[module]
            source_path = 'frozen_packet/' + target['source_file']
            object_path = 'candidate_objects/' + module.replace('.', '/') + '.olean'
            source, obj = z.read(source_path), z.read(object_path)
            require(source == (gate / pending[module]['source_file']).read_bytes() and
                    sha(source) == pending[module]['source_sha256'] ==
                    target['source_sha256'] == state['source_sha256'],
                    'exact intended pending source; repair changes require review first')
            require(state['status'] == 'COMPILE_REPLAY_IMPORTED_AUDIT_PASSED' and
                    state['same_object'] is True and
                    all(state[k] == sha(obj) for k in ['object_sha256_before_replay',
                        'object_sha256_after_replay', 'object_sha256_after_audit']),
                    'three genuine stages accepted the same object')
            for phase in ['compile', 'replay', 'imported_audit']:
                label = str(index).zfill(2) + '_' + module + '_' + phase
                step, log = steps[label], z.read('logs/' + label + '.log')
                require(step['status'] == 'PASSED' and step['exit'] == 0 and
                        not step['wall_timeout'] and step['limits'] == p['resource_limits'] and
                        sha(log) == step['log_sha256'], 'actual passed native stage/log')
                command = step['command']
                if phase == 'replay':
                    require(len(command) == 2 and Path(command[0]).name == 'lean4checker'
                            and command[1] == module, 'sole explicit same-object checker target')
                elif phase == 'compile':
                    require(Path(command[0]).name == 'lean' and '-o' in command and
                            '-DwarningAsError=true' in command and
                            command[-1].endswith(module.replace('.', '/') + '.lean'),
                            'strict original source compilation')
                else:
                    require(Path(command[0]).name == 'lean' and '-o' not in command and
                            parse_axioms(log.decode()) == state['axioms'],
                            'genuine separate imported audit stdout')
            require(set(state['axioms']) == set(target['audited_endpoints']) and
                    all(set(xs) <= set(p['allowed_axioms']) for xs in state['axioms'].values()),
                    'exact public endpoints / standard axioms')
            destination = 'accepted_research_sources/' + module.replace('.', '/') + '.lean.txt'
            additions.append({'artifact_label': 'accepted_tenth_nongrowth', 'module': module,
                'module_status': state['status'], 'source_file': destination,
                'source_file_in_artifact': source_path, 'source_bytes': len(source),
                'source_sha256': sha(source), 'object_file_in_artifact': object_path,
                'object_bytes': len(obj), 'object_sha256': sha(obj),
                'audited_endpoints': target['audited_endpoints']})
            sources_to_copy.append((destination, source))
    require(len(additions) == 2, 'both pending modules accepted')
    p['accepted_research_artifacts']['accepted_tenth_nongrowth'] = pin
    p['accepted_research_modules'].extend(additions)
    require(len({x['module'] for x in p['accepted_research_modules']}) == 52,
            'exact fully accepted research closure')
    for relative, source in sources_to_copy:
        target = gate / relative
        require(not target.exists(), 'new accepted source location')
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(source)
    p.pop('pending_research_dependencies')
    p['dependency_acceptance_complete'] = True
    p['source_closure_derived'].update(accepted_research_known=52, research_pending=0,
                                     all_dependencies_currently_accepted=True)
    p['scope']['accepted_research_modules'] = 52
    p['prepared_files'] = {}
    include = ['runner.py', 'accepted_research.py', 'accepted_objects.py',
               'runtime_reuse.py', 'README.md']
    include += [r['source_file'] for r in p['accepted_research_modules']]
    include += [r[key] for r in p['modules'] for key in ['source_file', 'audit_file']]
    for relative in sorted(include):
        p['prepared_files'][relative] = sha((gate / relative).read_bytes())
    (gate / 'pins.json').write_text(json.dumps(p, indent=2) + '\n')
    result = {'status': 'GENUINE_PREREQUISITE_BINDING_COMPLETE_HELD_NO_NATIVE',
              'artifact': pin, 'newly_bound_modules': additions,
              'preparation_hold': True, 'native_processes': 0,
              'network_requests': 0, 'ref_mutations': 0,
              'pins_sha256': sha((gate / 'pins.json').read_bytes())}
    Path(args.receipt).write_text(json.dumps(result, indent=2) + '\n')
    print(result['status'])


if __name__ == '__main__':
    main()
