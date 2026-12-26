#!/usr/bin/env python3
"""Continue only the unfinished checker step on one already compiled, unaccepted object."""
from pathlib import Path
import hashlib, importlib.util, json, os, re, stat, sys

CONFIG = Path(__file__).with_name('inputs.json')
CONFIG_SHA = '81232071610b07c4f9fb418773aa218b39f1b815865c93dc44b8a56c40f3c1f8'
PINNED = {}
sha = lambda data: hashlib.sha256(data).hexdigest()

def canonical(path):
    p = Path(path)
    assert p.is_absolute() and os.path.normpath(str(p)) == str(p), str(p)
    assert all(not q.is_symlink() for q in (p, *p.parents)), str(p)
    return p

def pin(path, expected):
    p = canonical(path); before = p.lstat()
    assert stat.S_ISREG(before.st_mode), str(p)
    data = p.read_bytes(); after = p.stat()
    assert (before.st_ino, before.st_size, before.st_mtime_ns) == (after.st_ino, after.st_size, after.st_mtime_ns)
    assert sha(data) == expected, (str(p), sha(data), expected)
    PINNED[str(p)] = {'sha256':expected, 'bytes':len(data), 'mode':stat.S_IMODE(before.st_mode),
                     'inode':before.st_ino, 'mtime_ns':before.st_mtime_ns}
    return data

def js(path, expected):
    return json.loads(pin(path, expected))

def main():
    assert len(sys.argv) == 1, 'This fixed continuation accepts no arguments.'
    c = js(CONFIG, CONFIG_SHA)
    root = canonical(c['original_root']); out = canonical(c['output_root'])
    assert root.is_dir() and out.parent == root.parent and root != out
    assert root not in out.parents and out not in root.parents
    assert not os.path.lexists(out), 'A prior continuation attempt exists; do not repeat it.'
    out.mkdir()
    record = {'schema':'p196-separated-original-compile-replay-join/v1',
              'status':'PRECHECK_IN_PROGRESS', 'module':c['module'], 'passed':False,
              'original_receipt_unchanged':False, 'original_gate_completion_claim':False,
              'source_sha256':c['source_sha256'], 'olean_sha256':c['object_sha256'],
              'compiler_invocations':0, 'accepted_compilations':0, 'accepted_replays':0,
              'target_checker_invocations':0, 'steps':[],
              'original_checker_step_may_have_started':True,
              'original_checker_completion_record_available':False,
              'separate_imported_audit_claimed':False}
    b = None
    try:
        rec_raw = pin(c['original_receipt'], c['original_receipt_sha256'])
        rec = json.loads(rec_raw)
        assert rec['module'] == c['module'] and rec['passed'] is False and rec['source_unchanged'] is True
        assert rec['source'] == c['source'] and rec['source_snapshot'] == c['source_snapshot']
        assert rec['source_sha256'] == c['source_sha256'] and rec['olean_sha256'] == c['object_sha256']
        assert len(rec['steps']) == 1 and rec['steps'][0]['name'] == 'compile' and rec['steps'][0]['exit_code'] == 0
        assert rec['steps'][0]['log'] == c['compile_log'] and rec['steps'][0]['log_sha256'] == c['compile_log_sha256']
        assert rec['lean_sha256'] == c['lean_sha256'] and rec['checker_sha256'] == c['checker_sha256']
        source_bytes = pin(c['source'], c['source_sha256'])
        assert pin(c['source_snapshot'], c['source_sha256']) == source_bytes
        assert len(pin(c['object'], c['object_sha256'])) == c['object_bytes']
        compile_bytes = pin(c['compile_log'], c['compile_log_sha256'])
        assert pin(c['original_empty_replay_log'], c['original_empty_replay_log_sha256']) == b''
        verification = Path(c['original_receipt']).parent.parent
        assert not os.path.lexists(root/'original_result.json') and not os.path.lexists(verification/'latest.json')
        context = js(c['accepted_context'], c['accepted_context_sha256'])
        core = js(c['execution_core'], c['execution_core_sha256'])
        origins = js(c['execution_origins'], c['execution_origins_sha256'])
        review = js(c['execution_review'], c['execution_review_sha256'])
        current = js(c['current_core'], c['current_core_sha256'])
        assert core['accepted_count'] == len(core['pairs']) == c['execution_accepted_count'] == 573
        assert review['status'] == 'PASS_ORIGINAL_EVIDENCE_ONLY' and review['accepted_count'] == 573
        assert current['accepted_count'] == len(current['pairs']) == 575 and current['pairs'][:573] == core['pairs']
        assert all(r['module'] != c['module'] for r in current['pairs'])
        rows = {r['module']:r for r in core['pairs']}
        assert len(rows) == len(origins) == 573
        assert [{k:r[k] for k in ('module','source_sha256','object_sha256')} for r in origins] == [
            {k:r[k] for k in ('module','source_sha256','object_sha256')} for r in core['pairs']]
        closure = set()
        def visit(n):
            if not n.startswith('P196.') or n in closure:
                return
            r = rows[n]; closure.add(n)
            for dep in r['imports']:
                visit(dep)
        for n in re.findall(r'^import (\S+)', source_bytes.decode(), re.M):
            visit(n)
        assert len(closure) == c['closure_count'] == 243 and sorted(closure) == context['closure']
        assert context['count'] == 573 and context['accepted_core_sha256'] == c['execution_core_sha256']
        assert context['source_sha256'] == c['source_sha256'] and context['cpu_slot'] == c['cpu_slot'] == 8
        assert context['accepted_compilations'] == context['accepted_replays'] == 0
        assert context['audit_kind'] == 'ORIGINAL_IN_MODULE_AXIOM_AUDIT' and context['one_native_attempt_only'] is True
        for n in sorted(closure):
            for ext, key in [('.lean','source_sha256'),('.olean','object_sha256')]:
                p = root/(n.replace('.','/')+ext)
                pin(p, rows[n][key])
                assert not (p.stat().st_mode & 0o222), str(p)
        matches = re.findall(r"'([^']+)' depends on axioms: \[([^]]*)\]", compile_bytes.decode())
        assert len(matches) == 3 and len({n for n,_ in matches}) == 3
        axioms = {n:[x.strip() for x in a.split(',') if x.strip()] for n,a in matches}
        assert list(axioms) == c['endpoints'] and axioms == c['expected_axioms']
        assert all(set(a) <= {'propext','Classical.choice','Quot.sound'} for a in axioms.values())
        assert not re.findall(r"'([^']+)' does not depend on any axioms", compile_bytes.decode())
        for key in ['original_wrapper','source_peer','root_adoption']:
            pin(c[key], c[key+'_sha256'])
        pin(c['builder'], c['builder_sha256'])
        pin(Path(__file__), sha(Path(__file__).read_bytes()))
        runtime = js(c['runtime_binding'], c['runtime_binding_sha256'])
        pin(runtime['lean'], c['lean_sha256']); pin(runtime['checker'], c['checker_sha256'])
        assert runtime['lean_sha256'] == c['lean_sha256'] and runtime['checker_sha256'] == c['checker_sha256']
        assert rec['steps'][0]['command'] == [runtime['lean'],'-j1','-o',c['object'],c['source']]
        allowed = sorted(os.sched_getaffinity(0))
        assert c['cpu_slot'] in allowed and allowed[c['cpu_slot'] % len(allowed)] == c['cpu_slot']
        os.environ['P196_BUILD_CPU_SLOT'] = str(c['cpu_slot'])
        # The pinned builder has a top-level argv loop. Empty it before importing.
        sys.argv = ['replay_completion.py']
        spec = importlib.util.spec_from_file_location('p196_pinned_replay_logging', c['builder'])
        b = importlib.util.module_from_spec(spec); spec.loader.exec_module(b)
        b.ROOT = root; b.LEAN = Path(runtime['lean']); b.CHECKER = Path(runtime['checker'])
        b.ENV = dict(os.environ, LEAN_PATH=str(root), LEAN_SYSROOT=runtime['lean_sysroot'], LEAN_NUM_THREADS='1')
        # No call to build(): only its unchanged limits, logging and atomic receipt API.
        (out/'original_compile_receipt.json').write_bytes(rec_raw)
        (out/'original_compile.log').write_bytes(compile_bytes)
        (out/'original_incomplete_replay.log').write_bytes(b'')
        (out/'source.lean').write_bytes(source_bytes)
        (out/'original_context.json').write_bytes(Path(c['accepted_context']).read_bytes())
        before = dict(PINNED)
        b.atomic_json(out/'input_bindings.json', before)
        record.update({'status':'RUNNING_UNFINISHED_OFFICIAL_CHECKER',
            'started_utc':b.datetime.datetime.now(b.datetime.timezone.utc).isoformat(),
            'original_compile_authority':{'receipt':c['original_receipt'],'receipt_sha256':c['original_receipt_sha256'],
                'step':rec['steps'][0], 'source_snapshot':c['source_snapshot']},
            'actual_original_execution_context':context,
            'audit_origin':'EXACT_ORIGINAL_COMPILE_STDOUT_NO_NEW_AUDIT_INVOCATION',
            'axioms':axioms, 'axiom_audit_passed':True,
            'lean_sha256':c['lean_sha256'], 'checker_sha256':c['checker_sha256'],
            'builder_sha256':c['builder_sha256'], 'wrapper_sha256':sha(Path(__file__).read_bytes()),
            'config_sha256':CONFIG_SHA, 'cpu_slot':c['cpu_slot'],
            'target_checker_invocations':1})
        b.atomic_json(out/'receipt.json', record)
        command = [str(b.CHECKER), c['module']]
        log = out/'official_kernel_replay.log'
        started = b.time.monotonic()
        try:
            with log.open('w') as f:
                result = b.subprocess.run(command, cwd=b.ROOT, env=b.ENV,
                    stdout=f, stderr=b.subprocess.STDOUT, preexec_fn=b.limits, timeout=1200)
            code = result.returncode
        except b.subprocess.TimeoutExpired:
            code = 'WALL_TIMEOUT_1200'
        step = {'name':'official_kernel_replay','command':command,'exit_code':code,
                'seconds':b.time.monotonic()-started,
                'maxrss_kib':b.resource.getrusage(b.resource.RUSAGE_CHILDREN).ru_maxrss,
                'log':str(log),'log_sha256':b.sha(log)}
        record['steps'].append(step)
        record['status'] = 'CHECKER_FINISHED_INTEGRITY_PENDING'
        b.atomic_json(out/'receipt.json', record)
        print(json.dumps({'module':c['module'],**step}), flush=True)
        # Recheck the same complete original context; accepted dependencies are never replayed.
        for path, row in before.items():
            pin(path, row['sha256'])
            assert PINNED[path] == row, path
        assert not os.path.lexists(root/'original_result.json') and not os.path.lexists(verification/'latest.json')
        record['original_receipt_unchanged'] = True
        record['source_unchanged'] = True
        record['object_unchanged'] = True
        record['accepted_imports_unchanged'] = True
        if code:
            record['status'] = 'FAILED_UNFINISHED_REPLAY_NOT_ACCEPTED'
            b.atomic_json(out/'receipt.json', record)
            raise SystemExit(1)
        record['passed'] = True
        record['status'] = 'PASS_ORIGINAL_COMPILE_PLUS_CONTINUED_SAME_OBJECT_REPLAY'
        b.atomic_json(out/'receipt.json', record)
        joined = {'schema':'p196-original-compile-and-replay-continuation-authority/v1',
            'status':record['status'],'module':c['module'],
            'source_sha256':c['source_sha256'],'object_sha256':c['object_sha256'],
            'original_compile_receipt':c['original_receipt'],
            'original_compile_receipt_sha256':c['original_receipt_sha256'],
            'replay_receipt':str(out/'receipt.json'),'replay_receipt_sha256':b.sha(out/'receipt.json'),
            'original_compile_log_sha256':c['compile_log_sha256'],'axioms':axioms,
            'accepted_context':context,'separate_imported_audit_claimed':False,
            'original_gate_completion_claim':False,'accepted_core_updated':False,
            'compiler_invocations':0,'accepted_compilations':0,'accepted_replays':0,'p196_decided':False}
        b.atomic_json(out/'joined_result.json', joined)
        print(json.dumps(joined), flush=True)
    except BaseException as exc:
        record['failure'] = {'type':type(exc).__name__,'message':str(exc)}
        record['passed'] = False
        if record['status'] != 'FAILED_UNFINISHED_REPLAY_NOT_ACCEPTED':
            record['status'] = 'FAILED_OR_INTERRUPTED_NO_JOINED_ACCEPTANCE'
        if b is not None:
            b.atomic_json(out/'receipt.json', record)
        else:
            (out/'receipt.json').write_text(json.dumps(record,indent=2)+'\n')
        raise

if __name__ == '__main__':
    main()
