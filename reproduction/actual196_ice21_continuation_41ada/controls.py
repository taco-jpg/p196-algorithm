"""Packaging/source regression controls; no SAT or Lean invocation."""
from pathlib import Path
import ast, base64, copy, datetime, gzip, json, re, subprocess, sys, tempfile
import yaml
import materialize as m
PACKAGE=Path(__file__).resolve().parent
ROOT=PACKAGE.parents[1]
def reject(fn):
    try: fn()
    except (ValueError,EOFError,OSError): return
    raise AssertionError('Malformed fixture accepted')

def main():
    manifest=json.loads((PACKAGE/'manifest.json').read_text()); checks=[]
    sources={r['path']:r['sha256'] for r in manifest['files']}
    for row in manifest['files']:
        assert m.payload_bytes(PACKAGE,row)==(ROOT/row['path']).read_bytes()
        if row['path'].endswith('.py'): ast.parse(m.payload_bytes(PACKAGE,row))
    checks.append('all54 decoded files equal originals; Python payload syntax passes')
    for name in ['materialize.py','preflight.py','controls.py']: ast.parse((PACKAGE/name).read_text())
    receipt=json.loads((ROOT/'research/verification/P196_FoldedDFAMonitor_FinitePrefixCertificate_Core/attempt_0001/receipt.json').read_text())
    for row in receipt['after_dependency_closure'].values():
        for kind in ['source','olean']:
            assert sources[str(Path(row[kind+'_path']).relative_to(ROOT))]==row[kind+'_sha256']
    for step in receipt['steps']:
        for channel in ['stdout','stderr']:
            if step.get(channel+'_path'):
                assert sources[str(Path(step[channel+'_path']).relative_to(ROOT))]==step[channel+'_sha256']
    checks.append('all original absolute dependency and log gates are covered exactly')
    workflow=yaml.load((PACKAGE/'workflow.yml').read_text(),Loader=yaml.BaseLoader)
    assert set(workflow['on'])=={'push'}
    assert workflow['on']['push']['branches']==['research/41ada-actual196-ice21-continuation']
    assert workflow['permissions']=={'contents':'read'}
    assert workflow['concurrency']['cancel-in-progress']=='false'
    job=workflow['jobs']['construct']
    assert job['if']=='github.run_attempt == 1'
    assert job['runs-on']=='ubuntu-24.04' and job['timeout-minutes']=='45'
    native=[]
    for step in job['steps']:
        if 'uses' in step:
            assert re.fullmatch(r'actions/[a-z-]+@[0-9a-f]{40}',step['uses'])
        if 'run' in step:
            shell=re.sub(r'\$\{\{.*?\}\}','123',step['run'])
            result=subprocess.run(['bash','-n'],input=shell,text=True,capture_output=True)
            assert result.returncode==0,result.stderr
            if 'run_warm_ice_monitor_continuation.py' in shell: native.append(shell)
    assert len(native)==1
    for literal in ['--states 21','--memory-mib 2048','--total-seconds 1800',
                    '--solve-seconds 600','--storage-reserve-mib 32',
                    '2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8',
                    'e6534f4f8e7cbb8b4a21f02caabc968f85820f052dddcacfb4823a6671219aaf']:
        assert literal in native[0]
    upload=job['steps'][-1]
    assert upload['if']=='always()' and '/dfa196_search/runs/' in upload['with']['path']
    checks.append('workflow pins, one-attempt guard, shell syntax, resource limits and always-upload gate pass')

    with tempfile.TemporaryDirectory(prefix='p196_ice20_package_controls_',dir='/dev/shm') as folder:
        test=Path(folder); (test/'payload').mkdir(); target=test/'destination'; target.mkdir()
        raw=b'exact binary fixture\x00\x01\xff\n'
        compressed=gzip.compress(raw,mtime=0)
        encoded=base64.b64encode(compressed)+b'\n'
        payload=test/'payload/0000.b64'; payload.write_bytes(encoded)
        row=dict(path='nested/fixture.bin',payload='payload/0000.b64',
                 payload_bytes=len(encoded),payload_sha256=m.sha(encoded),
                 bytes=len(raw),sha256=m.sha(raw))
        assert m.payload_bytes(test,row)==raw
        for path in ['../escape','/absolute','.','nested/../escape','nested//alias']:
            altered=dict(row,path=path); reject(lambda:m.payload_bytes(test,altered))
        reject(lambda:m.payload_bytes(test,dict(row,payload='../0000.b64')))
        reject(lambda:m.payload_bytes(test,dict(row,payload_sha256='0'*64)))
        reject(lambda:m.payload_bytes(test,dict(row,sha256='0'*64)))
        truncated=base64.b64encode(compressed[:-5])+b'\n'; payload.write_bytes(truncated)
        altered=dict(row,payload_bytes=len(truncated),payload_sha256=m.sha(truncated))
        reject(lambda:m.payload_bytes(test,altered)); payload.write_bytes(encoded)
        fixture=dict(schema='p196-actions-text-reproduction-v1',
                     required_workspace_root=str(target),files=[row])
        manifest_path=test/'manifest.json'; manifest_path.write_text(json.dumps(fixture))
        command=[sys.executable,str(PACKAGE/'materialize.py'),'--manifest',str(manifest_path),
                 '--root',str(target),'--materialize']
        result=subprocess.run(command,text=True,capture_output=True)
        assert result.returncode==0,result.stderr
        assert (target/row['path']).read_bytes()==raw
        result=subprocess.run(command,text=True,capture_output=True)
        assert result.returncode!=0 and (target/row['path']).read_bytes()==raw
        duplicate_target=test/'duplicate'; duplicate_target.mkdir()
        fixture.update(required_workspace_root=str(duplicate_target),files=[row,row])
        manifest_path.write_text(json.dumps(fixture))
        command[-2]=str(duplicate_target)
        result=subprocess.run(command,text=True,capture_output=True)
        assert result.returncode!=0 and not any(duplicate_target.iterdir())
    checks.append('tiny binary fixture restores exactly; malformed paths, hashes, gzip, duplicate rows and overwrite are rejected')

    for row in manifest['files']:
        assert m.sha((ROOT/row['path']).read_bytes())==row['sha256']
    assert not any(name.startswith(('pysat','pysolvers','z3')) for name in sys.modules)
    preflight=json.loads((PACKAGE/'local_preflight.json').read_text())
    assert preflight['status']=='PASS_EXACT_PORTABILITY_PREFLIGHT'
    assert not preflight['solver_started'] and not preflight['lean_started']
    checks.append('all original source bytes unchanged; existing source/proof preflight passes without a solver import')
    receipt=dict(schema='p196-actions-portability-controls-v1',status='PASS',
        created_utc=datetime.datetime.now(datetime.timezone.utc).isoformat(),
        manifest_sha256=m.sha((PACKAGE/'manifest.json').read_bytes()),checks=checks,
        original_sources_unchanged=True,learner_or_solver_imported=False,
        native_query_started=False,lean_started=False,remote_write=False,
        local_preflight_sha256=m.sha((PACKAGE/'local_preflight.json').read_bytes()),
        helper_hashes={name:m.sha((PACKAGE/name).read_bytes()) for name in
            ['materialize.py','preflight.py','controls.py','workflow.yml','requirements.txt']})
    output=PACKAGE/'package_controls.json'
    with output.open('x') as handle: json.dump(receipt,handle,indent=2);handle.write('\n')
    print(json.dumps(dict(status='PASS',receipt=str(output),sha256=m.sha(output.read_bytes()),checks=len(checks))))

if __name__=='__main__': main()
