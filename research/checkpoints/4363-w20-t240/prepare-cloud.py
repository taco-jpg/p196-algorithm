"""Restore the exact retained query and generation1 recovery inputs in CI."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
def digest(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        while b:=f.read(1048576):h.update(b)
    return h.hexdigest()
def main():
    assert os.environ.get('GITHUB_ACTIONS')=='true','Cloud preparation only.'
    assert digest(HERE/'recover-generation1.py')=='20875899fd6bc2874b1bc44f7a1ed19fea0b5df2e24ec8bf676798d99fa4e7e9'
    archive=HERE/'receipts/cdcl-input52425.zip'
    assert digest(archive)=='f4d92dd9ed906bb01b78034dbcce610d0cbd3cb67893d6aba0cc5db97c499777'
    prefix='research/checkpoints/4363-w20-t240/'
    with zipfile.ZipFile(archive) as z:
        m=json.loads(z.read(prefix+'CDCL_INPUT_MANIFEST.json'))
        expected={prefix+n:h for n,h in m['files'].items()}
        expected[m['fixture']['path']]=m['fixture']['sha256']
        assert set(z.namelist())==set(expected)|{prefix+'CDCL_INPUT_MANIFEST.json'}
        for name in z.namelist():
            rel=PurePosixPath(name);assert not rel.is_absolute() and '..' not in rel.parts
            b=z.read(name)
            if name in expected:assert hashlib.sha256(b).hexdigest()==expected[name]
            target=ROOT/name
            assert target.resolve().is_relative_to(ROOT.resolve())
            if target.exists():assert target.read_bytes()==b,'Refusing to replace changed source: '+name
            else:target.parent.mkdir(parents=True,exist_ok=True);target.write_bytes(b)
    subprocess.run([sys.executable,str(HERE/'receipts/restore-learning.py')],check=True)
    proof=HERE/'receipts/generation1-batch2.drup.gz'
    assert digest(proof)=='5ec3120c6bf1de872f178e3ce1f107a8e5137a57c065e65521e469a9722af93a'
    shutil.copyfile(proof,HERE/'recovered-proof-batch00002.drup.gz')
    runner=HERE/'run-recovered.py'
    assert digest(runner)=='104cad2fa53d7b6297c201d9c076e66d8cbe192b2e659f0d8d1439e9fc9ceb7d'
    spec=importlib.util.spec_from_file_location('reviewed_recovery_runner',runner)
    mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
    recovery=json.loads((HERE/'rup-recovery.json').read_text())
    encoding=json.loads((HERE/'encoding-receipt.json').read_text())
    assert recovery['status']=='RUP_PREFIX_VALIDATED'
    assert digest(HERE/'recovered-rup-additions.cnf')==recovery['additions_sha256']
    base,rawhash,count,size,gziphash=mod.compose_base(recovery,encoding)
    assert rawhash=='55ea60145d6069fd72cc0e16a3c755b6b9a8093a595afc98caa69d309a9609a1'
    assert count==1427627 and size==54787285
    receipt={'status':'EXACT_GENERATION1_BASE_RESTORED','base_raw_sha256':rawhash,
        'base_gzip_sha256':gziphash,'base_clauses':count,'base_raw_bytes':size,
        'source_sha256':digest(__file__),'source_commit':os.environ['GITHUB_SHA'],
        'old_learning_sha256':recovery['additions_sha256'],'original_inputs':expected,
        'new_prefix_status':'PENDING_RUP_REPLAY','new_cuts':False}
    (HERE/'cloud-preparation.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()
