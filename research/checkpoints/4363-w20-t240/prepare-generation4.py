"""Restore the exact retained query and completed cloud prefix in CI."""
from pathlib import Path, PurePosixPath
import gzip, hashlib, importlib.util, json, os, shutil, subprocess, sys, zipfile
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[2]
def digest(p):
    h=hashlib.sha256()
    with Path(p).open('rb') as f:
        while b:=f.read(1048576):h.update(b)
    return h.hexdigest()
def main():
    assert os.environ.get('GITHUB_ACTIONS')=='true','Cloud preparation only.'
    storage_before=shutil.disk_usage(HERE).free
    assert digest(HERE/'recover-generation4.py')=='5dec8d63c4ef7f7979ffc1163cd539bff2663088d0c1164b28663bc6dc376515'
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
    source=HERE/'receipts/cloud51567716016'
    saved=json.loads((source/'state.json').read_text())
    assert saved['status']=='PAUSED_PROOF_GUARD'
    assert saved['source_commit']=='fa3d56f590df2f90078dd4e1c35c735a30186c4e'
    assert saved['augmented_clauses']==6839555 and saved['sat_variables']==306606
    prior=json.loads((source/'receipts/generation3-rup-recovery.json').read_text())
    assert prior['status']=='RUP_PREFIX_VALIDATED' and prior['additions']==5067306
    assert prior['source_sha256']=='443dc490a9c7f57c6bb017e13147cd71572e51ff842e52240b1e5880ed34a31d'
    assert saved['native_process_state']=='ENDING_AFTER_SAVED_CHECKPOINT'
    assert saved['necessary_basis']['payload_sha256']=='79dae1c8c995cccbfb1a27b18471dc7f25268f27d9575816037560d0550891ef'
    assert digest(source/'receipts/generation3-rup-recovery.json')=='36d60779d4a039bbf9f7a21666d2daa160305c8b601619a62d74c64092f142cc'
    transport=json.loads((source/'transport.json').read_text())
    specs=[
        ('base','recovered-base.cnf.gz',
         '7904c98f9f2ef28807761aeb96e724e832db00e0ee01f05d03a60cb5113a4039',
         '163a1cb51855b5fe02dd7426e98cfa9107737f83a77b1959518549daec022afb',
         221528108,1096918276,6839556),
        ('proof','recovered-proof-final.drup.gz',
         '7a5fe0caef2ed70a9ae2be8110458f745565b331318f634f89f8086f7cfa1887',
         '8e6ac83f149f2a5c1733d5f0863e7b1df024f0f1a4de0be3b6a08218b57373da',
         570003888,2174108523,7465780)]
    restored=[]
    for label,name,gzip_hash,raw_hash,gzip_bytes,raw_bytes,line_count in specs:
        meta=transport[label]
        assert meta['bytes']==gzip_bytes and meta['sha256']==gzip_hash
        assert len(meta['parts'])==(gzip_bytes+2999999)//3000000
        target=HERE/name
        assert not target.exists(),'Refusing to overwrite restored input.'
        total=0;h=hashlib.sha256()
        with target.open('xb') as out:
            for i,part in enumerate(meta['parts']):
                assert part['path']==f'{label}/{label}.part{i:05d}' and part['offset']==total
                p=source/part['path'];assert p.stat().st_size==part['bytes']
                ph=hashlib.sha256();n=0
                with p.open('rb') as inp:
                    while data:=inp.read(1048576):
                        out.write(data);h.update(data);ph.update(data);n+=len(data)
                assert n==part['bytes'] and ph.hexdigest()==part['sha256']
                total+=n
        assert total==gzip_bytes and h.hexdigest()==gzip_hash
        h=hashlib.sha256();total=lines=0
        with gzip.open(target,'rb') as inp:
            while data:=inp.read(1048576):
                h.update(data);total+=len(data);lines+=data.count(b'\n')
        assert total==raw_bytes and lines==line_count and h.hexdigest()==raw_hash
        restored.append({'label':label,'gzip_sha256':gzip_hash,'raw_sha256':raw_hash,
            'gzip_bytes':gzip_bytes,'raw_bytes':raw_bytes,'lines':lines})
    assert digest(HERE/'run-recovered.py')=='104cad2fa53d7b6297c201d9c076e66d8cbe192b2e659f0d8d1439e9fc9ceb7d'
    # Verify the small necessary-payload composition without loading any solver.
    basis=json.loads((HERE/'generation4-necessary-binding.json').read_text())
    assert [c['local_payload'] for c in basis['components']]==['fifth-increment-extra.cnf','outer49-prefix-extra.cnf']
    bodies=[]
    for component in basis['components']:
        path=HERE/component['local_payload']
        assert digest(path)==component['payload_sha256'] and path.stat().st_size==component['payload_bytes']
        lines=path.read_text().splitlines(keepends=True)
        assert lines and all(line.endswith('\n') for line in lines)
        headers=[line for line in lines if line.startswith('p ')]
        assert headers==[f"p cnf 306606 {component['clauses']}\n"]
        clauses=[line for line in lines if not line.startswith(('c','p'))]
        assert len(clauses)==component['clauses']
        bodies.extend(clauses)
    payload=HERE/'generation4-necessary-extra.cnf'
    assert payload.read_text()=="c INACTIVE generation4; accepted Fifth360 and Outer49 prefixes; old Fourth1240 remains in prior base\np cnf 306606 363\n"+''.join(bodies)
    assert digest(payload)==basis['payload_sha256'] and len(bodies)==363
    receipt={'status':'EXACT_GENERATION4_INPUT_RESTORED','restored':restored,
        'source_sha256':digest(__file__),'source_commit':os.environ['GITHUB_SHA'],
        'input_commit':'332ab0c357c683cb2cd480a22edbf884f54d33d5',
        'input_state_sha256':digest(source/'state.json'),
        'input_transport_sha256':digest(source/'transport.json'),
        'prior_rup_receipt_sha256':digest(source/'receipts/generation3-rup-recovery.json'),
        'necessary_payload_sha256':digest(payload),'necessary_payload_status':'INACTIVE_PENDING_RUP_AND_WORKER',
        'original_inputs':expected,'new_prefix_status':'PENDING_RUP_REPLAY',
        'storage_free_before':storage_before,'storage_free_after':shutil.disk_usage(HERE).free,
        'new_cuts':False}
    (HERE/'cloud-preparation.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()
