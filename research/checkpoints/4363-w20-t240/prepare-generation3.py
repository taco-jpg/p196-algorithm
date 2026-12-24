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
    assert digest(HERE/'recover-generation3.py')=='443dc490a9c7f57c6bb017e13147cd71572e51ff842e52240b1e5880ed34a31d'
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
    source=HERE/'receipts/cloud51554029790'
    saved=json.loads((source/'state.json').read_text())
    assert saved['status']=='PAUSED_WALL_BUDGET'
    assert saved['source_commit']=='7a7360effde764cd53a763310981a87b307576d0'
    assert saved['augmented_clauses']==1771009 and saved['sat_variables']==306606
    prior=json.loads((source/'receipts/generation2-rup-recovery.json').read_text())
    assert prior['status']=='RUP_PREFIX_VALIDATED' and prior['additions']==312586
    assert prior['source_sha256']=='4342eac9d907b43e087997eab6a766ed3820cbe42fc637862aba636dfa2b53ef'
    transport=json.loads((source/'transport.json').read_text())
    specs=[
        ('base','recovered-base.cnf.gz',
         'aaad095b5cfc69b7fd2fe74c601a1bfc1b4c8ee18a67c399bae9022adc860616',
         'f19e4d38f7c1174b31cbb8e1adf0c4b6e310e952910e85adb330cb9a6af92bfe',
         23531442,114315851,1771010),
        ('proof','recovered-proof-final.drup.gz',
         '732aa96db7c23bd91677ad22799c0a5e9cbd65629ab5363f11373193163e4c05',
         'cd5693b7036cc9afe8bc6c9b16dd603ec551d831b84508f6fef48a3a0dd183b5',
         503909093,1904119079,9392773)]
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
    receipt={'status':'EXACT_GENERATION3_INPUT_RESTORED','restored':restored,
        'source_sha256':digest(__file__),'source_commit':os.environ['GITHUB_SHA'],
        'input_commit':'bf19ab69c8a73463b94289b2e70c0fe5f292a5ca',
        'input_state_sha256':digest(source/'state.json'),
        'input_transport_sha256':digest(source/'transport.json'),
        'prior_rup_receipt_sha256':digest(source/'receipts/generation2-rup-recovery.json'),
        'original_inputs':expected,'new_prefix_status':'PENDING_RUP_REPLAY',
        'storage_free_before':storage_before,'storage_free_after':shutil.disk_usage(HERE).free,
        'new_cuts':False}
    (HERE/'cloud-preparation.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()
