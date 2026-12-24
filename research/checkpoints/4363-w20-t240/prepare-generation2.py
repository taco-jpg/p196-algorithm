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
    assert digest(HERE/'recover-generation2.py')=='4342eac9d907b43e087997eab6a766ed3820cbe42fc637862aba636dfa2b53ef'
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
    source=HERE/'receipts/cloud51549716597'
    saved=json.loads((source/'state.json').read_text())
    assert saved['status']=='PAUSED_PROOF_GUARD'
    assert saved['source_commit']=='29034476807c68d7699835ee21c685b4904edb27'
    assert saved['augmented_clauses']==1458423 and saved['sat_variables']==306606
    prior=json.loads((source/'receipts/generation1-rup-recovery.json').read_text())
    assert prior['status']=='RUP_PREFIX_VALIDATED' and prior['additions']==30796
    assert prior['source_sha256']=='20875899fd6bc2874b1bc44f7a1ed19fea0b5df2e24ec8bf676798d99fa4e7e9'
    transport=json.loads((source/'transport.json').read_text())
    specs=[
        ('base','recovered-base.cnf.gz',
         '141b9a4ca4fd1ca2968237df6dab00050ac7547fdcca3e0dac700c376da283ad',
         '1fce08764696e837ff232fecd7dfd9b40f2c9d6cccf326a226da0b6ecd505a35',
         12049264,59659810,1458424),
        ('proof','recovered-proof-batch00004.drup.gz',
         '97d9b7ea86c809c15dd5f8156bd05da7b2d28e845e0daf9253be9614a29d5cc1',
         '93800af705bc839cd1c8763312a8241ae6ce8be615e69937dc8a916ac1d87f95',
         28533559,108040797,611864)]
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
    receipt={'status':'EXACT_GENERATION2_INPUT_RESTORED','restored':restored,
        'source_sha256':digest(__file__),'source_commit':os.environ['GITHUB_SHA'],
        'input_commit':'6ed3f1b6a586e9608ae83df4ed0b19fc6d1bb5c5',
        'input_state_sha256':digest(source/'state.json'),
        'input_transport_sha256':digest(source/'transport.json'),
        'prior_rup_receipt_sha256':digest(source/'receipts/generation1-rup-recovery.json'),
        'original_inputs':expected,'new_prefix_status':'PENDING_RUP_REPLAY',
        'storage_free_before':storage_before,'storage_free_after':shutil.disk_usage(HERE).free,
        'new_cuts':False}
    (HERE/'cloud-preparation.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(json.dumps(receipt))
if __name__=='__main__':main()
