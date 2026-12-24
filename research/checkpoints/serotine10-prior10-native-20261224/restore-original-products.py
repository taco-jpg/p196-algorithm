#!/usr/bin/env python3
"""Restore original accepted products from immutable archives, without native work."""
from pathlib import Path, PurePosixPath
import hashlib,io,json,os,subprocess,zipfile
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-prior10-native-20261224'
out=Path(os.environ['RUNNER_TEMP'])/'r10-prior10-reuse'
out.mkdir(parents=True,exist_ok=True)
sha=lambda b:hashlib.sha256(b).hexdigest()
carrier='086c8d23e7f50b3c56b9db10c253b7dd2f2ce171'
prefix='research/checkpoints/serotine10-000-adjacent-20261224/integration/ci51664889811/'
if subprocess.run(['git','cat-file','-e',carrier+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
    subprocess.run(['git','fetch','--no-tags','--depth=1','origin',carrier],check=True)
parts=[('original-ci-artifact.zip.part01',8388606,'536988a34faad716b1a2831de5a3b99f48c616fb7d3c555e8f1e83ebc8b3c7c0'),
       ('original-ci-artifact.zip.part02',8388606,'f4b6c7b4044df28fdf6154c10a2b0b560289487ee277c32effa8f92b722fbc68'),
       ('original-ci-artifact.zip.part03',157716,'8c997367d5270b4cf2735bb6cc6087f25e1c46b557162704a2ea455c47e7c796')]
chunks=[]
for name,size,digest in parts:
    content=subprocess.check_output(['git','show',carrier+':'+prefix+name])
    assert len(content)==size and sha(content)==digest,name
    chunks.append(content)
original=b''.join(chunks)
assert len(original)==16934928 and sha(original)=='71bc545db30357e6a892e85c7519cd8f5c391cd5fa0a7d93d0cdc58822c214ab'
products={};sources={};archives=[]
def inspect_archive(data,label):
    archives.append({'label':label,'bytes':len(data),'sha256':sha(data)})
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        assert z.testzip() is None,label
        for item in z.infolist():
            if item.is_dir():continue
            name=item.filename;content=z.read(item)
            if name.endswith('.zip'):
                inspect_archive(content,label+'::'+name)
                continue
            if name.startswith('lean/'):
                relative=name
            elif '/lean/' in name:
                relative='lean/'+name.split('/lean/',1)[1]
            else:continue
            assert '..' not in PurePosixPath(relative).parts
            if relative.startswith('lean/.lake/build/'):
                if relative in products:assert products[relative]==content,relative
                products[relative]=content
            elif relative.startswith('lean/P196/') and relative.endswith('.lean'):
                assert (root/relative).read_bytes()==content,(label,relative,'original source differs')
                sources[relative]=sha(content)
inspect_archive(original,'original51664889811')
cpath=root/'research/checkpoints/serotine10-000-adjacent-20261224/integration/ci51667212150/existing-c-companions.zip'
c=cpath.read_bytes()
assert len(c)==120616 and sha(c)=='c6f827968822c457bdc979bc7bf0a9342dff64364ec0b9813a4c9a53226b12a4'
inspect_archive(c,'original51667212150-C-only')
restored={}
for relative,content in sorted(products.items()):
    target=root/relative;target.parent.mkdir(parents=True,exist_ok=True)
    if target.exists():assert target.read_bytes()==content,relative
    else:target.write_bytes(content)
    restored[relative]={'bytes':len(content),'sha256':sha(content)}
ledger=(packet/'original-kernel-replay-ok.json').read_bytes()
assert len(ledger)==2771 and sha(ledger)=='0a9fc3563b966e4f709f5adb61f283a3656abf496c487c6fea600c30b766c194'
target=root/'lean/.lake/kernel-replay-ok.json'
if target.exists():assert target.read_bytes()==ledger,'Existing ledger differs; never overwrite it'
else:target.write_bytes(ledger)
receipt={'status':'EXACT_ORIGINAL_PRODUCTS_RESTORED','original_carrier':carrier,
         'archives':archives,'source_checks':sources,'restored_products':restored,
         'ledger_source':'original failed Head3 artifact17802530718, unchanged prior23 ledger',
         'ledger_sha256':sha(ledger),'ledger_synthesized':False,'native_commands':0}
(out/'restore-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'restored_products':len(restored),'original_source_checks':len(sources),'native_commands':0}))
