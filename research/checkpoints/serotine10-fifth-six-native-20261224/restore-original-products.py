#!/usr/bin/env python3
"""Restore original accepted products from immutable archives, without native work."""
from pathlib import Path, PurePosixPath
import hashlib,io,json,os,subprocess,zipfile
root=Path.cwd()
packet=root/'research/checkpoints/serotine10-fifth-six-native-20261224'
out=Path(os.environ['RUNNER_TEMP'])/'r10-fifth-six-reuse'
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
frozen=json.loads((packet/'frozen-gate.json').read_text())
prior=frozen['additional_old_archive']
prior_carrier=prior['commit']
if subprocess.run(['git','cat-file','-e',prior_carrier+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
    subprocess.run(['git','fetch','--no-tags','--depth=1','origin',prior_carrier],check=True)
prior_zip=subprocess.check_output(['git','show',prior_carrier+':'+prior['path']])
assert len(prior_zip)==prior['bytes'] and sha(prior_zip)==prior['sha256']
prior_manifest_raw=(root/frozen['additional_old_manifest_path']).read_bytes()
assert sha(prior_manifest_raw)==frozen['additional_old_manifest_sha256']
prior_manifest=json.loads(prior_manifest_raw)
with zipfile.ZipFile(io.BytesIO(prior_zip)) as z:
    assert len(z.namelist())==prior['members']==16 and set(z.namelist())==set(prior_manifest)
    assert z.testzip() is None
    for path,pin in prior_manifest.items():
        b=z.read(path);assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],path
inspect_archive(prior_zip,'original51673408180-prior-two-accepted-products')
latest=frozen['latest_old_archive']
latest_carrier=latest['commit']
if subprocess.run(['git','cat-file','-e',latest_carrier+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
    subprocess.run(['git','fetch','--no-tags','--depth=1','origin',latest_carrier],check=True)
latest_zip=subprocess.check_output(['git','show',latest_carrier+':'+latest['path']])
assert len(latest_zip)==latest['bytes'] and sha(latest_zip)==latest['sha256']
latest_manifest_raw=(root/frozen['latest_old_manifest_path']).read_bytes()
assert sha(latest_manifest_raw)==frozen['latest_old_manifest_sha256']
latest_manifest=json.loads(latest_manifest_raw)
with zipfile.ZipFile(io.BytesIO(latest_zip)) as z:
    assert len(z.namelist())==latest['members']==16 and set(z.namelist())==set(latest_manifest)
    assert z.testzip() is None
    for path,pin in latest_manifest.items():
        b=z.read(path);assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],path
inspect_archive(latest_zip,'original51678468664-latest-two-accepted-products')
forward=frozen['forward_old_archive']
forward_carrier=forward['commit']
if subprocess.run(['git','cat-file','-e',forward_carrier+'^{commit}'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode:
    subprocess.run(['git','fetch','--no-tags','--depth=1','origin',forward_carrier],check=True)
forward_zip=subprocess.check_output(['git','show',forward_carrier+':'+forward['path']])
assert len(forward_zip)==forward['bytes'] and sha(forward_zip)==forward['sha256']
forward_manifest_raw=(root/frozen['forward_old_manifest_path']).read_bytes()
assert sha(forward_manifest_raw)==frozen['forward_old_manifest_sha256']
forward_manifest=json.loads(forward_manifest_raw)
with zipfile.ZipFile(io.BytesIO(forward_zip)) as z:
    assert len(z.namelist())==forward['members']==16 and set(z.namelist())==set(forward_manifest)
    assert z.testzip() is None
    for path,pin in forward_manifest.items():
        b=z.read(path);assert len(b)==pin['bytes'] and sha(b)==pin['sha256'],path
inspect_archive(forward_zip,'original51680939676-forward-four-accepted-products')
assert len(sources)==44,'Exact original44 source records required'
restored={}
for relative,content in sorted(products.items()):
    target=root/relative;target.parent.mkdir(parents=True,exist_ok=True)
    if target.exists():assert target.read_bytes()==content,relative
    else:target.write_bytes(content)
    restored[relative]={'bytes':len(content),'sha256':sha(content)}
ledger=(packet/'original-kernel-replay-ok.json').read_bytes()
assert len(ledger)==frozen['original_ledger_bytes'] and sha(ledger)==frozen['original_ledger_sha256']
assert len(json.loads(ledger))==29
target=root/'lean/.lake/kernel-replay-ok.json'
if target.exists():assert target.read_bytes()==ledger,'Existing ledger differs; never overwrite it'
else:target.write_bytes(ledger)
receipt={'status':'EXACT_ORIGINAL_PRODUCTS_RESTORED','original_carrier':carrier,
         'archives':archives,'source_checks':sources,'restored_products':restored,
         'ledger_source':'original accepted51680939676 artifact17805439503, exact29-entry ledger fromae6f',
         'ledger_sha256':sha(ledger),'ledger_synthesized':False,'native_commands':0}
(out/'restore-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
print(json.dumps({'status':receipt['status'],'restored_products':len(restored),'original_source_checks':len(sources),'native_commands':0}))
