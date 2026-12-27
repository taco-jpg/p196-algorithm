#!/usr/bin/env python3
"""Collect existing source and runtime-authority DATA; never execute native tools."""
import base64, hashlib, json, zlib
from pathlib import Path
R=Path('/workspace/scratch/ab208c869d0b')
D=R/'research_cache/root179_spatial_seven_nine_ten_review'
def pin(b):
    if isinstance(b,str):b=b.encode()
    return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def read(p):
    before=p.stat();b=p.read_bytes();after=p.stat()
    assert (before.st_size,before.st_mtime_ns)==(after.st_size,after.st_mtime_ns)
    return {**pin(b),'encoding':'utf-8','content':b.decode(),'local_path':str(p),'complete_stable_local_read':True,'individual_git_blob_creation_claimed':False}
remote=json.loads((D/'REMOTE_BODIES.json').read_text())
for n,f in remote['files'].items():assert pin(f['content'])=={k:f[k] for k in ['bytes','sha256','git_blob']},n
files=dict(remote['files'])
for name,path in {
 'corroboration/SOURCE_PACKET.json':'research_cache/nongrowing_seven_nine_ten_preimage/SOURCE_PACKET.json',
 'corroboration/Source.lean.txt':'research_cache/nongrowing_seven_nine_ten_preimage/ElevenFiveFourNongrowingSevenNineTenPreimage.lean.txt',
 'corroboration/ImportedAudit.lean.txt':'research_cache/nongrowing_seven_nine_ten_preimage/ImportedAudit.lean.txt',
 'corroboration/REVIEW.json':'research_cache/nongrowing_seven_nine_ten_preimage_review/REVIEW.json',
 'context/Foundation.lean.txt':'research_cache/nongrowing_seven_nine_ten_preimage/context/Foundation.lean.txt',
 'context/Donor.lean.txt':'research_cache/root179_spatial_seven_nine_ten_review/DONOR.lean.txt',
 'context/prepare_leaf_original_flexible_paths.py':'recovery/prepare_leaf_original_flexible_paths.py',
}.items():files[name]=read(R/path)
prior_envelope=json.loads((R/'research_cache/actual_paired_thirteen_return_original_review/INPUTS.zlib.json').read_text())
prior_raw=zlib.decompress(base64.b64decode(prior_envelope['data']));assert pin(prior_raw)==prior_envelope['uncompressed'];prior=json.loads(prior_raw)
for k in ['control','helper','driver','runtime_receipt','runtime_manifest']:
    f=prior['files'][k];assert pin(f['content'])=={q:f[q] for q in ['bytes','sha256','git_blob']}
    files['context/'+k]={**f,'qualification':'Complete body retained by the independently reproduced actual U13 original review; no runtime/native action here.'}
foundation={k:v for k,v in prior['copied_dependencies'].items() if k.startswith('P196/Foundations/LychrelDigitSums.')}
data={'schema':'p196-root179-spatial-independent-source-review-inputs-v1','files':files,'runtime_binding':{'authority':'Prior complete actual U13 original review b78c283fc76d9c2387618254cb52581f7ef0678d, reproduced by Root; exact unchanged Runtime36 bindings.','prior_complete_input':pin(prior_raw),'executables':prior['runtime_executables'],'foundation_provider_observations':foundation,'qualification':'Executable and Foundation object bodies are not duplicated. Their pins are prior full local read observations, not new byte checks or native authority for either target.'},'operations':{'new_native':0,'provider_original_acquisitions':0,'refs':0,'new_assignment_searches':0},'publication_qualification':'All Root179 publication members were fetched directly by immutable Git blob and fully verified. No fresh commit-tree readback is asserted.'}
raw=(json.dumps(data,ensure_ascii=False,indent=2)+'\n').encode();compressed=zlib.compress(raw,9)
env={'schema':'p196-complete-inputs-zlib-base64-v1','uncompressed':pin(raw),'compressed':pin(compressed),'data':base64.b64encode(compressed).decode()}
body=(json.dumps(env,indent=2)+'\n').encode();(D/'INPUTS.zlib.json').write_bytes(body)
receipt={'schema':'p196-root179-source-data-input-collection-v1','inputs':pin(body),'uncompressed_inputs':pin(raw),'files':len(files),'remote_members_full_readback':len(remote['files']),'collector':pin(Path(__file__).read_bytes()),'native':0,'provider_original_acquisitions':0,'refs':0}
(D/'COLLECTION_RECEIPT.json').write_text(json.dumps(receipt,indent=2)+'\n');print(json.dumps(receipt))
