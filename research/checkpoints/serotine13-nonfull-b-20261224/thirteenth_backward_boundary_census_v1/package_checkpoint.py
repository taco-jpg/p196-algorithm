"""Package exact saved census evidence; no mathematical computation or native gate."""
from pathlib import Path
import base64,gzip,hashlib,io,json,tarfile

ROOT=Path(__file__).resolve().parent
DEST=ROOT.parent/'p196_thirteenth_backward_boundary_checkpoint_v1'
PREFIX='research/checkpoints/serotine13-nonfull-b-20261224/thirteenth_backward_boundary_census_v1'
sha=lambda b:hashlib.sha256(b).hexdigest()
blob=lambda b:hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
DEST.mkdir(exist_ok=True)
files={str(p.relative_to(ROOT)):p.read_bytes() for p in ROOT.rglob('*')
       if p.is_file() and p.name!='package_checkpoint.py' and '__pycache__' not in p.parts}
files['package_checkpoint.py']=Path(__file__).read_bytes()
report=json.loads(files['result/report.json'])
review=json.loads(files['independent_data_review.json'])
assert report['original_answers_sha256']==sha(files['result/original_answers.jsonl'])=='df189de383618365279128ee1a4e6f486ad3b30e8bce346caece7cd1fa028fab'
assert review['status']=='PASS_SAVED_ANSWER_DOMAIN_AND_BOTH_CORRELATED_DAG_REPLAYS'
assert sha(files['independent_data_review.json'])=='262ff7339cdee680f372254e109b001671147e78e5255debcfdca8c5a7676c29'
for name,digest in report['primitive_sha256'].items():
    data=(ROOT.parent/'p196_thirteenth_compact_continuation_v1/primitives'/name).read_bytes()
    assert sha(data)==digest
    files['original_primitives/'+name]=data
readme='''# Thirteen-row backward terminal boundary: complete finite numerical census

This checkpoint preserves all 38,516 original finite-tail input/answer records,
including empty answers, and both correlated thirteen-layer inverse DAGs. The
complete component domain has eight row types. No forward graph was expanded by
this computation, and no original196 orbit was evaluated.

The generic terminal `([11,11], some 0)` has 393,580 original-list paths. The
conditional variant requiring the final incoming tail `([15,5], some 0)` has
125,268 original-list paths. Both permit all ten even source-centre coefficients.
These counts preserve the original list multiplicities; they are not asserted to
count distinct port vectors. Each DAG edge references the original answer row
and output position, retaining complete intermediate tails.

The successful census used the frozen fe517909 script and pinned original
finite-tail primitives. Its genuine execution took 0.988462 algorithm seconds
and peaked at 19,420 KiB. The earlier attempt failed its disk-space assertion
before querying; both attempts and their exact logs remain present.

An independent data replay checked that every input lies in its stated finite
domain, all inputs are distinct, and each domain's cardinality is exhausted. It
then reconstructed every ordered reference and weighted tail count in both DAGs
without importing or evaluating a physical generator. Its receipt is 262ff733.

The seven-endpoint Lean specification and full-type audit remain NATIVE PENDING.
They state finite-domain membership and original PhysicalTail/TypedFlush
completeness, reusing the established finishLayer API. No native compile,
same-object replay, or imported audit occurred in this checkpoint. The numerical
component answers and aggregate counts are not Lean-accepted certificates yet.

The result supplies a complete finite terminal boundary under its stated typed
port/tail domains. It does not prove forward reachability, exclude the still-open
forward graph, establish actual196 membership, or resolve P196. An actual-history
adapter must still establish every required typed domain. The final-tail
restriction is conditional and must retain the SAME full-word predecessor.

`packet.tar.gz` contains every raw record, both DAGs, exact source, full audit,
original primitive files, successful and failed logs, and both reviews. The
raw-file manifest gives every member's SHA256. This additive checkpoint changes
no repository refs, workflows, or verified main-build modules.
'''
files['README.md']=readme.encode()
raw_manifest={'schema':'p196-r13-backward-boundary-raw-manifest-v1',
 'files':[{'path':p,'bytes':len(b),'sha256':sha(b)} for p,b in sorted(files.items())]}
files['RAW_FILE_MANIFEST.json']=(json.dumps(raw_manifest,indent=2,sort_keys=True)+'\n').encode()
stream=io.BytesIO()
with tarfile.open(fileobj=stream,mode='w',format=tarfile.USTAR_FORMAT) as tar:
    for path,data in sorted(files.items()):
        info=tarfile.TarInfo(path);info.size=len(data);info.mtime=0;info.uid=0;info.gid=0;info.mode=0o644
        tar.addfile(info,io.BytesIO(data))
archive=gzip.compress(stream.getvalue(),mtime=0)
(DEST/'packet.tar.gz').write_bytes(archive)
publication={p:b for p,b in files.items() if p!='result/original_answers.jsonl'}
publication['packet.tar.gz']=archive
publication['PACKET_MANIFEST.json']=(json.dumps({'schema':'p196-r13-backward-boundary-packet-v1',
 'archive':{'path':'packet.tar.gz','bytes':len(archive),'sha256':sha(archive),'members':len(files)},
 'raw_answer_sha256':report['original_answers_sha256'],'raw_answer_rows':38516,
 'native_status':'PENDING','independent_data_review_sha256':sha(files['independent_data_review.json']),
 'parent':'1c525343eb85e0e67cb0dd3dfebab2c226953f02',
 'parent_contains_original_requested_base':'7f752fc30ff48cf47336c9794eb7ba30d2f7cf8c'},indent=2,sort_keys=True)+'\n').encode()
rows=[]
for path,data in sorted(publication.items()):
    encoding='base64' if path.endswith('.gz') else 'utf-8'
    rows.append({'path':path,'bytes':len(data),'sha256':sha(data),'git_blob_sha':blob(data),
                 'encoding':encoding,'content':base64.b64encode(data).decode() if encoding=='base64' else data.decode()})
payload={'repository':'taco-jpg/p196-algorithm','parent':'1c525343eb85e0e67cb0dd3dfebab2c226953f02',
 'base_tree':'dd1beef49c009d0241b618caaae133e0d5b22bda','prefix':PREFIX,
 'message':'research: preserve complete thirteen-row terminal census and independent saved-data replay',
 'files':rows}
(DEST/'publication_payload.json').write_text(json.dumps(payload,separators=(',',':')))
print(json.dumps({'directory':str(DEST),'published_files':len(rows),'archive_bytes':len(archive),
 'archive_sha256':sha(archive),'archive_members':len(files),'payload_bytes':(DEST/'publication_payload.json').stat().st_size}))
