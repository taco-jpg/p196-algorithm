#!/usr/bin/env python3
"""Copy-only archival checks for the original Mirror2 zero-native failure."""
from pathlib import Path, PurePosixPath
import hashlib, json, zipfile, datetime

ROOT=Path('/workspace/scratch/6c01021eb5e1')
WORK=ROOT/'work'
ACTUAL=WORK/'mirror_actual_51693785964'
PARENT='ea35b16649c9322e413998cffd0da1287729423b'
BASE='440a2d1cf500e756991bbedbeb49b240d30e8863'
PREFIX='research/checkpoints/serotine62-odd-cut-periodization/mirror_actual_51693785964'
def require(test,message):
    if not test: raise ValueError(message)
def sha(data): return hashlib.sha256(data).hexdigest()
def git(data): return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()
def readj(path): return json.loads(path.read_bytes())
def meta(path):
    data=path.read_bytes()
    return {'bytes':len(data),'sha256':sha(data),'git_blob':git(data)}
def writej(path,obj): path.write_bytes((json.dumps(obj,indent=2,sort_keys=True)+'\n').encode())

zpath=ACTUAL/'original_artifact.zip'
require(meta(zpath)=={'bytes':2402,'sha256':'0b88a2cad9e49a11e21af8519243fcf5f590b16fcc8e97527ab4322e7d0dfbe7','git_blob':'ac3801f7620afc5133be840d8ffa76ed1613f9c0'},'ZIP identity')
with zipfile.ZipFile(zpath) as z:
    entries=z.infolist()
    require(len(entries)==1 and entries[0].filename=='receipt.json' and not entries[0].is_dir(),'original member scope')
    require(z.read(entries[0])==(ACTUAL/'original_members/receipt.json').read_bytes(),'original receipt bytes')
require(sorted(str(p.relative_to(ACTUAL/'original_members')) for p in (ACTUAL/'original_members').rglob('*') if p.is_file())==['receipt.json'],'extraction has extra files')

master=readj(ACTUAL/'original_members/receipt.json')
run=readj(ACTUAL/'provider_run.json')
jobs=readj(ACTUAL/'provider_jobs.json')
artifacts=readj(ACTUAL/'provider_artifacts.json')
rootreview=readj(ACTUAL/'root_original_failure_review.json')
ledger=readj(ACTUAL/'original_support_one_target_ledger.json')
activation=readj(WORK/'mirrored_outer_three_word_release/activation_receipt.json')
provenance=readj(WORK/'FoundationAcceptanceIntake/provenance_review.json')
require(run['id']==51693785964 and run['head_sha']=='f4f2072f4fc990124746c7adc37ccc15a9ef6a60' and run['status']=='completed' and run['conclusion']=='failure','original run')
require(len(jobs['jobs'])==1 and jobs['jobs'][0]['id']==159798381196 and jobs['jobs'][0]['conclusion']=='failure','original job')
require(len(artifacts['artifacts'])==1 and artifacts['artifacts'][0]['id']==17812390807 and artifacts['artifacts'][0]['digest']=='sha256:'+meta(zpath)['sha256'],'original artifact metadata')
require(master['status']=='FAILED' and master['workflow_commit']==run['head_sha'] and master['workflow_run']==str(run['id']),'master identity/status')
require(master['error']=="KeyError: 'P196.Foundations.LychrelDigitSums'",'original error')
zero_fields=['native_processes_started','target_compilations','target_replays','imported_audits','dependency_compilations','dependency_replays','accepted_endpoint_count']
require(all(master[k]==0 for k in zero_fields),'original zero counters')
require(master['modules']==[] and master['completed_modules']==[] and master['steps']==[] and master['artifacts']=={},'no original target stage/object')
require(master['restored_dependency_pairs']==87 and master['accepted_dependency_tree_materialized'] is False,'partial restoration scope')
require(ledger=={'P196.Actual196NongrowthAdjacency.IncomingPredecessorPrefix':'ca4741a42e6b873391298588f88a3cf6fcbb4bc64081b2326509496b0daa4da3'},'exact one-target ledger')
require(rootreview['original_master']==meta(ACTUAL/'original_members/receipt.json'),'root original master pin')
require(rootreview['original_artifact']==meta(zpath),'root original artifact pin')
require(rootreview['original_support_ledger']==meta(ACTUAL/'original_support_one_target_ledger.json'),'root original ledger pin')
require(activation['source_commit']==run['head_sha'] and activation['new_run_id']==run['id'] and activation['job_id']==159798381196,'original activation identity')
require(provenance['status']=='EXACT_COMPILED_INPUT_IDENTITY_CONFIRMED_ORIGINAL_FOUNDATION_REPLAY_RECEIPT_NOT_ESTABLISHED','independent provenance qualification')
require(provenance['foundation']['status']=='compiled_import_cache' and provenance['original_export_scope']['foundation_has_reported_accepted_key'] is False,'Foundation missing original acceptance')
require(meta(WORK/'FoundationAcceptanceIntake/provenance_review.json')['sha256']=='bdb47e7412305870c743a5dc0652b54a7de33765c67cb7d8c3ca7b7829731e38','independent review pin')
for row in provenance['newly_recovered_original_sources']:
    require(meta(ROOT/row['path'])=={k:row[k] for k in ('bytes','sha256','git_blob')},'original provenance source '+row['path'])

selection={}
for p in sorted(ACTUAL.rglob('*')):
    if p.is_file():
        name=p.relative_to(ACTUAL).as_posix()
        if name not in ('ARCHIVAL_REVIEW.json','ARCHIVAL_INPUTS.json'):
            selection[name]=p
for p in sorted((WORK/'mirrored_outer_three_word_release').iterdir()):
    require(p.is_file(),'unexpected release child')
    selection['original_release/'+p.name]=p
for p in sorted((WORK/'FoundationAcceptanceIntake').iterdir()):
    require(p.is_file(),'unexpected provenance child')
    selection['provenance/'+p.name]=p

review={
 'schema':'p196-r62-original-mirror-loader-failure-archive-review-v1',
 'status':'ORIGINAL_ZERO_NATIVE_FAILURE_PRESERVED_FOUNDATION_ACCEPTANCE_EVIDENCE_UNRESOLVED',
 'reviewed_at_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'scope':'Data-only original-byte and metadata checks; no actual inspector rerun or mathematical acceptance.',
 'producer':{'run':run['id'],'job':159798381196,'artifact':17812390807,'attempt':1,'commit':run['head_sha'],'workflow':run['workflow_id']},
 'original_zip':meta(zpath),
 'original_members':[{'path':'receipt.json',**meta(ACTUAL/'original_members/receipt.json')}],
 'original_status':master['status'],'original_error':master['error'],
 'original_native_counters':{k:master[k] for k in zero_fields},
 'restored_coherent_pairs':87,'complete_dependency_tree_materialized':False,
 'new_targets':master['target_modules'],'target_source_sha256':master['target_source_sha256'],
 'source_status':'UNCHANGED_REVIEWED_SOURCE_ONLY_NO_TARGET_COMPILE_OBJECT_REPLAY_OR_AUDIT',
 'original_ledger':meta(ACTUAL/'original_support_one_target_ledger.json'),
 'diagnosis':'The frozen loader looked up Foundation in an original one-target Incoming ledger. The Foundation entry is absent. This is a mistaken module lookup, not a JSON wrapper-shape error.',
 'provenance_correction':{
   'exact_compiled_foundation_identity_confirmed':True,
   'independent_review':{'path':'provenance/provenance_review.json',**meta(WORK/'FoundationAcceptanceIntake/provenance_review.json')},
   'standalone_original_foundation_acceptance_evidence_established':False,
   'remaining_obligation':provenance['remaining_evidence_obligation'],
   'historical_record_qualification':'Original packet and receipt fields describing 91 accepted pairs are retained verbatim as historical claims; this archive does not promote the missing Foundation acceptance role.',
   'original_reviews_or_receipts_rewritten':False,
   'no_inference_that_foundation_was_never_accepted_elsewhere':True
 },
 'activation_metadata':'original_release/activation_receipt.json',
 'held_checkpoint':'cb2a9c8e7e0bb3a39d143b2e13fe98c5f451a003',
 'parent_archive':PARENT,
 'no_new_mathematical_credit':True,
 'archiver_native_calls':0,'archiver_controller_calls':0,'archiver_inspector_reruns':0,
 'archive_redownloads':0,'ref_writes':0,'workflow_changes':0
}
review_path=ACTUAL/'ARCHIVAL_REVIEW.json'
writej(review_path,review)
selection['ARCHIVAL_REVIEW.json']=review_path
rows=[]
for name,p in sorted(selection.items()):
    rel=PurePosixPath(name)
    require(not rel.is_absolute() and '..' not in rel.parts,'unsafe selection')
    rows.append({'file':name,'path':PREFIX+'/'+name,'local':str(p),**meta(p),'encoding':'base64' if p.suffix=='.zip' else 'utf-8'})
manifest={'schema':'p196-r62-original-mirror-failure-archival-inputs-v1','status':'ORIGINAL_FAILURE_AND_SEPARATE_PROVENANCE_DIAGNOSIS','parent':PARENT,'base_tree':BASE,'prefix':PREFIX,'original_members':1,'files':rows,'no_new_acceptance':True,'no_original_receipt_rewritten':True}
manifest_path=ACTUAL/'ARCHIVAL_INPUTS.json'
writej(manifest_path,manifest)
rows.append({'file':'ARCHIVAL_INPUTS.json','path':PREFIX+'/ARCHIVAL_INPUTS.json','local':str(manifest_path),**meta(manifest_path),'encoding':'utf-8'})
index={'schema':'p196-r62-original-mirror-failure-publication-files-v1','parent':PARENT,'base_tree':BASE,'prefix':PREFIX,'files':sorted(rows,key=lambda r:r['file'])}
index_path=WORK/'mirror_original_failure_publication_files.json'
writej(index_path,index)
print(json.dumps({'status':review['status'],'files':len(rows),'bytes':sum(r['bytes'] for r in rows),'index':str(index_path),'original_members':1,'native_calls':0,'new_acceptance':0}))
