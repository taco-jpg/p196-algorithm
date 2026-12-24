from pathlib import Path
import hashlib,json,zipfile
job=Path('/dev/shm/p196_494839_projected_cut_control')
first=json.loads((job/'execution.json').read_text())
second=json.loads((job/'resume-cursor/execution.json').read_text())
assert first['status']=='EXITED' and first['exitCode']==-9
assert second['status']=='EXITED' and second['exitCode']==0
recovery=json.loads((job/'RECOVERY.json').read_text())
receipt=json.loads((job/'resume-cursor/results/receipt.json').read_text())
rootCases=[]
for saved in recovery['completedCasesPreserved']:
 f=job/saved['path']
 assert hashlib.sha256(f.read_bytes()).hexdigest()==saved['sha256']
 rootCases.append(json.loads(f.read_text()))
assert len(receipt['cases'])==2 and all(c['snapshot']=='cursor' for c in receipt['cases'])
receipt['cases']=rootCases+receipt['cases']
receipt['comparisons']=[json.loads((job/'results/root/comparison.json').read_text())]+receipt['comparisons']
receipt['status']='COMPLETED_CONDITIONAL_COMPARISON_AFTER_CURSOR_RECOVERY'
receipt['executionAttempts']=[{'path':'execution.json','exitCode':-9,'completedCases':['root/value_cuts','root/tuple_cuts']},{'path':'resume-cursor/execution.json','exitCode':0,'completedCases':['cursor/value_cuts','cursor/tuple_cuts']}]
receipt['caseArtifactRoots']={'root':'results/root','cursor':'resume-cursor/results/cursor'}
receipt['recovery']=recovery
receipt['scope']['completedRootCasesRerun']=False
receipt['verificationNote']='Root cases include completed final old reclosures. The first process was killed before its global end checks; the cursor-only resumption completed all frozen source/input/cursor pin checks. The exact first-attempt receipts are preserved unchanged.'
assert len(receipt['cases'])==4 and all(c['status']=='fixed_point' for c in receipt['cases'])
(job/'results/receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
execution=dict(first)
execution['elapsedSeconds']=first['elapsedSeconds']+second['elapsedSeconds']
old=json.loads((job/'results/original-relations.json').read_text())
new=json.loads((job/'results/refined-relations.json').read_text())
relations=[{'t':a['t'],'phase':a['phase'],'offset':a['offset'],'original':len(a['table']),
 'refined':len(b['table']),'removed':len(b['rejectedByProjectedCuts']),
 'rejectedOriginalIndices':[x['originalTableIndex'] for x in b['rejectedByProjectedCuts']]}
 for a,b in zip(old,new)]
assert len(relations)==24
summary={'status':'COMPLETED_CONDITIONAL_COMPUTATION','formalStatus':receipt['formalStatus'],
 'sourceSha256':execution['sourceSha256'],'filterSha256':execution['filterSha256'],
 'reviewSha256':execution['reviewSha256'],'elapsedSeconds':execution['elapsedSeconds'],
 'runtime':receipt['runtime'],'executionAttempts':receipt['executionAttempts'],'finalResumeExitCode':second['exitCode'],'resumedSourceSha256':second['sourceSha256'],'cases':[],
 'comparisons':receipt['comparisons'],'relations':relations,'cursor':receipt['cursor'],'scope':receipt['scope'],'caseArtifactRoots':receipt['caseArtifactRoots'],'recovery':recovery}
for c in receipt['cases']:
 summary['cases'].append({k:c[k] for k in ['snapshot','arm','status','input','final','total','newSingletons']})
 summary['cases'][-1]['stages']=[{'round':r['round'],'newOperator':r['newOperator']['gain'],
  'oldOperators':[{k:s[k] for k in ['name','status','gain']} for s in r['oldClosure']['stages']],
  'total':r['total']} for r in c['rounds']]
 summary['cases'][-1]['finalOldReclosure']=[{k:s[k] for k in ['name','status','gain']} for s in c['finalOldReclosure']['stages']]
summary['tupleImpact']=json.loads((job/'tuple-impact.json').read_text())
(job/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
(job/'INPUTS.json').write_text(json.dumps({'pins':receipt['pins'],'usedFrozenFiles':receipt['usedFrozenFiles'],
 'ownerPins':receipt['ownerPins'],'relationPins':receipt['relationPins']},indent=2)+'\n')
lines=['# Projected-cut comparison on frozen current06d4 masks','','Status: completed conditional computation. All four cases reached fixed points, with explicit stable passes and unchanged old-operator reclosure. The first process received SIGKILL after completing both root cases; only the incomplete cursor work was resumed with a bounded heap. The sole driver change selected cursor only. Completed root cases were not rerun. Both attempts, the exact diff, and partial first-attempt cursor files are retained.','',
'The source snapshot was independently reviewed before the single execution. New restrictions were source-only at preparation and remain conditional on their canonical Lean gates. This is no accepted-cap construction, impossibility theorem, or JavaScript serializer/GAC equivalence proof.','',
'## Results','','| Snapshot | Arm | Initial values | Final values | Removed | Variables | New singletons |','|---|---|---:|---:|---:|---:|---:|']
for c in receipt['cases']:
 lines.append('| '+c['snapshot']+' | '+c['arm']+' | '+str(c['input']['values'])+' | '+str(c['final']['values'])+' | '+str(c['total']['removed'])+' | '+str(c['total']['variables'])+' | '+str(len(c['newSingletons']))+' |')
lines+=['','ArmA applies15 coordinate-value exclusions. ArmB filters seven forbidden row tuples at both ends of the same retained temporal edge, preserving its actual carry. No direct ArmA exclusions are injected into ArmB. Both retain all old temporal, Forward, inner-fourth, charged, inner-only physical, and original propagator operations.','',
'Both arms start independently from the same6c6 final root/cursor masks, not earlier input-baseline files. All240 original rows remain distinct. X(t,j)=23*t+j; the prefix inlet is H(t,k)=22320+24*t+k; the target crop is k-advance(t).','',
'Both actual commands, runtimes, exit statuses and authorization are recorded in execution.json/execution.log and resume-cursor/execution.json/execution.log. The SIGKILL cause is unconfirmed. Final root artifacts are in results/root; final cursor artifacts are in resume-cursor/results/cursor. Other results/cursor files belong to the interrupted attempt. The complete per-stage arrays, changes, support indices and final receipts are under results. summary.json collects attribution without rerunning propagation.','',
'The refined tables contain1566 records instead of1614. Read-only comparison of the saved support records shows that all48 removed records were already unsupported on both baselines: active tuples remain1227 in each case. Thus this application yields no additional unary or active-tuple reduction on these exact masks.', '', '## Reproduction inputs','','The driver takes explicit repositoryRoot, savedControlRoot and outputRoot arguments. Restore the pinned06d4 owner files at repositoryRoot and the existing6c6 control archive at savedControlRoot, then use a new empty output directory outside both. INPUTS.json supplies exact source/data hashes. source/control.js has no CLI entry point; requiring it alone invokes no control.','',
'The original cursor remains52425 nodes/47464 failures/20 frames/next3, with next value6 unselected. No DFS, solver, decision, new transition census/replay, native-clause edit, live query mutation, or producer mutation was performed. No new mathematical exclusion is inferred solely from this computation.','']
(job/'README.md').write_text('\n'.join(lines))
exclude={'MANIFEST.json','ARCHIVE.json','checkpoint.zip'}
files=[]
for f in sorted(job.rglob('*')):
 if f.is_file() and f.relative_to(job).as_posix() not in exclude:
  data=f.read_bytes();files.append({'path':f.relative_to(job).as_posix(),'bytes':len(data),'sha256':hashlib.sha256(data).hexdigest()})
manifest={'status':'COMPLETED_CONDITIONAL_COMPUTATION','parentBaselineCommit':receipt['pins']['baselineCommit'],'files':files}
(job/'MANIFEST.json').write_text(json.dumps(manifest,indent=2)+'\n')
with zipfile.ZipFile(job/'checkpoint.zip','w',compression=zipfile.ZIP_DEFLATED,compresslevel=9) as z:
 for name in [x['path'] for x in files]+['MANIFEST.json']:
  z.write(job/name,name)
data=(job/'checkpoint.zip').read_bytes()
archive={'file':'checkpoint.zip','bytes':len(data),'sha256':hashlib.sha256(data).hexdigest(),
 'gitBlob':hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest(),
 'members':len(files)+1,'manifestSha256':hashlib.sha256((job/'MANIFEST.json').read_bytes()).hexdigest(),
 'receiptSha256':hashlib.sha256((job/'results/receipt.json').read_bytes()).hexdigest(),
 'summarySha256':hashlib.sha256((job/'summary.json').read_bytes()).hexdigest(),
 'executionSha256':hashlib.sha256((job/'execution.json').read_bytes()).hexdigest()}
(job/'ARCHIVE.json').write_text(json.dumps(archive,indent=2)+'\n')
print(json.dumps({'archive':archive,'cases':[{k:c[k] for k in ['snapshot','arm','status','input','final','total']} for c in receipt['cases']],
 'comparisons':receipt['comparisons']},indent=2))
