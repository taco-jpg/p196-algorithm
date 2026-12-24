from pathlib import Path
import json
p=Path('/dev/shm/p196_494839_projected_cut_control')
receipt=json.loads((p/'results/receipt.json').read_text())
relations={r['t']:r for r in json.loads((p/'results/original-relations.json').read_text())}
refined={r['t']:r for r in json.loads((p/'results/refined-relations.json').read_text())}
report={'status':'READ_ONLY_EXISTING_RECORD_COMPARISON','newPropagation':False,'newTupleEnumeration':False,'cases':[]}
for snapshot,root in receipt['caseArtifactRoots'].items():
 q=p/root/'tuple_cuts/round-0'
 old=json.loads((q/'old_temporal-details.json').read_text())['records']
 new=json.loads((q/'new_operator-details.json').read_text())['records']
 rows=[]
 for a,b in zip(old,new):
  assert a['t']==b['t'] and a['inputMasks']==b['inputMasks']
  A=set(a['activeOriginalTableIndices']);B=set(b['activeOriginalTableIndices']);assert B<=A
  lost=sorted(A-B);t=a['t'];k=relations[t]['sourceArity']
  rows.append({'t':t,'phase':relations[t]['phase'],'staticOld':len(relations[t]['table']),'staticRefined':len(refined[t]['table']),
   'oldActive':len(A),'refinedActive':len(B),'newlyExcludedActiveOriginalIndices':lost,
   'newlyExcludedActiveTuples':[{'source':relations[t]['table'][i][:k],'inward':relations[t]['table'][i][k],'target':relations[t]['table'][i][k+1:]} for i in lost]})
 report['cases'].append({'snapshot':snapshot,'staticOld':sum(r['staticOld'] for r in rows),'staticRefined':sum(r['staticRefined'] for r in rows),
  'oldActive':sum(r['oldActive'] for r in rows),'refinedActive':sum(r['refinedActive'] for r in rows),
  'newlyExcludedActiveTuples':sum(len(r['newlyExcludedActiveOriginalIndices']) for r in rows),'rows':rows})
(p/'tuple-impact.json').write_text(json.dumps(report,indent=2)+'\n')
