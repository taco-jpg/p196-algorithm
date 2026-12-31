"""Bind the complete distinct Root full5 source/API review without repeating it."""
import json
def verify_source_peers(C,W,exact,need):
 D=W/'peers/independent';m=json.loads((D/'path_map.json').read_bytes())
 need(m['status']=='SOURCE_API_PASS_NATIVE_PENDING' and (m['checks'],m['failures'],m['assessments'])==(50,0,5),'completed distinct whole-source/API peer')
 for p in m['files']:exact((D/p['name']).read_bytes(),p)
 r=json.loads((D/'review.json').read_bytes())
 need(r['status']==m['status'] and r['passed']==50 and r['failed']==0 and len(r['checks'])==50 and all(x['ok'] for x in r['checks']),'all50 actual peer checks')
 need(len(r['assessments'])==5 and r['native_actions']==r['accepted_rebuilds']==r['accepted_replays']==r['source_edits']==0,'five distinct assessments and source-only boundary')
 t=C['targets'][0]
 for key in ('source','audit','plan'):need(t[key]['git_blob']==m[key],'exact reviewed target '+key)
 need(C['source_peers']==['a0a3d998cd170e610ec0aaed5cc5171d033597c3'] and m['source_author']=='/root/issue_frontier' and m['reviewer']=='/root','whole distinct peer identity')
 need(m['author_packet']=='1e6814bf8c25c697225cdd073b31b9772f1701bd','original author packet unchanged')
