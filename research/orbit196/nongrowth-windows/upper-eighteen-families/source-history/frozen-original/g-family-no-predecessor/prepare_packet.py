from pathlib import Path
import hashlib,json,re,gzip
root=Path(__file__).resolve().parent

def info(p):
 b=p.read_bytes()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}
def save(p,v):
 p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
b=json.loads((root/'TEN_PHASE_PROVIDER_BINDINGS.json').read_text())
a=json.loads((root/'ten_ancestor_research/reuse607/THIN_PREIMAGE_PROVIDER_CLOSURE.json').read_text())
pins={}
for r in b['original37']['providers']:
 pins[r['module']]={'source_sha256':r['source']['sha256'],'object_sha256':r['object_sha256'],'accepted_source_git':r['expected_source_git_blob'],'evidence':'Original37 exact custody; PR516 commit4789a79820f276fb070458f719352aa8654484b6'}
for m,r in b['two_family_modules'].items():
 pins[m]={'source_sha256':r['source']['sha256'],'object_sha256':r['object']['sha256'],'accepted_source_git':r['source']['git_blob'],'evidence':'Accepted family commit83253aed8121428330e64f6994061059e5a0f2fe'}
r=b['two_additional_accepted_modules']['U18TenAncestor']
pins['U18TenAncestor']={'source_sha256':r['source']['sha256'],'object_sha256':r['object']['sha256'],'accepted_source_git':r['source']['git_blob'],'evidence':'Accepted ten-ancestor commita110c7ee512a410830fff7077191ae20df0c3358'}
for r in a['modules']:
 p={'source_sha256':r['source_sha256'],'object_sha256':r['object_sha256'],'accepted_source_git':r['source_git'],'evidence':'Accepted common13 manifest92e211afd6b70de27f079f330c4ccdd106d28c66 atdeebdd8b0902c2b027b97ac0170947b65b63ee87'}
 if r['module'] in pins:
  assert all(p[k]==pins[r['module']][k] for k in ['source_sha256','object_sha256','accepted_source_git'])
 else:pins[r['module']]=p
seen={}
def walk(m):
 if m in seen or m.split('.')[0] in ['Std','Lean','Init']:return
 s=root.joinpath(*m.split('.')).with_suffix('.lean')
 o=s.with_suffix('.olean')
 im=re.findall(r'^import\s+(\S+)',s.read_text(),re.M)
 si,oi=info(s),info(o)
 if m!='U18TenPreimage':
  p=pins[m]
  assert si['sha256']==p['source_sha256'] and oi['sha256']==p['object_sha256'] and si['git_blob']==p['accepted_source_git'],m
  seen[m]={'module':m,'imports':im,'source':si,'object':oi,'source_path':str(s),'object_path':str(o),'accepted_evidence':p['evidence'],'status':'EXACT_PREVIOUSLY_ACCEPTED_PAIR_REUSED','native_calls':0}
 else:seen[m]={'imports':im}
 for x in im:walk(x)
walk('U18TenPreimage')
providers=[seen[m] for m in sorted(seen) if m!='U18TenPreimage']
assert len(providers)==47
save(root/'TEN_PREIMAGE_PROVIDER_BINDINGS.json',{'status':'ALL_47_TRANSITIVE_NONSTD_PROVIDER_PAIRS_MATCH_PREVIOUS_ACCEPTANCE','roots':seen['U18TenPreimage']['imports'],'count':len(providers),'provider_native_calls':0,'records':providers,'partition':'37 original,2 accepted family modules,1 ten-ancestor module,7 additional inverse modules; Foundation overlaps the inverse eight. U18SeedDigits is not imported.'})
source=root/'U18TenPreimage.lean';audit=root/'U18TenPreimageAudit.lean';obj=root/'U18TenPreimage.olean'
assert info(source)['git_blob']=='1f569af16bef744bb91a67c37f1d6d5d290904ad'
assert info(audit)['git_blob']=='15f8c8d108a2bbd61bfc8fb31c8f22b3d1a0bdbf'
assert info(obj)['sha256']=='f5f7c009fb490a536b31a4855b4943f6b3d024f36dca4e342d1d7111260dbe4c'
(root/'objects').mkdir(exist_ok=True)
gz=root/'objects/U18TenPreimage.olean.gz'
gz.write_bytes(gzip.compress(obj.read_bytes(),mtime=0))
assert gzip.decompress(gz.read_bytes())==obj.read_bytes()
log=(root/'logs/tenpre03_audit.log').read_text()
axioms={m:[a.strip() for a in ax.replace('\n',' ').split(',')] for m,ax in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log)}
expected=['P196.Direct196Nongrowth.U18TenPreimageDraft599.'+n for n in ['no_next_three_prefix','no_physical_predecessor','actual196_ne_family']]
assert set(axioms)==set(expected)
assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in axioms.values())
assert all('theorem '+m+' :' in log for m in expected)
for bad in ['sorryAx','Lean.ofReduceBool','native_decide','admit']:
 assert bad not in log and bad not in source.read_text() and bad not in audit.read_text(),bad
stages=[]
for name in ['tenpre01_compile','tenpre02_replay','tenpre03_audit']:
 r=json.loads((root/f'logs/{name}.json').read_text())
 assert r['returncode']==0 and r['source_sha256']==info(source)['sha256'] and r['object_sha256']==info(obj)['sha256']
 stages.append({**r,'log':info(root/f'logs/{name}.log'),'terminal_receipt':info(root/f'logs/{name}.json'),'start_receipt':info(root/f'logs/{name}.started.json')})
phase=json.loads((root/'RESULT_TEN_PHASE.json').read_text())
result={'schema':'p196-ten-family-preimage-native-result-v1','status':'COMPILE_UNCHANGED_OBJECT_REPLAY_FULL_IMPORTED_LITERAL_AUDIT_PASS','module':'U18TenPreimage','namespace':'P196.Direct196Nongrowth.U18TenPreimageDraft599','source':info(source),'audit':info(audit),'object':info(obj),'object_gzip':info(gz),'axioms':axioms,'public_inputs':dict(zip(expected,[7,2,2])),'stages':stages,'new_native_calls':3,'failed_native_calls':0,'provider_objects_reused':47,'provider_native_calls':0,'compiler':phase['compiler'],'checker':phase['checker'],'only_new_closed_leaf':'Agent124.FastPred.pred2 [1,3,0] = [] by decide +kernel','mathematical_scope':['Every original admissible physical source of width>=3 has nextColumns prefix different from [1,3,0].','For every n and every physical Word w, not Step w (U18TenAncestor599.family n).','For all actual196 ages t and parameters n, Fusion196.OrbitCuts.row t != U18TenAncestor599.family n.'],'original_draft':{'commit':'6ee6324eff98041d29730c4c6c8fbd131531a3d6','source_git':'45415e8ff9a790cb7d49459b3ef7c76ae2ea5a4f','status':'SUPERSEDED_UNCOMPILED_RETAINED_UNCHANGED'},'frozen_source_note':'Historical namespace and SOURCE DRAFT header retained byte-identical; current native acceptance is recorded here without rerunning merely for a cosmetic header edit. The 607 handoff remains a faithful pre-execution status record.','scope_limits':['No exclusion of every alternative physical history reaching later U_n.','No actual196 row or width equality follows from the prior modular/width controls.','No all-N DFA obstruction or P196 resolution.'],'P196':'UNRESOLVED'}
save(root/'RESULT_TEN_PREIMAGE.json',result)
readme='''# Every G-family row has no physical predecessor

The new `U18TenPreimage` consumer passed strict Lean4.19.0 compilation, official unchanged-object kernel replay, and its complete imported literal type/proof/axiom audit. All three public endpoints use only propext, Classical.choice, Quot.sound. Exact commands, resource receipts and object identities are in `RESULT.json` and `logs/`.

For the existing family

G_n = ([1,3,0,12,8,7,12,18,12,18] ++ copies [12,18] n, some12),

the complete statements are:

1. `no_next_three_prefix`: for the SAME original Admissible L q, L>=3 rules out nextColumns q L beginning [1,3,0]. Seven literal inputs.
2. `no_physical_predecessor`: for all n and every Word w, not Step w G_n. Two literal inputs. The exact target width21+4n retains extra and center and forces enough source width.
3. `actual196_ne_family`: for all actual196 ages t and n, row t != G_n. Two literal inputs. Age0 uses the exact seed; successor uses the original physical row step.

Namespace: `P196.Direct196Nongrowth.U18TenPreimageDraft599`. The historical Draft name and header remain frozen; RESULT.json supersedes their pre-execution status.

## Reuse and novelty

The proof imports the already accepted complete physical-prefix inverse: `SevenColumnProjection.actual_longCompatible` followed by `Agent124.FastPred.longCompatible_mem_pred2`. The only new finite closed leaf is `Agent124.FastPred.pred2 [1,3,0] = []`, proved with decide +kernel. No new generic inverse, state-frontier enumeration, or accepted-provider rerun was needed. The physical source bound is3, stronger than the original uncompiled draft's6.

The complete actual import closure contains47 non-Std accepted providers:37 original,2 family modules,1 ten-ancestor module and7 inverse additions. Foundation is shared with the eight-module inverse closure. Every current source/object pair matches earlier accepted records. The phase-seed module is not imported. The generic W3 palindrome DIGIT-prefix theorem is not substituted for this physical-preimage contract.

## Consequence for the live U18 gap

Previous b65ef01e proves selected G_n realizations match every future modulo99 phase of actual196 at assigned age102+88s+t and meet both standard own-orbit assigned-age width inequalities, while reaching U_(12+22s) at10 and first palindrome17. The present stronger one-step reachability obstruction excludes those initial G_n rows from actual196 despite those controls.

This does not eliminate alternate predecessors of the later U_n row. F_n and G_n are now both excluded initial histories. The remaining family-specific target is actual196 nonentry into U_n itself; no coverage of every inverse history is asserted. P196 remains unresolved.

## Continuation provenance

Scheduled continuation saved the original four-file source-only checkpoint6ee6324eff98041d29730c4c6c8fbd131531a3d6, issue505comment8177520939, without a local compiler. That actual work was recovered rather than recreated. The original45415e8f source remains byte-exact and never executed. Researcher607 identified the accepted inverse reuse and authored the3009-byte thin replacement. Manager599 executed only the three new gates. The handoff and remote-readback records retain their original source-only status as history. Independent639 review is supplied separately by the publisher.

All source files remain outside the main verified build until the normal existing integration path admits them. Native acceptance here is exact; blanket approval of other historical drafts is not implied.
'''
(root/'README_TEN_PREIMAGE.md').write_text(readme)
files=[]
def add(local,dest):
 p=root/local
 assert p.is_file(),p
 files.append({'local_path':str(p),'path':dest,**info(p)})
for local,dest in [('U18TenPreimage.lean','U18TenPreimage.lean.in'),('U18TenPreimageAudit.lean','U18TenPreimageAudit.lean.in'),('objects/U18TenPreimage.olean.gz','objects/U18TenPreimage.olean.gz'),('RESULT_TEN_PREIMAGE.json','RESULT.json'),('README_TEN_PREIMAGE.md','README.md'),('TEN_PREIMAGE_PROVIDER_BINDINGS.json','PROVIDER_BINDINGS.json'),('TEN_PREIMAGE_PROVIDER_RESTORE.json','PROVIDER_RESTORE.json'),('run_stage.py','run_stage.py'),('prepare_tenpre_packet.py','prepare_packet.py')]: add(local,dest)
for name in ['tenpre01_compile','tenpre02_replay','tenpre03_audit']:
 for ext in ['started.json','json','log']:add(f'logs/{name}.{ext}',f'logs/{name}.{ext}')
for name in ['THIN_PREIMAGE_PROVIDER_CLOSURE.json','THIN_PREIMAGE_HANDOFF.json','THIN_PREIMAGE_REMOTE_READBACK.json','TABLE_LOOKUPS.json','lookup_existing_tables607.py','ACCEPTED_COMMON_MANIFEST.json','U18TenPreimageDraft45415e8f.lean.in']:
 add('ten_ancestor_research/reuse607/'+name,'research607/'+name)
plan={'repository':'taco-jpg/p196-algorithm','destination':'research/checkpoints/manager599-g-family-no-predecessor','files':files,'file_count':len(files),'bytes':sum(f['bytes'] for f in files),'publisher_additions':'Independent639 review, exact previous publication receipt, current owner anchor/PR body history as available. No accepted native repeats.'}
save(root/'PUBLICATION_PLAN_TEN_PREIMAGE.json',plan)
print(json.dumps({'status':result['status'],'source':result['source'],'object':result['object'],'gzip':result['object_gzip'],'public_endpoints':len(expected),'provider_objects':len(providers),'stages':[{k:r[k] for k in ['stage','returncode','wall_seconds']} for r in stages],'result':info(root/'RESULT_TEN_PREIMAGE.json'),'plan_files':len(files),'plan_bytes':plan['bytes']}))
