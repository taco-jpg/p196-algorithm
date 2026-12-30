#!/usr/bin/env python3
"""Audit the fixed earlier organization snapshot, without proof execution.

Its old-source repair, archive count and navigation contracts are historical.
A physically migrated repository requires --historical-context with the exact
migration base. That explicit mode runs the unchanged original auditor outside
the current repository and emits historical_source_audit.json only. Current
layout, source/registry/import, catalog, reference, preservation and native Lean
gates must still pass independently; no historical result supplies acceptance.
"""
import argparse,base64,concurrent.futures,hashlib,json,os,re,subprocess,sys,tarfile,urllib.request,urllib.error
from pathlib import Path
from datetime import datetime,timezone
from urllib.parse import urlsplit,unquote
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--root',default='.')
ap.add_argument('--output',required=True)
ap.add_argument('--baseline',default='f0226331937874c910faa84d6bf48c4f426e94a3')
ap.add_argument('--snapshot',default='ebecf62e083034c8faae625e69c190530974ed38')
ap.add_argument('--expected-reviews',type=int,default=674)
ap.add_argument('--expected-clusters',type=int,default=19)
ap.add_argument('--expected-modules',type=int,default=6791)
ap.add_argument('--expected-projects',type=int,default=544)
ap.add_argument('--expected-endpoint-entries',type=int,default=12084)
ap.add_argument('--expected-inputs',type=int,default=7037)
ap.add_argument('--fetch-missing-history',action='store_true')
ap.add_argument('--github-repository',default='taco-jpg/p196-algorithm')
ap.add_argument('--history-dir',action='append',default=[])
ap.add_argument('--historical-context',metavar='EXACT_MIGRATION_BASE')
a=ap.parse_args()
ROOT=Path(a.root).resolve();OUT=Path(a.output).resolve()
if OUT==ROOT or ROOT in OUT.parents:raise SystemExit('Output must be outside repository')
OUT.mkdir(parents=True,exist_ok=True)
sys.path.insert(0,str(ROOT/'tools'))
from physical_migration import load_migration
migration=load_migration(ROOT)
if migration.present or a.historical_context:
 from checkpoint_migration import run_historical_organization_snapshot
 historical_args=['--baseline',a.baseline,'--snapshot',a.snapshot,
  '--expected-reviews',str(a.expected_reviews),'--expected-clusters',str(a.expected_clusters),
  '--expected-modules',str(a.expected_modules),'--expected-projects',str(a.expected_projects),
  '--expected-endpoint-entries',str(a.expected_endpoint_entries),'--expected-inputs',str(a.expected_inputs),
  '--github-repository',a.github_repository]
 if a.fetch_missing_history:historical_args.append('--fetch-missing-history')
 for directory in a.history_dir:historical_args.extend(['--history-dir',str(Path(directory).resolve())])
 report,code=run_historical_organization_snapshot(ROOT,OUT,a.historical_context,historical_args)
 print(json.dumps(report,indent=2,sort_keys=True))
 raise SystemExit(code)
import check_references,source_coverage
from registry_fragments import fragment_paths,parse_fragment
NAV=['README.md','docs/CURRENT_STATE.md','docs/RESEARCH_GUIDE.md','docs/VERIFICATION.md','docs/audit/README.md','docs/ARCHIVE_VERIFICATION.md','docs/audit/ARCHIVED_LEAN.md','docs/audit/ORGANIZATION_2026-12-23.md']
errors=[];warnings=[]
def fail(kind,**kw):errors.append(dict(kind=kind,**kw))
def sha(b):return hashlib.sha256(b).hexdigest()
def blob(b):return hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()
def git(*args):return subprocess.check_output(['git',*args],cwd=ROOT,stderr=subprocess.DEVNULL)
def readj(p):return json.loads((ROOT/p).read_text())
def effective(r):return r.get('organizational_correction',{}).get('corrected_source_sha256') or r.get('source_sha256')
receipt=readj('docs/audit/lean_ci_verification.json')
if receipt.get('status')!='passed' or receipt.get('audited_commit')!=a.snapshot:fail('accepted_receipt_snapshot',expected=a.snapshot,actual=receipt.get('audited_commit'),status=receipt.get('status'))
for k,v in {'active_lean_modules':a.expected_modules,'registered_projects':a.expected_projects,'endpoint_entries':a.expected_endpoint_entries,'mathematical_inputs':a.expected_inputs}.items():
 if receipt.get('counts',{}).get(k)!=v:fail('receipt_count',field=k,expected=v,actual=receipt.get('counts',{}).get(k))
if receipt.get('single_full_ci_run_claimed',receipt.get('ci',{}).get('single_full_ci_run_claimed')) is not False:fail('single_full_run_scope')
base={}
for raw in git('ls-tree','-rz',a.baseline).split(b'\0'):
 if not raw:continue
 meta,p=raw.split(b'\t',1);mode,typ,oid=meta.decode().split()
 if typ=='blob':base[p.decode()]={'mode':mode,'blob':oid}
paths={p.decode() for p in git('ls-files','--cached','--others','--exclude-standard','-z').split(b'\0') if p}
missing=[p for p in base if not (ROOT/p).is_file() and not (ROOT/p).is_symlink()]
for p in missing:fail('missing_baseline_path',path=p)
def identity(p):
 f=ROOT/p
 if f.is_symlink():
  b=os.readlink(f).encode();return p,{'sha256':sha(b),'git_blob':blob(b),'bytes':len(b),'symlink':True}
 size=f.stat().st_size;s=hashlib.sha256();g=hashlib.sha1(b'blob '+str(size).encode()+b'\0');n=0
 with f.open('rb') as q:
  for b in iter(lambda:q.read(1024*1024),b''):s.update(b);g.update(b);n+=len(b)
 if n!=size:raise RuntimeError('File changed during identity scan: '+p)
 return p,{'sha256':s.hexdigest(),'git_blob':g.hexdigest(),'bytes':n}
ids={}
with concurrent.futures.ThreadPoolExecutor(max_workers=8) as ex:
 for p,v in ex.map(identity,sorted(p for p in paths if (ROOT/p).is_file() or (ROOT/p).is_symlink())):ids[p]=v
for p in sorted(paths-set(ids)):fail('missing_current_path',path=p)
changed=sorted(p for p,v in base.items() if p in ids and ids[p]['git_blob']!=v['blob'])
oldlean=sorted(p for p in base if p.startswith('lean/P196/') and p.endswith('.lean'))
active=sorted(p for p in ids if p.startswith('lean/P196/') and p.endswith('.lean'))
changedlean=[p for p in oldlean if p in changed]
exception='lean/P196/N76WidthFourExclusion/WidthFourFrames.lean'
repairsha='7842663ed80001f9fa893720c91d851ad7e74b308aa07426fdc82b92bcdcb4bc'
if changedlean!=[exception]:fail('original_Lean_change_set',expected=[exception],actual=changedlean)
elif ids[exception]['sha256']!=repairsha:fail('upstream_repair_identity',expected=repairsha,actual=ids[exception]['sha256'])
if len(base)!=13440:fail('baseline_path_count',expected=13440,actual=len(base))
if len(oldlean)!=6387:fail('baseline_Lean_count',expected=6387,actual=len(oldlean))
prior=readj('docs/audit/independent_review.json')
archives=[x['path'] for x in prior.get('archived_container_preservation',[])]
if len(archives)!=35:fail('original_archive_count',expected=35,actual=len(archives))
for p in archives:
 if p not in base or p not in ids:fail('missing_original_archive',path=p)
 elif ids[p]['git_blob']!=base[p]['blob']:fail('original_archive_bytes',path=p,expected=base[p]['blob'],actual=ids[p]['git_blob'])
ann=readj('docs/catalog/coverage_annotations.json');reviews=ann['reviewed_sources'];clusters=ann['canonical_claim_clusters']
if len(reviews)!=a.expected_reviews:fail('review_count',expected=a.expected_reviews,actual=len(reviews))
if len(clusters)!=a.expected_clusters:fail('cluster_count',expected=a.expected_clusters,actual=len(clusters))
registry=dict(readj('lean/registry.json')['projects'])
for p in fragment_paths(ROOT/'lean/registry.d'):
 k,v=parse_fragment(p.read_text(),p)
 if k in registry:fail('duplicate_registry_project',project=k)
 registry[k]=v
eps={e for r in registry.values() for e in r.get('endpoints',[])}
epcount=sum(len(r.get('endpoints',[])) for r in registry.values())
for k,v,e in [('active_modules',len(active),a.expected_modules),('projects',len(registry),a.expected_projects),('endpoint_entries',epcount,a.expected_endpoint_entries)]:
 if v!=e:fail('current_inventory_count',field=k,expected=e,actual=v)
for k,r in registry.items():
 for m in r.get('modules',[]):
  if 'lean/'+m.replace('.','/')+'.lean' not in ids:fail('missing_registry_module',project=k,module=m)
 for e,m in r.get('endpoint_modules',{}).items():
  if e not in r.get('endpoints',[]):fail('unregistered_endpoint_map',project=k,endpoint=e)
  if 'lean/'+m.replace('.','/')+'.lean' not in ids:fail('missing_endpoint_module',project=k,endpoint=e,module=m)
known={v['git_blob']:{'sha256':v['sha256'],'where':'current:'+p} for p,v in ids.items()}
def remember(b,where):
 g=blob(b);known.setdefault(g,{'sha256':sha(b),'where':where});return g
def walk(v,where):
 if isinstance(v,dict):
  for k,x in v.items():walk(x,where+'/'+str(k))
 elif isinstance(v,list):
  for k,x in enumerate(v):walk(x,where+'/'+str(k))
 elif isinstance(v,str) and ('\n' in v or len(v)>256):remember(v.encode(),where)
walk(prior,'independent_review.json')
for directory in a.history_dir:
 d=Path(directory).resolve()
 if not d.is_dir():fail('history_directory_missing',path=str(d));continue
 for p in d.rglob('*'):
  if not p.is_file():continue
  b=p.read_bytes();remember(b,'supplied-history:'+str(p))
  if p.suffix=='.json':
   try:walk(json.loads(b),'supplied-history:'+str(p))
   except (UnicodeDecodeError,json.JSONDecodeError):pass
for recovery_name in ['organization_recovery_e891.tar.gz','curation_source_history_dd106.tar.gz'] + [p.name for p in sorted((ROOT/'docs/audit/history').glob('organization_merge_historical_sources*.tar.gz'))]:
 recovery=ROOT/'docs/audit/history'/recovery_name
 if recovery.is_file():
  with tarfile.open(recovery,'r:*') as tf:
   for m in tf.getmembers():
    if not m.isfile() or m.size>=12*1024*1024 or not m.name.endswith(('.json','.md','.txt','.lean')):continue
    stream=tf.extractfile(m)
    if stream is None:continue
    b=stream.read();where=str(recovery.relative_to(ROOT))+':'+m.name;remember(b,where)
    if m.name.endswith('.json'):
     try:walk(json.loads(b),where)
     except (UnicodeDecodeError,json.JSONDecodeError):pass
 else:fail('recovery_history_missing',path=str(recovery.relative_to(ROOT)))
wanted=set()
for r in reviews.values():
 for k in ['reviewed_source_git_blob','reviewed_original_git_blob','reviewed_source_git_blob_before_correction','incoming_source_git_blob']:
  if r.get(k):wanted.add(r[k])
 for h in r.get('source_identity_history',[]):
  if h.get('reviewed_source_git_blob'):wanted.add(h['reviewed_source_git_blob'])
recovered=[]
for oid in sorted(wanted):
 if oid in known:continue
 try:b=git('cat-file','blob',oid)
 except subprocess.CalledProcessError:b=None
 if b is not None:
  if remember(b,'git:'+oid)!=oid:fail('local_history_blob_mismatch',git_blob=oid)
  continue
 if not a.fetch_missing_history:continue
 if not re.fullmatch(r'[0-9a-f]{40}',oid):fail('invalid_history_object_id',git_blob=oid);continue
 url='https://api.github.com/repos/'+a.github_repository+'/git/blobs/'+oid
 headers={'Accept':'application/vnd.github+json','User-Agent':'P196-scope-audit'}
 token=os.environ.get('GH_TOKEN') or os.environ.get('GITHUB_TOKEN')
 if token:headers['Authorization']='Bearer '+token
 try:
  with urllib.request.urlopen(urllib.request.Request(url,headers=headers),timeout=40) as response:q=json.load(response)
  if q.get('sha')!=oid or q.get('encoding')!='base64':raise ValueError('Unexpected object response')
  b=base64.b64decode(q['content'])
  if blob(b)!=oid:raise ValueError('Git blob identity mismatch')
  remember(b,'GitHub exact blob:'+oid)
  p=OUT/'recovered_historical_sources'/(oid+'.txt');p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
  recovered.append({'git_blob':oid,'sha256':sha(b),'url':url})
 except (urllib.error.URLError,ValueError,KeyError) as e:recovered.append({'git_blob':oid,'url':url,'error':type(e).__name__+': '+str(e)})
hist=[];sourceids=[];unbound=[];evcount=0;eprefs=0
def historical(p,field,oid,expected=None):
 if oid not in known:fail('unavailable_historical_identity',path=p,field=field,git_blob=oid,expected_sha256=expected);return
 item={'path':p,'field':field,'git_blob':oid,'expected_sha256':expected,'actual_sha256':known[oid]['sha256'],'evidence':known[oid]['where']};hist.append(item)
 if expected and expected!=item['actual_sha256']:fail('historical_SHA256_mismatch',**item)
def original_hash(p,revision):
 try:return sha(git('show',revision+':'+p))
 except subprocess.CalledProcessError:return None
for p,r in reviews.items():
 if r['disposition'] not in source_coverage.STATUS_MAP:fail('unknown_disposition',path=p,value=r['disposition'])
 if p not in ids:fail('missing_reviewed_source',path=p);continue
 actual=ids[p];oc=r.get('organizational_correction',{});expected=effective(r);binding=[]
 if expected:
  if expected!=actual['sha256']:fail('current_source_SHA256',path=p,expected=expected,actual=actual['sha256'])
  else:binding.append('explicit effective-current SHA-256')
 if oc.get('corrected_source_sha256') and r.get('source_sha256') and r['source_sha256']!=actual['sha256']:
  rev=oc.get('original_revision') or oc.get('preserves_original_revision') or a.baseline
  h=original_hash(p,rev);item={'path':p,'field':'source_sha256_preserved_original','revision':rev,'expected_sha256':r['source_sha256'],'actual_sha256':h};hist.append(item)
  if h!=r['source_sha256']:fail('preserved_original_SHA256',**item)
 oid=r.get('reviewed_source_git_blob')
 if oid==actual['git_blob']:binding.append('exact current Git blob')
 elif oid:historical(p,'reviewed_source_git_blob',oid)
 if not binding:
  if p in base and base[p]['blob']==actual['git_blob']:binding.append('unchanged exact f022 baseline blob')
  else:unbound.append(p);fail('unbound_current_source',path=p)
 for h in r.get('source_identity_history',[]):historical(p,'source_identity_history',h.get('reviewed_source_git_blob'),h.get('source_sha256'))
 for gf,sf in [('reviewed_original_git_blob','reviewed_original_source_sha256'),('reviewed_source_git_blob_before_correction','reviewed_source_sha256_before_correction'),('incoming_source_git_blob','incoming_source_sha256')]:
  if r.get(gf):historical(p,gf,r[gf],r.get(sf))
 if oc.get('original_source_sha256'):
  rev=oc.get('original_revision') or oc.get('preserves_original_revision') or a.baseline
  h=original_hash(p,rev);item={'path':p,'field':'organizational_correction.original_source_sha256','revision':rev,'expected_sha256':oc['original_source_sha256'],'actual_sha256':h};hist.append(item)
  if h!=oc['original_source_sha256']:fail('correction_original_SHA256',**item)
 packages=list(r.get('packages',[]));rel=r.get('related_registered_results',{})
 related=list(rel) if isinstance(rel,dict) else []
 if isinstance(rel,list):
  for x in rel:
   if isinstance(x,str):related.append(x)
   elif isinstance(x,dict):related.extend(x.get('packages',[]) or [x.get('package') or x.get('project')])
 for k in packages+related:
  if k and k not in registry:fail('unknown_source_package',path=p,package=k)
 allowed={e for k in packages+related if k in registry for e in registry[k].get('endpoints',[])}
 for e in r.get('registered_endpoints',[]):
  eprefs+=1
  if e not in eps:fail('unknown_source_endpoint',path=p,endpoint=e)
  elif e not in allowed:warnings.append({'path':p,'endpoint':e,'declared_packages':packages,'note':'Requires exact reused-support mapping adjudication, not inferred whole-paper coverage.'})
 for e in r.get('evidence',[]):
  evcount+=1
  if not isinstance(e,str):fail('nonstring_evidence',path=p);continue
  target=e.split('#',1)[0]
  if not target.startswith(('http://','https://')) and not (ROOT/target).exists():fail('missing_evidence',path=p,evidence=e)
 sourceids.append({'path':p,**actual,'binding':binding,'disposition':r['disposition']})
for c in clusters:
 for p in c.get('sources',[]):
  if not (ROOT/p).exists():fail('missing_cluster_source',cluster=c['id'],path=p)
 for k in c.get('canonical_packages',[]):
  if k not in registry:fail('unknown_cluster_package',cluster=c['id'],package=k)
navcount=0;external=[];anchors={};navids=[]
for p in NAV:
 if not (ROOT/p).is_file():fail('missing_navigation',path=p);continue
 text=(ROOT/p).read_text();navids.append({'path':p,**ids.get(p,{})})
 for ln,url,kind in check_references.destinations(text):
  parts=urlsplit(url)
  if parts.scheme or parts.netloc:external.append({'source':p,'line':ln,'url':url});continue
  target=((ROOT/p).parent/unquote(parts.path)).resolve() if parts.path else (ROOT/p).resolve();navcount+=1
  if not target.exists():fail('navigation_path',source=p,line=ln,url=url);continue
  if parts.fragment and target.suffix.lower() in {'.md','.markdown','.html','.htm'}:
   if target not in anchors:anchors[target]=check_references.heading_anchors(target.read_text())
   fragment=unquote(parts.fragment)
   if fragment not in anchors[target] and not re.fullmatch(r'L\d+(?:-L\d+)?',fragment):fail('navigation_anchor',source=p,line=ln,url=url)
readme=(ROOT/'README.md').read_text()
current_header=next((line for line in readme.splitlines() if line.startswith('**Current research snapshot')), '')
if chr(96)+a.snapshot[:8]+chr(96) not in current_header:fail('final_navigation_variant_not_installed',path='README.md')
header_counts=re.search(r'\*\*([0-9,]+) active (?:Lean )?modules, ([0-9,]+) (?:registry )?groups',current_header)
if not header_counts or tuple(int(x.replace(',','')) for x in header_counts.groups())!=(a.expected_modules,a.expected_projects):fail('final_navigation_count',path='README.md')
if f'{a.expected_endpoint_entries:,} endpoint registrations' not in current_header or f'{a.expected_inputs:,} mathematical inputs' not in current_header:fail('final_navigation_endpoint_input_counts',path='README.md')
counts={'baseline_paths':len(base),'current_nonignored_paths':len(paths),'physically_present_paths':len(ids),'baseline_retained_paths':len(base)-len(missing),'original_active_modules':len(oldlean),'unchanged_original_active_modules':len(oldlean)-len(changedlean),'current_active_modules':len(active),'original_research_archives':len(archives),'registry_projects':len(registry),'registered_endpoint_entries':epcount,'unique_endpoint_names':len(eps),'curated_sources':len(reviews),'claim_clusters':len(clusters),'evidence_references':evcount,'endpoint_references':eprefs,'historical_identity_checks':len(hist),'navigation_local_links':navcount,'navigation_external_occurrences':len(external),'endpoint_package_mapping_warnings':len(warnings)}
result={'schema':2,'checked_at_utc':datetime.now(timezone.utc).isoformat(),'source_snapshot':a.snapshot,'baseline':a.baseline,'status':'passed' if not errors and not warnings else 'review-required','counts':counts,'errors':errors,'endpoint_package_mapping_warnings':warnings,'baseline_changed_paths':changed,'changed_original_lean':changedlean,'source_identities':sourceids,'historical_identity_checks':hist,'unbound_source_identities':unbound,'navigation_identities':navids,'navigation_external':external,'remote_history_recovery':recovered,'annotation_sha256':sha((ROOT/'docs/catalog/coverage_annotations.json').read_bytes()),'proof_receipt_sha256':sha((ROOT/'docs/audit/lean_ci_verification.json').read_bytes()),'input_manifest_sha256':sha((ROOT/'docs/audit/lean_input_manifest.json').read_bytes()),'proof_preservation_exception':{'path':exception,'sha256':repairsha,'scope':'One previously reviewed upstream implementation repair covered by full755; original literal data and public statement unchanged.'},'limits':['No Lean, solver, original experiment or reproduction run.','The separately validated exact receipt supplies proof acceptance; this script does not replace the composition validator.','Generated catalog freshness, archive-member accounting and external-reference closure remain separate existing gates after regeneration.','Every endpoint/package warning requires exact source adjudication; no inferred whole-paper coverage.']}
(OUT/'all_file_identities.json').write_text(json.dumps(ids,ensure_ascii=False,sort_keys=True)+'\n')
(OUT/'physical_source_audit.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
summary={k:v for k,v in result.items() if k not in {'source_identities','historical_identity_checks','navigation_external','baseline_changed_paths','remote_history_recovery'}}
summary['baseline_changed_path_count']=len(changed);summary['remote_history_recovery_count']=len(recovered)
(OUT/'compact_independent_audit.json').write_text(json.dumps(summary,ensure_ascii=False,indent=2)+'\n')
print(json.dumps(summary,ensure_ascii=False,indent=2))
raise SystemExit(0 if result['status']=='passed' else 1)
