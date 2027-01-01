#!/usr/bin/env python3
"""Independent payload/catalog audit; standard library only, no Lean execution."""
import argparse,bz2,collections,csv,gzip,hashlib,io,json,lzma,os,re,stat,subprocess,tarfile,time,zipfile
from pathlib import Path
from registry_fragments import RegistryError, decode_registry, fragment_paths, parse_fragment
from physical_migration import DEFAULT_MANIFEST, load_migration
from check_documentation_language import english_registry_document
from catalog_source_payload import read_source_catalog
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--root',default='.')
ap.add_argument('--output',required=True)
a=ap.parse_args()
root=Path(a.root).resolve();out=Path(a.output).resolve()
if out==root or root in out.parents:raise SystemExit('Output must be outside repository')
started=time.monotonic();errors=[];counts=collections.Counter()
GENERATED=set('docs/catalog/files.csv docs/catalog/sources.json.gz docs/catalog/projects.json docs/catalog/archives.csv.gz docs/catalog/duplicates.json docs/catalog/summary.json docs/catalog/audits.json docs/catalog/endpoints.csv docs/RESEARCH_INDEX.md docs/DRAFT_INDEX.md docs/FORMALIZATION_BACKLOG.md docs/FILE_INDEX.md docs/ARCHIVE_CONTENTS.md docs/COMPUTATION_INDEX.md'.split())
COMPRESSED=('.zip','.whl','.jar','.tgz','.tar.gz','.tbz','.tbz2','.tar.bz2','.txz','.tar.xz','.tar','.gz','.bz2','.xz')
def digest(b):return hashlib.sha256(b).hexdigest()
def check(ok,kind,**d):
 if not ok:errors.append(dict(kind=kind,**d))
def readj(p):return json.loads((root/p).read_text())
def readcsv(p,z=False):
 with (gzip.open if z else open)(root/p,'rt',encoding='utf-8',newline='') as f:return list(csv.DictReader(f))
migration=load_migration(root)
if migration.present:
 for error in migration.validate():check(False,'physical-migration-validation',detail=error)
csv.field_size_limit(32*1024*1024)
paths={p.decode() for p in subprocess.check_output(['git','ls-files','--cached','--others','--exclude-standard','-z'],cwd=root).split(b'\0') if p}
paths-={p.decode() for p in subprocess.check_output(['git','ls-files','--deleted','-z'],cwd=root).split(b'\0') if p}
rows=readcsv('docs/catalog/files.csv');files={r['path']:r for r in rows}
check(len(files)==len(rows),'duplicate-file-row')
check(set(files)==paths,'file-inventory-set',missing=sorted(paths-set(files)),extra=sorted(set(files)-paths))
check(GENERATED<=paths,'missing-generated-output',missing=sorted(GENERATED-paths))
ids={};byhash=collections.defaultdict(list);fp=hashlib.sha256()
for p in sorted(paths):
 f=root/p
 if not f.is_file() and not f.is_symlink():check(False,'missing-current-file',path=p);continue
 b=os.readlink(f).encode() if f.is_symlink() else f.read_bytes()
 h=digest(b);ids[p]={'sha256':h,'bytes':len(b)};counts['all_file_bytes']+=len(b)
 if p not in files:continue
 r=files[p]
 if p in GENERATED:
  check(r['sha256']=='' and r['bytes']=='','generated-self-reference',path=p)
  check(r['entry_type']=='generated','generated-entry-type',path=p)
  continue
 if p==DEFAULT_MANIFEST:
  check(r['sha256']=='','migration-binding-self-reference',path=p)
  check(r['bytes']==str(len(b)),'migration-binding-size',path=p)
  check(r['entry_type']=='generated-input-binding','migration-binding-entry-type',path=p)
  check(r['kind']=='generated-input-binding' and r['evidence_status']=='migration-input-binding-metadata','migration-binding-classification',path=p)
  counts['input_binding_metadata_validated']+=1
  continue
 check(r['sha256']==h,'file-sha256',path=p)
 check(r['bytes']==str(len(b)),'file-size',path=p)
 check(r['entry_type']==('symlink' if f.is_symlink() else 'file'),'file-entry-type',path=p)
 byhash[h].append(p);fp.update((p+'\0'+h+'\0').encode());counts['nongenerated_files_rehashed']+=1
summary=readj('docs/catalog/summary.json')
check(summary['source_tree_fingerprint']==fp.hexdigest(),'aggregate-source-fingerprint')
sources=json.loads(read_source_catalog(root/'docs/catalog/sources.json.gz').decode('utf-8'));source_by_path={s['path']:s for s in sources}
reviewed_logs={migration.resolve(p) for p in readj(migration.resolve('docs/catalog/coverage_annotations.json')).get('reviewed_sources',{}) if p.endswith('.log')}
source_paths={p for p in paths-GENERATED if (Path(p).suffix.lower() in {'.md','.rst','.tex','.txt','.pdf'} or p in reviewed_logs) and (root/p).is_file() and not (root/p).is_symlink()}
check(reviewed_logs<=source_paths,'missing-reviewed-log',missing=sorted(reviewed_logs-source_paths))
check(len(source_by_path)==len(sources),'duplicate-source-row')
check(set(source_by_path)==source_paths,'source-inventory-set',missing=sorted(source_paths-set(source_by_path)),extra=sorted(set(source_by_path)-source_paths))
for p,r in source_by_path.items():
 check(p in ids and r['source_sha256']==ids[p]['sha256'],'source-original-byte-identity',path=p)
 check(bool(r.get('status')) and bool(r.get('classification_basis')),'missing-source-classification',path=p)
registry={};origins={};presentations={}
parts=[('lean/registry.json',decode_registry((root/'lean/registry.json').read_text(),'lean/registry.json')['projects'])]
try:
 for p in fragment_paths(root/'lean/registry.d'):
  name,entry=parse_fragment(p.read_text(),p)
  parts.append((p.relative_to(root).as_posix(),{name:entry}))
except RegistryError as error:
 check(False,'invalid-registry-fragment',detail=str(error))
for p,entries in parts:
 try:
  raw_document={'projects':entries} if p=='lean/registry.json' else entries
  display_document=english_registry_document(root,p,raw_document)
  display_entries=display_document['projects'] if p=='lean/registry.json' else display_document
 except (OSError,UnicodeError,ValueError) as error:
  check(False,'invalid-registry-presentation',path=p,detail=str(error))
  display_entries=entries
 for name,v in entries.items():
  check(name not in registry,'duplicate-registry-group',group=name);registry[name]=v;origins[name]=p
  presentations[name]=display_entries[name]
projects=readj('docs/catalog/projects.json');project_rows={p['name']:p for p in projects}
check(len(project_rows)==len(projects),'duplicate-project-row')
check(set(project_rows)==set(registry),'project-inventory-set')
owners=collections.defaultdict(set);epowners=collections.defaultdict(set)
for name,v in registry.items():
 for m in v['modules']:owners['lean/'+m.replace('.','/')+'.lean'].add(name)
 for e in v['endpoints']:epowners[e].add(name)
 if name not in project_rows:continue
 row=project_rows[name];presentation=presentations[name]
 check(row.get('scope','')==presentation.get('scope',''),'project-original-field',group=name,field='scope')
 for key in ('roots','modules','endpoints'):
  check(row.get(key)==v.get(key),'project-original-field',group=name,field=key)
 for key,default in [('endpoint_modules',{}),('claims',[])]:
  check(row.get(key,default)==v.get(key,default),'project-original-field',group=name,field=key)
 expected_origin=v.get('origin',{})
 if isinstance(expected_origin,dict) and 'status' in expected_origin:
  expected_origin={**expected_origin,'status':presentation.get('origin',{}).get('status')}
 check(row.get('origin',{})==expected_origin,'project-original-field',group=name,field='origin')
 check(row['registry']==origins[name],'project-registry-provenance',group=name)
 origin=Path(origins[name])
 if origin.parts[:2]==('lean','registry.d'):
  label=re.sub(r'([A-Z]+)([A-Z][a-z])',r'\1 \2',origin.stem)
  label=re.sub(r'([a-z0-9])([A-Z])',r'\1 \2',label)
  label=' '.join(re.sub(r'[-_]+',' ',label).split())
  label=label[:1].upper()+label[1:]
  subject='/'.join(origin.parts[2:-1])
 else:
  label=' '.join(str(presentation.get('title') or name).split());subject=''
 check(row.get('display_name')==label,'project-display-name',group=name)
 check(row.get('subject')==subject,'project-subject',group=name)
 check(row.get('citation_anchor')==re.sub(r'[^a-z0-9_-]','',name.lower()),'project-citation-identity',group=name)
 check(row.get('title')==(presentation.get('title') or label),'project-title',group=name)
 check(row.get('status')==('registered-draft' if v.get('draft') else 'registered-result'),'project-status',group=name)
 check(row.get('draft',False)==bool(v.get('draft')),'project-draft-status',group=name)
active={p for p in paths if p.startswith('lean/') and p.endswith('.lean')}
excluded_lean={p for p in paths if p.endswith('.lean')}-active
for p in sorted(excluded_lean):
 if p not in files:continue
 check(files[p]['kind']=='unverified-lean-source','excluded-lean-kind',path=p)
 check(files[p]['evidence_status']=='unverified-lean-source','excluded-lean-evidence',path=p)
 check(files[p]['registered_projects']=='','excluded-lean-ownership',path=p)
check(set(owners)==active,'active-lean-ownership',unregistered=sorted(active-set(owners)),absent=sorted(set(owners)-active))
for p,groups in owners.items():
 if p in files:check(files[p]['registered_projects'].split(';')==sorted(groups),'file-project-ownership',path=p)
endpoints=readcsv('docs/catalog/endpoints.csv');ep_rows={e['endpoint']:e for e in endpoints}
check(len(ep_rows)==len(endpoints),'duplicate-endpoint-row')
check(set(ep_rows)==set(epowners),'endpoint-inventory-set')
for e,groups in epowners.items():
 if e not in ep_rows:continue
 expected={'registered_projects':sorted(groups),'declared_definition_modules':sorted({registry[g]['endpoint_modules'][e] for g in groups if e in registry[g].get('endpoint_modules',{})}),'entry_modules':sorted({m for g in groups for m in registry[g]['roots']}),'registries':sorted({origins[g] for g in groups})}
 for k,v in expected.items():check(ep_rows[e][k]==';'.join(v),'endpoint-index-field',endpoint=e,field=k)
audit_rows={}
for s in sources:
 for r in s.get('audit_rows',[]):
  check(r['id'] not in audit_rows or audit_rows[r['id']]==r,'statement-audit-conflict',identity=r['id']);audit_rows[r['id']]=r
check(readj('docs/catalog/audits.json')==sorted(audit_rows.values(),key=lambda r:(r['audit'],r['line'])),'statement-audit-inventory')


raw_audit_rows={}
def table_cells(line):
 parts=[''];tick=chr(96)
 pattern=tick+'[^'+tick+']*'+tick+r'|\\.|[^|'+tick+r'\\]+|.'
 for token in re.findall(pattern,line.strip().strip('|')):
  if token=='|':parts.append('')
  else:parts[-1]+=token
 return [v.strip() for v in parts]
def clean(v):return re.sub(r'\s+',' ',v).strip()
# Statement-table headers exclude cluster summaries and registry-count tables.
for original_audit in ['reports/PaperProofCoverage.md','reports/PaperProofLegacyAudit.md','reports/PaperProofRecentAudit.md','reports/PaperProofAutomatonAudit.md']:
 audit_name=migration.resolve(original_audit)
 inside=False;section=''
 for number,line in enumerate((root/audit_name).read_text().splitlines(),1):
  if line.startswith('#'):section=line.lstrip('# ').strip()
  if not line.startswith('|'):inside=False;continue
  cells=table_cells(line)
  if cells[0].casefold() in {'source','source statement','source result','source and paper claims','candidate source'}:
   inside=True;continue
  if not inside or all(re.fullmatch(r':?-+:?',c.replace(' ','')) for c in cells):continue
  identity=audit_name+':'+str(number)
  if original_audit.endswith('RecentAudit.md') and len(cells)>=4:statement,mapping,qualification=cells[1],cells[2],' | '.join(cells[3:])
  elif original_audit.endswith('AutomatonAudit.md') and len(cells)>=3:statement,mapping,qualification=cells[1],cells[2],' | '.join(cells[3:])
  else:statement,mapping,qualification=cells[0],cells[1],' | '.join(cells[2:])
  raw_audit_rows[identity]={'audit':audit_name,'line':number,'section':section,'source_label':clean(cells[0]),'statement':clean(statement),'mapping':clean(mapping),'qualification':clean(qualification),'cells':cells}
check(set(raw_audit_rows)==set(audit_rows),'raw-statement-table-coverage',missing=sorted(set(raw_audit_rows)-set(audit_rows)),extra=sorted(set(audit_rows)-set(raw_audit_rows)))
for identity,raw_row in raw_audit_rows.items():
 if identity not in audit_rows:continue
 for field,value in raw_row.items():check(audit_rows[identity][field]==value,'raw-statement-field',identity=identity,field=field)
counts['raw_statement_rows_checked']=len(raw_audit_rows)

archive_rows=readcsv('docs/catalog/archives.csv.gz',True);archive={r['member_id']:r for r in archive_rows}
check(len(archive)==len(archive_rows),'duplicate-archive-member-id')
seen=set();archive_paths={p for p in paths-GENERATED if p.lower().endswith(COMPRESSED) and not (root/p).is_symlink()}
check(set(summary['archive_paths'])==archive_paths,'archive-path-inventory')
ordinals=collections.Counter();types=collections.Counter();duplicate_members=collections.defaultdict(list)
def visit(top,name,payload,container,depth=0):
 if depth>8:raise ValueError('Excessive archive nesting: '+top)
 occurrences=collections.Counter()
 def member(label,raw=b'',kind='file',link=''):
  occurrences[label]+=1;ordinals[top]+=1
  identity=json.dumps([top,ordinals[top]],ensure_ascii=False,separators=(',',':'));seen.add(identity)
  h=digest(raw) if kind=='file' else ''
  expected={'archive':top,'archive_sha256':ids[top]['sha256'],'container':container,'member':label,'occurrence':str(occurrences[label]),'entry_type':kind,'bytes':str(len(raw) if kind=='file' else 0),'sha256':h,'kind':'lean-source' if kind=='file' and label.endswith('.lean') else 'archive-material','link_target':link,'identical_active_files':';'.join(byhash.get(h,[]))}
  row=archive.get(identity);check(row is not None,'missing-archive-member',identity=identity)
  if row:
   for field,v in expected.items():check(row[field]==v,'archive-member-field',identity=identity,field=field)
  if h:duplicate_members[h].append(((top,container,label,occurrences[label]),{'archive':top,'member':label,'member_id':identity}))
  types[kind]+=1
  if kind=='file':
   counts['archive_payload_bytes_rehashed']+=len(raw);counts['archive_lean_members']+=int(label.endswith('.lean'))
   if label.lower().endswith(COMPRESSED):visit(top,label,raw,identity,depth+1)
 lower=name.lower()
 if lower.endswith(('.zip','.whl','.jar')):
  with zipfile.ZipFile(io.BytesIO(payload)) as z:
   for info in z.infolist():
    mode=stat.S_IFMT(info.external_attr>>16)
    if info.is_dir():member(info.filename,kind='directory')
    elif mode==stat.S_IFLNK:member(info.filename,kind='symlink',link=z.read(info).decode('utf-8','replace'))
    else:member(info.filename,z.read(info))
 elif lower.endswith(('.tar','.tgz','.tar.gz','.tbz','.tbz2','.tar.bz2','.txz','.tar.xz')):
  with tarfile.open(fileobj=io.BytesIO(payload),mode='r|*') as t:
   for info in t:
    if info.isfile():
     stream=t.extractfile(info)
     if stream is None:raise ValueError('Archive member lacks payload: '+info.name)
     member(info.name,stream.read())
    else:member(info.name,kind='directory' if info.isdir() else 'symlink' if info.issym() else 'hardlink' if info.islnk() else 'special',link=info.linkname)
 else:
  suffix,decode=next((s,f) for s,f in (('.gz',gzip.decompress),('.bz2',bz2.decompress),('.xz',lzma.decompress)) if lower.endswith(s))
  member(Path(name).name[:-len(suffix)],decode(payload))
for p in sorted(archive_paths):
 print('Rehash archive payloads:',p,flush=True);visit(p,p,(root/p).read_bytes(),p)
check(seen==set(archive),'archive-member-coverage',extra=sorted(set(archive)-seen),missing=sorted(seen-set(archive)))

expected_duplicates=[]
for h in sorted(set(byhash)|set(duplicate_members)):
 current=sorted(byhash.get(h,[]));stored=[v for _,v in sorted(duplicate_members.get(h,[]),key=lambda p:p[0])]
 if len(current)+len(stored)>1:
  expected_duplicates.append({'sha256':h,'canonical':min(current,key=lambda p:(p.count('/'),p)) if current else stored[0],'paths':current,'archive_members':stored,'meaning':'Exact bytes only; separate run/release provenance is retained.'})
check(readj('docs/catalog/duplicates.json')==expected_duplicates,'duplicate-inventory')
current_duplicates=[d for d in expected_duplicates if len(d['paths'])>1]
duplicate_counts={'exact_duplicate_groups':len(expected_duplicates),'current_exact_duplicate_groups':len(current_duplicates),'current_extra_exact_copies':sum(len(d['paths'])-1 for d in current_duplicates),'current_duplicate_prose_groups':sum(sum(Path(p).suffix.lower() in {'.md','.rst','.tex','.pdf'} for p in d['paths'])>1 for d in current_duplicates)}
for field,value in duplicate_counts.items():check(summary[field]==value,'duplicate-summary-count',field=field)
counts.update(duplicate_counts)

calculated={'all_accounted_files':len(paths),'source_files':len(paths-GENERATED),'generated_indexes':len(GENERATED),'source_documents':len(sources),'registered_projects':len(registry),'active_lean_modules':len(active),'excluded_lean_sources':len(excluded_lean),'endpoint_registrations_including_shared':sum(len(r['endpoints']) for r in registry.values()),'unique_endpoint_names':len(epowners),'statement_audit_rows':len(audit_rows),'archive_files':len(archive_paths),'archive_members':len(seen),'archive_file_members':types['file'],'archive_lean_members':counts['archive_lean_members']}
for k,v in calculated.items():check(summary[k]==v,'summary-count',field=k,expected=v,recorded=summary.get(k))
check(summary['archive_member_type_counts']==dict(sorted(types.items())),'archive-type-counts')
result={'schema':1,'status':'passed' if not errors else 'failed','independence':'Independent payload and ledger comparisons; shared registry schema, physical-migration readers, and validated English presentation reader; no catalog generator imported.','counts':{**calculated,**dict(counts)},'source_tree_fingerprint':fp.hexdigest(),'errors':errors,'elapsed_seconds':round(time.monotonic()-started,3),'scope':'Every current file, source document, exported registry mapping, endpoint row, original statement-table row, exact-duplicate group, and recursively compressed member payload. The canonical migration map is inventoried and fully validated without feeding its own generated-catalog bindings back into the aggregate fingerprint.','limits':['No Lean, solver, experiment, network retrieval or mathematical proof executed.','Lean import parsing and claim interpretation remain separate canonical verification and curated-source gates.','Classification text is required; its mathematical adequacy is reviewed separately.']}
out.parent.mkdir(parents=True,exist_ok=True);out.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
print(json.dumps(result,indent=2,sort_keys=True))
raise SystemExit(0 if not errors else 1)
