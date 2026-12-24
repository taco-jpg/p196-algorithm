#!/usr/bin/env python3
"""Inventory and deterministically compact an already checked saved LRAT; no search."""
from pathlib import Path, PurePosixPath
from collections import Counter
import argparse, base64, datetime, gzip, hashlib, json, os, re, resource, shutil, struct, sys, urllib.error, urllib.request, zipfile

ARTIFACT=17767964956
ARTIFACT_BYTES=237602505
ARTIFACT_SHA='96cd630629daf5b1c3204d6563c84847b7bfe94bc86826baf07d2167ff24370a'
QUERY_SHA='37663ca7961bf8a9ac5fd29608278004fa0cd2da7c6eb868a5b47961246b8372'
CNF_SHA='a0142e97eedee670fbbf2b022352110c0895ca67c4e6f26f85b1c2c6a09d8eb8'
CORE_SHA='ec37f66ef438a7107c1a7351d227f002d11b42277239274bf39efb08170fb0fa'
LRAT_SHA='1214f16d549d3ee3e9ed00fb9613b0f2bc7ab37c33584578439d49a69108ae24'
BRANCH='research/41ada-direct22-proof-readback'
PUBLISH='reproduction/actual196_saved_direct22_41ada/extraction/results'
def need(ok,msg):
 if not ok:raise ValueError(msg)
def sha(path):
 h=hashlib.sha256()
 with Path(path).open('rb') as f:
  for b in iter(lambda:f.read(1<<20),b''):h.update(b)
 return h.hexdigest()
def put(path,value):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open('x') as f:json.dump(value,f,indent=2);f.write('\n')
def meta(path):return dict(bytes=path.stat().st_size,sha256=sha(path))
def scalar(token):
 need(re.fullmatch(r'-?[0-9]+',token) is not None and len(token)<24,'Invalid LRAT integer')
 return int(token)
def token_stream(path):
 with path.open('r',encoding='ascii',newline='') as f:
  tail=''
  while True:
   chunk=f.read(1<<20)
   if not chunk:break
   raw=tail+chunk;parts=raw.split()
   if raw[-1].isspace():tail=''
   else:tail=parts.pop()
   need(len(tail)<128,'Oversized LRAT token')
   yield from parts
  if tail:yield tail
def zero_list(tokens):
 for raw in tokens:
  value=scalar(raw)
  if value==0:return
  yield value
 raise ValueError('Truncated zero-terminated LRAT record')
def records(path):
 tokens=iter(token_stream(path))
 for raw in tokens:
  ident=scalar(raw);need(ident>=0,'Negative LRAT record ID')
  marker=next(tokens,None);need(marker is not None,'Truncated LRAT record')
  if marker=='d':
   yield ident,'delete',[],zero_list(tokens)
  else:
   first=scalar(marker);clause=[] if first==0 else [first]+list(zero_list(tokens))
   yield ident,'add',clause,zero_list(tokens)
def tautology(clause):
 s=set(clause)
 return any(-literal in s for literal in s)
def census(path,initial_count):
 refs=set();variables=set();last=initial_count;adds=deletes=deleted=rat=hint_count=taut=duplicate_literals=0
 empty=[];learned_ids=[]
 for ident,kind,clause,hints in records(path):
  if kind=='delete':
   deletes+=1
   for target in hints:need(target>0,'Negative deletion ID');deleted+=1
   continue
  need(ident>last,'LRAT learned IDs are not increasing');last=ident;adds+=1;learned_ids.append(ident)
  need(all(0<abs(x)<2**31 for x in clause),'Invalid proof literal')
  variables.update(abs(x) for x in clause)
  taut+=tautology(clause);duplicate_literals+=len(clause)-len(set(clause))
  negative=False
  for hint in hints:
   need(0<abs(hint)<ident,'A hint is not a strictly earlier positive clause identity')
   hint_count+=1;negative=negative or hint<0
   if abs(hint)<=initial_count:refs.add(abs(hint))
  rat+=negative
  if not clause:empty.append(ident)
 need(bool(empty),'Saved LRAT has no empty addition')
 result=dict(status='SAVED_LRAT_SYNTACTIC_CENSUS',additions=adds,deletion_records=deletes,
  deleted_ids=deleted,hints=hint_count,rat_additions=rat,empty_addition_ids=empty,
  learned_tautologies=taut,duplicate_learned_literals=duplicate_literals,
  referenced_initial_clauses=len(refs),proof_variables=len(variables),last_id=last)
 return result,sorted(refs),variables,learned_ids
def dimacs(path):
 header=None;clauses=[];current=[]
 with path.open() as f:
  for line in f:
   if not line.strip() or line.startswith('c'):continue
   if line.startswith('p'):
    bits=line.split();need(len(bits)==4 and bits[:2]==['p','cnf'] and header is None,'Bad DIMACS header')
    header=(int(bits[2]),int(bits[3]));continue
   for token in line.split():
    value=int(token)
    if value==0:clauses.append(current);current=[]
    else:current.append(value)
 need(header is not None and not current and len(clauses)==header[1],'Bad DIMACS clause count')
 return header,clauses

def inventory_inputs(archive,output):
 need(archive.stat().st_size==ARTIFACT_BYTES and sha(archive)==ARTIFACT_SHA,'Exact checked-readback artifact differs')
 needed=['artifact_readback.json','proof_check_result.json','native_proof_structure.json','zip_readback.json',
  'empty_directory_restoration.json','work/query.cnf','work/query.offsets.u64','work/variables.jsonl.gz',
  'proof_check/core.cnf','proof_check/core.lrat','proof_check/checker.stdout.log','proof_check/checker.stderr.log',
  'proof_check/compile.stderr.log','proof_check/controls.json']
 extracted=output/'inputs';extracted.mkdir();members=[]
 with zipfile.ZipFile(archive) as z:
  names=z.namelist();need(len(names)==len(set(names)),'Repeated ZIP member')
  need(z.testzip() is None,'Readback ZIP CRC failed')
  for item in z.infolist():
   p=PurePosixPath(item.filename)
   need(not p.is_absolute() and '..' not in p.parts and '\\' not in item.filename,'Unsafe ZIP member')
   members.append(dict(path=item.filename,bytes=item.file_size,crc=item.CRC))
  record_names=[name.split('/direct22-readback/',1)[1] for name in names if '/direct22-readback/records/' in name]
  for suffix in needed+record_names:
   matches=[name for name in names if name.endswith('/direct22-readback/'+suffix)]
   need(len(matches)==1,'Required exact output is missing/ambiguous: '+suffix)
   path=extracted/suffix;path.parent.mkdir(parents=True,exist_ok=True)
   with z.open(matches[0]) as src,path.open('xb') as dest:shutil.copyfileobj(src,dest,1<<20)
 put(output/'readback_artifact_inventory.json',dict(status='PASS_EXACT_COMPLETED_READBACK_ZIP_AND_CRC',
  artifact_id=ARTIFACT,bytes=ARTIFACT_BYTES,sha256=ARTIFACT_SHA,members=members,no_query_or_proof_check_repeated=True))
 audit=json.loads((extracted/'artifact_readback.json').read_text())
 checked=json.loads((extracted/'proof_check_result.json').read_text())
 need(audit['status']=='PASS_EXACT_ZIP_CRC_SOURCE_ENCODING_PROOF_BINDING_AND_TERMINAL_AUDIT'
  and audit['terminal']['query_sha256']==QUERY_SHA and audit['terminal']['total_clauses']==19994756
  and audit['terminal']['total_variables']==355392,'Original readback identity differs')
 need(checked['status']=='COMPUTED_DRAT_PASS_UNFORMALIZED' and checked['exit_code']==0 and checked['exact_verified_line'] is True,
  'No completed independent proof check')
 need(sha(extracted/'work/query.cnf')==CNF_SHA==audit['cnf']['sha256'],'Exact DIMACS differs')
 need(sha(extracted/'work/query.offsets.u64')==audit['offsets_sha256'],'Exact index differs')
 need(sha(extracted/'work/variables.jsonl.gz')==audit['variables_sha256'],'Exact variable mapping differs')
 need(sha(extracted/'proof_check/core.cnf')==CORE_SHA==checked['artifacts']['core.cnf']['sha256'],'Exact extracted core differs')
 need(sha(extracted/'proof_check/core.lrat')==LRAT_SHA==checked['artifacts']['core.lrat']['sha256'],'Exact extracted LRAT differs')
 return extracted,audit,checked

def selected_clauses(inputs,ids,audit):
 path=inputs/'work/query.cnf';index=inputs/'work/query.offsets.u64'
 need(index.stat().st_size==8*audit['terminal']['total_clauses'],'Index length differs')
 rows=[];variables=set();families=Counter()
 with path.open('rb') as f,index.open('rb') as offsets:
  need(f.readline().decode().split()==['p','cnf','355392','19994756'],'DIMACS header differs')
  for original in ids:
   offsets.seek(8*(original-1));raw=offsets.read(8);need(len(raw)==8,'Missing clause index')
   position=struct.unpack('<Q',raw)[0];f.seek(position);line=f.readline()
   need(line.endswith(b'\n'),'Truncated selected clause')
   tokens=[int(x) for x in line.split()];need(tokens and tokens[-1]==0 and all(tokens[:-1]),'Bad selected clause')
   literals=tokens[:-1];variables.update(abs(x) for x in literals)
   family=next((r['name'] for r in audit['source_families'] if r['first']<=original<=r['last']),None)
   need(family is not None,'Unclassified original clause')
   families[family]+=1;rows.append(dict(original_id=original,source_family=family,literals=literals))
 return rows,variables,dict(families)

def write_rebased(inputs,output,rows,proof_vars,learned_ids):
 initial_vars={abs(x) for row in rows for x in row['literals']}
 # Proof-only variables precede original core variables, so CNF.maxVar also bounds the proof.
 variable_ids=sorted(proof_vars-initial_vars)+sorted(initial_vars)
 need(len(variable_ids)==len(set(variable_ids)),'Repeated compact variable')
 variable_map={old:i+1 for i,old in enumerate(variable_ids)}
 clause_map={row['original_id']:i+1 for i,row in enumerate(rows)}
 def literal(x):return variable_map[abs(x)]*(1 if x>0 else -1)
 def hint(x):
  need(abs(x) in clause_map,'Unmapped LRAT dependency')
  return clause_map[abs(x)]*(1 if x>0 else -1)
 core=output/'rebased_core.cnf'
 with core.open('x') as f:
  f.write('p cnf %d %d\n'%(len(variable_ids),len(rows)))
  for i,row in enumerate(rows):
   row['compact_id']=i+1;row['compact_literals']=[literal(x) for x in row['literals']]
   f.write(' '.join(map(str,row['compact_literals']))+(' ' if row['literals'] else '')+'0\n')
 outpath=output/'rebased_core.lrat';written_adds=written_deletes=dropped_deletes=kept_deletes=0
 with outpath.open('x') as f:
  for ident,kind,clause,hints in records(inputs/'proof_check/core.lrat'):
   if kind=='delete':
    selected=[]
    for target in hints:
     if target in clause_map:selected.append(clause_map[target]);kept_deletes+=1
     else:dropped_deletes+=1
    if selected:
     f.write(str(len(rows)+written_adds)+' d '+' '.join(map(str,selected))+' 0\n');written_deletes+=1
    continue
   need(ident not in clause_map and ident==learned_ids[written_adds],'Learned identity order differs')
   new_id=len(rows)+written_adds+1
   converted_clause=[literal(x) for x in clause];converted_hints=[hint(x) for x in hints]
   f.write(str(new_id)+' '+(' '.join(map(str,converted_clause))+' ' if converted_clause else '')+'0 ')
   f.write((' '.join(map(str,converted_hints))+' ' if converted_hints else '')+'0\n')
   clause_map[ident]=new_id;written_adds+=1
 need(written_adds==len(learned_ids),'A learned addition was omitted')
 mapping=dict(schema='p196-exact-lrat-compaction-map-v1',
  initial_clause_ids=[row['original_id'] for row in rows],learned_clause_ids=learned_ids,
  compact_variable_to_original_DIMACS=variable_ids,
  convention='List index0 corresponds to compact ID1. Initial and every retained learned clause use dense consecutive IDs.',
  lean_convention='CNF Nat variables are compact DIMACS absolute literal minus1; IntAction uses signed1-based compact DIMACS.',
  proof_only_original_variables=sorted(proof_vars-initial_vars),
  no_original_clause_or_learned_action_literal_is_changed_except_bijective_variable_relabeling=True,
  learned_additions_retained=written_adds,deletion_records_written=written_deletes,
  absent_deletion_targets_omitted=dropped_deletes,present_deletion_targets_retained=kept_deletes,
  semantic_proof_not_yet_kernel_checked=True)
 put(output/'compaction_map.json',mapping)
 return mapping

def variable_inventory(inputs,variable_ids,core_ids):
 wanted=set(variable_ids);core=set(core_ids);found={};total=0
 with gzip.open(inputs/'work/variables.jsonl.gz','rt') as f:
  for line in f:
   ident,key=json.loads(line);total+=1;need(ident==total,'Original variable enumeration gap')
   if ident in wanted:found[ident]=key
 need(total==355392,'Original variable enumeration count differs')
 families=Counter();core_families=Counter();examples={}
 for old in variable_ids:
  key=found.get(old,['proof_only_outside_query',old]);tag=key[0] if isinstance(key,list) and key else str(type(key))
  families[str(tag)]+=1
  if old in core:core_families[str(tag)]+=1
  examples.setdefault(str(tag),[])
  if len(examples[str(tag)])<12:examples[str(tag)].append(dict(original_id=old,key=key))
 return dict(original_query_variables=total,compact_variables=len(variable_ids),
  variable_family_counts=dict(families),initial_core_variable_family_counts=dict(core_families),
  examples=examples,variables=[dict(compact_id=i+1,original_id=old,key=found.get(old,['proof_only_outside_query',old]))
   for i,old in enumerate(variable_ids)])

def publish_results(output):
 token=os.environ.pop('P196_PUBLISH_TOKEN',None);need(bool(token),'Missing owned-branch publication token')
 def api(path,value=None,method=None):
  request=urllib.request.Request('https://api.github.com/repos/taco-jpg/p196-algorithm/'+path,
   data=None if value is None else json.dumps(value).encode(),method=method or ('GET' if value is None else 'POST'),
   headers={'Authorization':'Bearer '+token,'Accept':'application/vnd.github+json','Content-Type':'application/json',
    'X-GitHub-Api-Version':'2022-11-28'})
  with urllib.request.urlopen(request,timeout=90) as response:return json.load(response)
 head=os.environ['GITHUB_SHA'];need(os.environ['GITHUB_REF_NAME']==BRANCH,'Wrong publication branch')
 need(api('git/ref/heads/'+BRANCH)['object']['sha']==head,'Owned branch advanced during extraction')
 commit=api('git/commits/'+head);tree=[];published=[];artifact_only=[]
 candidates=[p for p in output.rglob('*') if p.is_file() and 'inputs' not in p.relative_to(output).parts]
 for path in sorted(candidates):
  rel=path.relative_to(output).as_posix();info=dict(path=rel,**meta(path))
  if path.stat().st_size>8*1024**2:artifact_only.append(info);continue
  raw=path.read_bytes();created=api('git/blobs',dict(content=base64.b64encode(raw).decode(),encoding='base64'))
  tree.append(dict(path=PUBLISH+'/'+rel,mode='100644',type='blob',sha=created['sha']))
  published.append(dict(info,git_blob=created['sha']))
 manifest=dict(status='EXACT_EXTRACTION_PAYLOAD_PINNED',source_commit=head,
  native_readback_artifact=ARTIFACT,native_readback_sha256=ARTIFACT_SHA,published_files=published,
  artifact_only_files=artifact_only,artifact_run=int(os.environ['GITHUB_RUN_ID']),
  native_solver_calls=0,proof_checker_replays=0,lean_verified=False)
 raw=(json.dumps(manifest,indent=2)+'\n').encode()
 b=api('git/blobs',dict(content=base64.b64encode(raw).decode(),encoding='base64'))
 tree.append(dict(path=PUBLISH+'/payload_manifest.json',mode='100644',type='blob',sha=b['sha']))
 made=api('git/trees',dict(base_tree=commit['tree']['sha'],tree=tree))
 new=api('git/commits',dict(message='Preserve exact22 proof receipts and deterministic core/LRAT compaction',
  tree=made['sha'],parents=[head]))
 need(api('git/ref/heads/'+BRANCH)['object']['sha']==head,'Owned branch changed before publication')
 api('git/refs/heads/'+BRANCH,dict(sha=new['sha'],force=False),method='PATCH')
 need(api('git/ref/heads/'+BRANCH)['object']['sha']==new['sha'],'Publication readback differs')
 put(output/'publication_result.json',dict(status='PUBLISHED_OWNED_ANALYSIS_BRANCH_WITHOUT_MAIN_UPDATE',
  commit=new['sha'],tree=made['sha'],published_files=len(published),artifact_only_files=artifact_only,
  manifest_git_blob=b['sha'],native_solver_calls=0,proof_checker_replays=0,lean_verified=False))
 return new['sha']

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--artifact',type=Path,required=True)
 ap.add_argument('--output',type=Path,required=True);ap.add_argument('--publish',action='store_true');a=ap.parse_args()
 need(__debug__,'Assertions required');resource.setrlimit(resource.RLIMIT_AS,(4*1024**3,)*2)
 output=a.output.resolve();output.mkdir(parents=True,exist_ok=False)
 try:
  inputs,audit,checked=inventory_inputs(a.artifact,output);original_count=audit['terminal']['total_clauses']
  counts,initial_ids,proof_vars,learned_ids=census(inputs/'proof_check/core.lrat',original_count)
  put(output/'lrat_census.json',counts)
  rows,initial_vars,families=selected_clauses(inputs,initial_ids,audit)
  header,printed_core=dimacs(inputs/'proof_check/core.cnf')
  norm=lambda clause:tuple(sorted(set(clause)))
  printed_counter=Counter(norm(c) for c in printed_core);selected_counter=Counter(norm(row['literals']) for row in rows)
  initial_tautologies=sum(tautology(row['literals']) for row in rows)
  mapping=write_rebased(inputs,output,rows,proof_vars,learned_ids)
  variables=variable_inventory(inputs,mapping['compact_variable_to_original_DIMACS'],initial_vars)
  put(output/'core_variables.json',variables)
  put(output/'core_clauses.json',dict(schema='p196-exact-selected-initial-clauses-v1',query_sha256=QUERY_SHA,clauses=rows))
  again,compact_refs,compact_vars,compact_learned=census(output/'rebased_core.lrat',len(rows))
  need(compact_learned==list(range(len(rows)+1,len(rows)+1+len(learned_ids))),'Compact additions are not dense')
  need(compact_refs==list(range(1,len(rows)+1)),'Compact initial reference coverage differs')
  need(again['additions']==counts['additions'] and again['rat_additions']==counts['rat_additions']
   and again['hints']==counts['hints'] and len(again['empty_addition_ids'])==len(counts['empty_addition_ids']),
   'Compaction changed an addition or hint count')
  need(not any(n.startswith(('pysat','pysolvers','z3')) for n in sys.modules),'A solver was imported')
  inventory=dict(status='DETERMINISTIC_COMPACT_CERTIFICATE_EXTRACTED_UNCHECKED',query_sha256=QUERY_SHA,
   source_readback_artifact=ARTIFACT,source_readback_sha256=ARTIFACT_SHA,
   original_clauses=original_count,original_variables=355392,selected_initial_clauses=len(rows),
   selected_source_family_counts=families,selected_initial_variables=len(initial_vars),
   compact_variables=len(mapping['compact_variable_to_original_DIMACS']),
   initial_tautologies=initial_tautologies,learned_tautologies=counts['learned_tautologies'],
   duplicate_initial_literals=sum(len(row['literals'])-len(set(row['literals'])) for row in rows),
   printed_core_header=header,printed_core_clauses=len(printed_core),
   selected_clause_multiset_equals_printed_core=(selected_counter==printed_counter),
   original_lrat=counts,compact_lrat=again,compact_core=meta(output/'rebased_core.cnf'),
   compact_trace=meta(output/'rebased_core.lrat'),variable_family_counts=variables['variable_family_counts'],
   initial_core_variable_family_counts=variables['initial_core_variable_family_counts'],
   proof_only_variables=mapping['proof_only_original_variables'],
   kernel_intake_tautology_blocker=bool(initial_tautologies or counts['learned_tautologies']),
   existing_pure_Lean_route='Std.Tactic.BVDecide.LRAT.check_sound; CNF Nat uses compact DIMACS variable minus1.',
   no_native_decide_or_ofReduceBool_used=True,native_solver_calls=0,proof_checker_replays=0,
   lean_verified=False,p196_status='UNRESOLVED')
  put(output/'core_inventory.json',inventory)
  rawdir=output/'raw_receipts';rawdir.mkdir()
  for path in inputs.rglob('*'):
   if not path.is_file():continue
   rel=path.relative_to(inputs)
   if path.suffix=='.json' or (rel.parts[0]=='proof_check' and path.suffix=='.log'):
    dest=rawdir/rel;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(path,dest)
  shutil.copyfile(inputs/'proof_check/core.cnf',output/'core_original.cnf')
  print(json.dumps(inventory),flush=True)
  if a.publish:
   commit=publish_results(output);print(json.dumps(dict(publication_commit=commit)),flush=True)
 except Exception as error:
  put(output/'extraction_failure.json',dict(status='EXTRACTION_INCOMPLETE',error_type=type(error).__name__,
   error=str(error),native_solver_calls=0,proof_checker_replays=0,lean_verified=False))
  raise
if __name__=='__main__':main()
