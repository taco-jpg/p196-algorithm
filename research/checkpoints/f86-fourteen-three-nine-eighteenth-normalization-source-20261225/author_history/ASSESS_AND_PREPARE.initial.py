#!/usr/bin/env python3
"""Bounded author DATA assessment and reversible source-text repair. No Lean execution."""
import copy,hashlib,json,pathlib,re,shutil
BASE=pathlib.Path('/home/agent/uniform_eighteenth_compatibility_0001')
OLD=pathlib.Path('/workspace/scratch/f86b97150128/current-recovery/uniform-eighteenth-case-exclusion/packet/prior')
PROVIDER=pathlib.Path('/home/agent/root64-post173-recovery/seventeenth-normalization-repair')
SOURCE='OuterElevenTenEightSeventeenFourteenThreeNineEighteenthSupport.lean.txt'
PROVIDER_SOURCE='OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport.lean.txt'
ORIGINAL='476fb9f5c6640ba23825a4c68a2bfc815d1fb1cf'
REPAIRED='d83c83c857fe4a57c31ea5ef278da8003885bf6b'
def j(p):return json.loads(p.read_text())
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def write(root,n,d):
 p=root/n;p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(d,indent=2,ensure_ascii=False)+'\n')
def declarations(s):
 hs=list(re.finditer(r'(?m)^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_]+)',s));out={}
 for i,h in enumerate(hs):
  end=hs[i+1].start() if i+1<len(hs) else len(s);text=s[h.start():end];proof=text.find(' := by')
  out[h.group(1)]={'start':h.start(),'end':end,'text':text,'header':text[:proof] if proof>=0 else text,'proof_offset':proof+len(' := by') if proof>=0 else None}
 return out
raw=j(BASE/'RAW_BOUND_INPUT_IDENTITIES.json');s=(OLD/SOURCE).read_text();audit=(OLD/'FullTypeAudit.lean.txt').read_text();old=(PROVIDER/'prior/FailedSource.lean.txt').read_text();new=(PROVIDER/PROVIDER_SOURCE).read_text()
copies=j(OLD/'EXACT_COPIES.json')['copies'];scope=j(OLD/'SOURCE_SCOPE.json');types=j(OLD/'PUBLIC_TYPES.json');oldtypes=j(PROVIDER/'prior/PUBLIC_TYPES.json');newtypes=j(PROVIDER/'PUBLIC_TYPES.json');closure=j(OLD/'EXACT_SOURCE_CLOSURE.json')
sd,od,nd=declarations(s),declarations(old),declarations(new)
checks=[]
def ck(n,v):
 checks.append({'name':n,'passed':bool(v)})
 if not v:raise ValueError(n)
ck('actual_original_commit',raw['original_commit']['sha']==ORIGINAL)
ck('actual_original_packet',raw['original_packet']['sha']=='0abb270acde296d9975184389d030cd66759dd5c')
ck('actual_repaired_dependency',raw['repair_commit']['sha']==REPAIRED)
ck('source_authorship',scope['source_author']=='root/uniform_gluing' and j(OLD/'SOURCE_OWNERSHIP.json')['source_author']=='root/uniform_gluing')
ck('old_source_identity',fp(s)['sha256']=='a83c738ff8e6aff2d997933c866c1738221d8b0deace4ead0a6b0ccec222c99d' and fp(s)['bytes']==67710)
ck('old_audit_identity',fp(audit)['sha256']=='7642ea4a539c0763a8fa79b9664f1b1cb54cae13e92708c0d2fd01446b7f1ca5' and fp(audit)['bytes']==11535)
actual={r['path']:r for r in raw['original_packet']['tree'] if r['type']=='blob'}
manifest=j(OLD/'SOURCE_MANIFEST.json');rows=manifest['rows']+[{'file':'SOURCE_MANIFEST.json',**fp((OLD/'SOURCE_MANIFEST.json').read_bytes())}]
ck('all_original120_paths',{r['file'] for r in rows}==set(actual) and len(actual)==120)
local_original=[]
for r in rows:
 a=actual[r['file']];ck('original_Git_identity:'+r['file'],(a['sha'],a['mode'],a['size'])==(r['git_blob_sha1'],r['mode'],r['bytes']))
 f=OLD/r['file']
 if f.is_file():
  ck('complete_available_original:'+r['file'],fp(f.read_bytes())=={k:r[k] for k in ['bytes','sha256','git_blob_sha1','mode']});local_original.append(r)
provider_actual={r['path']:r for r in raw['repair_packet']['tree'] if r['type']=='blob'}
for r in raw['repair_local_rows']:
 a=provider_actual[r['path']];ck('complete_repair_provider:'+r['path'],fp((PROVIDER/r['path']).read_bytes())=={k:r[k] for k in ['bytes','sha256','git_blob_sha1','mode']} and (a['sha'],a['mode'],a['size'])==(r['git_blob_sha1'],r['mode'],r['bytes']))
ck('dependency_public_source_type_exact',oldtypes['complete_source_type']==newtypes['complete_source_type']==types['prior_complete_source_type'])
ck('dependency_full_audit_type_exact',oldtypes['complete_literal_audit_type']==newtypes['complete_literal_audit_type']==types['prior_complete_literal_audit_type'])
ck('dependency_full_audit_bytes_exact',(PROVIDER/'FullTypeAudit.lean.txt').read_bytes()==(PROVIDER/'FullTypeAudit.lean.txt').read_bytes() and fp((PROVIDER/'FullTypeAudit.lean.txt').read_bytes())['sha256']==oldtypes['audit']['sha256'])
ck('all_dependency_headers_exact',{n:d['header'] for n,d in od.items()}=={n:d['header'] for n,d in nd.items()})
for r in copies:
 a=s.encode()[r['current_start_utf8']:r['current_end_utf8']];b=old.encode()[r['provider_start_utf8']:r['provider_end_utf8']]
 ck('exact_old_copy:'+r['name'],a==b and fp(a)==r['identity'])
ck('30_original_private_copies',len(copies)==30)
changed=[r['name'] for r in copies if s.encode()[r['current_start_utf8']:r['current_end_utf8']].decode().rstrip()!=nd[r['name']]['text'].rstrip()]
names=['future_prefix_zero','future_zero_pair','future_sixteenth_nine','incoming_nine_bound']
ck('exact_four_changed_provider_copies',changed==names)
for name in names:ck('full_unchanged_header:'+name,sd[name]['header']==nd[name]['header'])
ck('source_graph_scope',[closure[k] for k in ['accepted_inputs','pending_dependencies','new_modules','endpoints','total_nodes','project_edges','standard_edges']]==[54,4,1,1,59,96,5])
graph=closure['graph'];ck('graph_nodes',len(graph)==59);ck('graph_edges',sum(x.startswith('P196.') for xs in graph.values() for x in xs)==96 and sum(x=='Std' for xs in graph.values() for x in xs)==5)
visiting=set();seen=set()
def visit(n):
 if n=='Std':return
 ck('graph_member:'+n,n in graph)
 if n in seen:return
 ck('acyclic:'+n,n not in visiting);visiting.add(n)
 for c in graph[n]:visit(c)
 visiting.remove(n);seen.add(n)
visit(scope['module']);ck('complete_reachable_cone',seen==set(graph))
ck('sole_source_import',re.findall(r'^import\s+(\S+)',s,re.M)==[newtypes['module']])
bare_output=[s[:m.start()].count('\n')+1 for m in re.finditer(r'(?<![A-Za-z0-9_.])output\b',s)]
ck('no_unqualified_output_token',bare_output==[])
diagnostic=(PROVIDER/'prior/OriginalCompileFailure.log').read_text();errors=[{'line':int(m.group(1)),'column':int(m.group(2)),'summary':m.group(3)} for m in re.finditer(r'\.lean:(\d+):(\d+): error: ([^\n]+)',diagnostic)]
findings=[]
for name in names:
 d=od[name];lo=old[:d['start']].count('\n')+1;hi=old[:d['end']].count('\n');mapped=[e for e in errors if lo<=e['line']<=hi]
 ck('observed_diagnostic_in_copied_declaration:'+name,bool(mapped))
 findings.append({'declaration':name,'old_Eighteenth_line':s[:sd[name]['start']].count('\n')+1,'failed_Seventeenth_lines':[lo,hi],'actual_saved_diagnostics':mapped,'old_full_declaration':fp(sd[name]['text']),'provider_repair_full_declaration':fp(nd[name]['text']),'signatures_byte_identical':True,'category':'Exact copied private proof retains observed failed dependency implementation; replacing the imported theorem alone does not repair this local proof.'})
local=sd['future_eighteenth_filter']['text'];marker='  let C := nextColumns B (L + 1)\n  have hC : Admissible (L + 1) C := by'
ck('new_local_alias_pattern_present',marker in local and 'rw [hBl17] at ec17' in local and 'rw [hCl17] at ed17' in local)
compat=BASE/'compatibility';compat.mkdir(exist_ok=True)
assessment={'schema':1,'status':'AUTHOR_COMPATIBILITY_ASSESSMENT_REPAIR_REQUIRED','source_author':'root/uniform_gluing','independent_review':False,'candidate':ORIGINAL,'candidate_source':fp(s),'candidate_audit':fp(audit),'dependency_candidate':REPAIRED,'dependency_source':fp(new),'dependency_public_statement_compatible':True,'dependency_audit_type_compatible':True,'all_dependency_headers_identical':True,'full_original17_14_five_and_entire_Eighteenth_statement_preserved':True,'source_only_dependency_selection':True,'copied_body_findings':findings,'additional_new_helper_finding':{'declaration':'future_eighteenth_filter','line':s[:sd['future_eighteenth_filter']['start']].count('\n')+1,'actual_analogy':'Saved Seventeenth admissible_next local-B type mismatches and rewrite failures on nextColumns/B aliases.','local_definitions':['B := nextColumns q L','C := nextColumns B (L + 1)'],'needed_definitionally_equal_normalizations':['carry B (L + 1) = 0 at hB0','carry B 17 = 0 at hBl17','carry C 17 = 0 at hCl17'],'static_finding_only':True},'output_collision_scan':{'unqualified_output_tokens':bare_output,'qualified_DecimalDigits_output_occurrences':s.count('DecimalDigits.output'),'no_current_collision_identified':True},'closure':{k:closure[k] for k in ['accepted_inputs','pending_dependencies','new_modules','endpoints','total_nodes','project_edges','standard_edges']},'coverage':{'original_Git_rows':120,'whole_available_original_bodies':len(local_original),'whole_repaired_dependency_bodies':15,'missing_local_original_bodies_not_claimed_as_fresh_reads':120-len(local_original),'historical_full_readback':'1e7f0db07c5ee8752fdde9dd07b24e0d522d494d'},'native_status':'Eighteenth has not been compiled. The recorded compiler errors belong only to the prior Seventeenth original. The repaired dependency is source-only here.','current_coordination':{'taskId':'p196-r64-fourteen-three-nine-eighteenth-source','Root_reported_fence':2,'original_fence1_packet_retained':True,'live_lease_not_checked':True},'no_new_models':True,'no_original_acquisitions':True,'no_refs':True,'author_native_runs':0}
write(compat,'AUTHOR_COMPATIBILITY_ASSESSMENT.json',assessment);write(compat,'AUTHOR_COMPATIBILITY_DATA_CHECKS.json',{'schema':1,'status':'PASS_AUTHOR_DATA_IDENTITIES_AND_FINDINGS','independent_approval':False,'check_count':len(checks),'failed':[],'checks':checks})
write(compat,'COMPLETE_ORIGINAL_INPUT_IDENTITIES.json',{'schema':1,'rows':rows,'local_whole_rows':local_original,'raw_Git':raw})
write(compat,'COMPLETE_PUBLIC_INTERFACE.json',{'schema':1,'Eighteenth':types,'old_Seventeenth':oldtypes,'repaired_Seventeenth':newtypes,'same_imported_contract':True})
for n in ['SOURCE_OWNERSHIP.json','SOURCE_SCOPE.json']:
 shutil.copyfile(OLD/n,compat/n)
shutil.copyfile(BASE/'ASSESS_AND_PREPARE.py',compat/'AUTHOR_ASSESSMENT_AND_REPAIR_BUILDER.py')
# Author repair changes only four proof bodies plus one explicit local alias block.
out=BASE/'repair';out.mkdir(exist_ok=True);ops=[]
for name in names:
 a=sd[name];b=nd[name];start=a['start']+a['proof_offset'];end=a['end']
 while end>start and s[end-1]=='\n':end-=1
 replacement=b['text'][b['proof_offset']:].rstrip('\n')
 ops.append({'kind':'exact_reviewed_private_proof_body','declaration':name,'start_utf8':len(s[:start].encode()),'end_utf8':len(s[:end].encode()),'original_line':s[:start].count('\n')+1,'before':s[start:end],'after':replacement,'source_header':a['header'],'provider_commit':REPAIRED,'provider_source':PROVIDER_SOURCE,'provider_proof':fp(replacement),'same_header':True})
start=sd['future_eighteenth_filter']['start']+local.index(marker);before=marker
after='  let C := nextColumns B (L + 1)\n  change carry B (L + 1) = 0 at hB0\n  change carry B 17 = 0 at hBl17\n  change carry C 17 = 0 at hCl17\n  have hC : Admissible (L + 1) C := by'
ops.append({'kind':'definitionally_equal_local_B_C_normalization','declaration':'future_eighteenth_filter','start_utf8':len(s[:start].encode()),'end_utf8':len(s[:start+len(before)].encode()),'original_line':s[:start].count('\n')+1,'before':before,'after':after,'justification':'Local B and C definitions are exact nextColumns expressions. The three changes normalize existing nongrowth and low-cut hypotheses before simp/rw, matching the actual saved Seventeenth failure classes; no hypothesis or mathematical statement is added.'})
result=s
for op in sorted(ops,key=lambda o:o['start_utf8'],reverse=True):
 b=result.encode();a,z=op['start_utf8'],op['end_utf8'];assert b[a:z].decode()==op['before'];result=(b[:a]+op['after'].encode()+b[z:]).decode()
reverse=result
for op in reversed(sorted(ops,key=lambda o:o['start_utf8'],reverse=True)):
 assert reverse.count(op['after'])==1;reverse=reverse.replace(op['after'],op['before'],1)
assert reverse==s
assert {n:d['header'] for n,d in declarations(result).items()}=={n:d['header'] for n,d in sd.items()}
public_start=s.index('theorem '+scope['endpoint'].split('.')[-1]);assert result[result.index('theorem '+scope['endpoint'].split('.')[-1]):]==s[public_start:]
(out/SOURCE).write_text(result);(out/'FullTypeAudit.lean.txt').write_text(audit)
write(out,'REPAIR_OPERATIONS.json',{'schema':1,'source_candidate':ORIGINAL,'source_before':fp(s),'source_after':fp(result),'audit_unchanged':fp(audit),'operations':ops,'complete_forward_inverse_exact':True,'five_operations':True,'public_suffix_byte_exact':True,'all35_headers_byte_exact':True,'no_independent_approval':True})
newtypes=copy.deepcopy(types);newtypes['source']={**newtypes['source'],**fp(result)};write(out,'PUBLIC_TYPES.json',newtypes)
print(json.dumps({'compatibility_checks':len(checks),'compatibility_status':assessment['status'],'local_original_bodies':len(local_original),'repair_source':fp(result),'audit':fp(audit),'operations':len(ops),'headers':len(sd),'independent_approval':False}))
