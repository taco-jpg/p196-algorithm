import pathlib,json,hashlib,re,difflib,sys
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def spans(s):
 matches=list(re.finditer(r'(?m)^(?:(?:private|protected) )?(?:theorem|lemma|def|abbrev|instance)\s+(\w+)',s))
 return [(m.group(1),s[m.start():matches[i+1].start() if i+1<len(matches) else s.index('#print axioms',m.start())],s[m.start():s.index(':=',m.start())]) for i,m in enumerate(matches)]
def telescope(h):
 i=h.index('(');groups=[]
 while i<len(h):
  if h[i]==':':return groups,h[i+1:]
  if h[i]!='(':i+=1;continue
  a=i;i+=1;d=1
  while d:d+=(h[i]=='(')-(h[i]==')');i+=1
  groups.append(h[a:i])
 raise ValueError('telescope')
def verify(B):
 T=lambda n:(B/n).read_text();J=lambda n:json.loads(T(n));records=[]
 def ck(n,v):records.append(dict(id=n,passed=bool(v)))
 C='inputs/candidate/';old=T(C+'FULL_SOURCE_BEFORE.lean.txt');new=T(C+'FULL_SOURCE_REPAIRED.lean.txt');audit=T(C+'FULL_AUDIT_UNCHANGED.lean.txt');comp=J(C+'SOURCE_COMPARISON.json');prior=J('inputs/PRIOR_INDEPENDENT_SOURCE_REVIEW.json');cust=J('CANDIDATE_GIT_CUSTODY.json')
 ck('current_candidate_commit',cust['candidate']['commit']=='419e070516a4d4c1c1c416be33849064081915fc');ck('actual_parent_diagnostic',cust['parents']==['3eaa611738e3ba1b1d758f627632754b3ba48dc1']);ck('actual_whole_tree',cust['raw_commit']['tree']['sha']==cust['candidate']['whole_tree']);ck('actual_packet_sha',cust['actual_packet']['sha']==cust['candidate']['packet_tree']);ck('nine_whole_candidate_reads',len(cust['whole_candidate_reads'])==9)
 for row in cust['whole_candidate_reads']:
  p=fp(T(C+row['path']));ck('whole.'+row['path'],all(p[k]==row[k] for k in p))
 ck('before_source_exact',fp(old)==comp['source_before'] and fp(old)['sha256']=='1dfc39d21e9ce23d9e0e926cceb154ea54b9e38b568b5199cedae9d542e5808b');ck('after_source_exact',fp(new)==comp['source_after'] and fp(new)['sha256']=='b20da1e06d32d0b49a81730f3d6907d95f2d8a2279273ac883b07a1027bbfce2');ck('literal_audit_exact',fp(audit)==comp['audit'] and fp(audit)['sha256']=='a7a117fa3dc57e68e9f9958f7b42ced0186fc99e51c916672492adedeb7be89e')
 ck('three_edit_groups',len(comp['edits'])==3);fwd=old
 for i,e in enumerate(comp['edits']):
  ck('unique_before_'+str(i),fwd.count(e['before'])==1);fwd=fwd.replace(e['before'],e['after'],1)
 ck('entire_forward_identity',fwd==new);inv=new
 for i,e in reversed(list(enumerate(comp['edits']))):
  ck('unique_after_'+str(i),inv.count(e['after'])==1);inv=inv.replace(e['after'],e['before'],1)
 ck('entire_inverse_identity',inv==old)
 so=spans(old);sn=spans(new);ck('fifty_declarations',len(so)==len(sn)==50);ck('all_names_ordered',[x[0] for x in so]==[x[0] for x in sn])
 for i,(a,b) in enumerate(zip(so,sn)):
  ck('header_'+str(i+1)+'_'+a[0],a[2]==b[2])
  if i<49:ck('complete_preceding_'+str(i+1)+'_'+a[0],a[1]==b[1])
 name=so[-1][0];start=old.index('theorem '+name);oi=old.index(':= by',start);ni=new.index(':= by',start)
 ck('prefix_through_public_type',old[:oi]==new[:ni]);ck('public_header_file',T(C+'PUBLIC_HEADER_UNCHANGED.lean.txt')==old[start:oi]==new[start:ni]);ck('old_public_proof_file',T(C+'PUBLIC_PROOF_BEFORE.lean.txt')==old[oi:]);ck('new_public_proof_file',T(C+'PUBLIC_PROOF_REPAIRED.lean.txt')==new[ni:]);ck('imports_unchanged',re.findall(r'(?m)^import .*$',old)==re.findall(r'(?m)^import .*$',new));ck('unchanged_print_end_suffix',old[old.index('#print axioms',oi):]==new[new.index('#print axioms',ni):]);ck('no_placeholder_added',not re.search(r'\b(sorry|admit|axiom|unsafe)\b',new))
 ck('prior_review_exact_before',prior['source']['sha256']==fp(old)['sha256'] and prior['source']['bytes']==fp(old)['bytes']);ck('prior_review_exact_audit',prior['audit']['sha256']==fp(audit)['sha256']);ck('prior_current_scope_qualified','SCOPED' in prior['status'] and prior['compiled'] is False)
 ck('complete_original_source_type',old[start:oi]=='theorem '+name+prior['complete_source_type']+' ' and prior['complete_source_type']==prior['full_type']);ai=audit.index('example');az=audit.index(':=',ai);ck('complete_expanded_literal_type',audit[ai:az]=='example'+prior['complete_literal_audit_type']+' ' and prior['complete_literal_audit_type']==prior['full_literal_type'])
 groups,conclusion=telescope(old[start:oi]);names=[n for g in groups for n in g[1:g.index(':')].split()];ck('seventeen_argument_names',names==['t','ht','d','L','hcan','hL','hcU','hcT','hcR','hQ','hg','h0','h1','h2','hpal','hQone','hUthree']);ck('fourteen_premises',len(names)-3==prior['original_premises']==comp['original_premises']==14);ck('five_original_implications',prior['original_conclusion_implications']==comp['original_leading_implications']==5 and new[ni:].startswith(':= by\n  intro hUfour hUfive hUseven hUeight hUnine\n'));ck('zero_additional_hypotheses',comp['additional_public_hypotheses']==0 and groups==telescope(new[start:ni])[0])
 e=comp['edits'][0];ck('clear_exact_five',e['after']=='    clear hOld hForward hMiddle hRows21 hU21cases\n'+e['before']);public=new[ni:];a=public.index('  have hQ19 :');z=public.index('  have hTwentieth :=',a);block=public[a:z]
 ck('hr_derived_before_clear',block.index('have hr :=')<block.index('clear hOld')<block.index('unfold TwentiethMiddleRows'));ck('exact_hr_projection',block.count('have hr := (hMiddle.2 hUten hU14 hU15 hQ17seven hQ18seventeen).1')==1);ck('clear_is_local_subproof',block.startswith('  have hQ19 : Q (columnSum d L) L 19 = 16 := by\n') and '    clear' in block);ck('retains_hr_and_u20_equality',not re.search(r'clear[^\n]*\b(?:hr|hU20eleven|hQ20twelve)\b',block));ck('outer_hMiddle_still_used',public[z:].startswith('  have hTwentieth := hMiddle.1.1.1'));ck('outer_hRows21_still_used','hRows21 hForwardBounds' in public[z:]);ck('outer_hU21cases_still_used','hU21cases hAh22bit hPh22bit' in public[z:]);ck('u20_equality_is_original_guard','hU20eleven' in public[:a] and 'intro hUten hU14 hU15 hQ17seven hQ18seventeen hU20eleven hQ20twelve' in public[:a])
 definition=T('inputs/MIDDLE_ROWS_DEFINITION.lean.txt');provider=J('inputs/MIDDLE_ROWS_PROVIDER.json');ck('middle_definition_exact',fp(definition)==provider['fragment']);ck('middle_source_pinned',provider['whole_source']['sha256']=='843a3ff0b049220f4c6fd2f1a02bde04e6208aef6bd59aefb4e4205419cd28aa');rows=re.findall(r'\(u20 = (\d+) ∧ q19 = (\d+) ∧ q20 = (\d+) ∧ cu = (\d+) ∧ ct = (\d+) ∧ cr = (\d+)\)',definition);ck('nine_literal_parent_rows',len(rows)==9);ck('all_u20eleven_rows_q19sixteen',len([r for r in rows if r[0]=='11'])==3 and all(r[1]=='16' for r in rows if r[0]=='11'));ck('other_rows_excluded_by_u20eleven',all(r[0] in ['12','13'] for r in rows if r[0]!='11'))
 ck('lower_bound_exact_equality_transport',comp['edits'][1]['after']=='  have hU20lo : 11 ≤ columnSum d L 20 := by\n    simpa only [hU20eleven] using (Nat.le_refl 11)\n');ck('upper_bound_exact_equality_transport',comp['edits'][2]['after']=='  have hU20hi : columnSum d L 20 ≤ 13 := by\n    simpa only [hU20eleven] using (show 11 ≤ 13 by decide)\n');ck('all_later_public_steps_exact',old[old.index('  have hCase := hTwentieth.1',oi):]==new[new.index('  have hCase := hTwentieth.1',ni):]);ck('exact_unified_diff',T(C+'EXACT_PUBLIC_DIFF.patch')==''.join(difflib.unified_diff(old.splitlines(True),new.splitlines(True),fromfile='linked122',tofile='public_context125')));ck('source_only_author_status',comp['native_processes']==0 and 'UNCOMPILED' in comp['status']);ck('diagnostic_not_tactic_localization','exact failing tactic and external kill cause are not asserted' in comp['observed_localization']);ck('previous_failures_named',comp['failed_full123']=='8fd90d42500ce3bfc7c895eaa5be21755916367a' and comp['diagnostic124_result']=='3eaa611738e3ba1b1d758f627632754b3ba48dc1')
 failed=sum(not r['passed'] for r in records)
 return dict(schema=1,status='PASS_SCOPED_PUBLIC_CONTEXT_SOURCE_DATA' if not failed else 'FAIL',check_count=len(records),failed=failed,checks=records,lean_runs=0,finite_runs=0,author_builder_runs=0,historical_suite_runs=0)
if __name__=='__main__':
 r=verify(pathlib.Path(sys.argv[1]));pathlib.Path(sys.argv[2]).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps({k:v for k,v in r.items() if k!='checks'}));sys.exit(bool(r['failed']))
