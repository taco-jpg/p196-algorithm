import pathlib,json,hashlib,re,sys
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(directory):
 p=pathlib.Path(directory);records=[]
 def data(n):return (p/n).read_bytes()
 def txt(n):return data(n).decode()
 def js(n):return json.loads(data(n))
 def ck(n,v):records.append({'name':n,'pass':bool(v)})
 for r in js('AUTHOR_DATA_INPUT_RECIPE.json')['inputs']:
  ck('whole '+r['path'],pin(data(r['path']))=={k:r[k] for k in ['bytes','sha256','git_blob_sha1','mode']})
 a=js('PUBLIC_INTERFACES.json');scope=js('CURRENT_SOURCE_SCOPE.json');s=txt(a['module']+'.lean');t=txt(a['module']+'Audit.lean');g=a['generic_interfaces'][0]
 old=js('reference/LowCarryParentInterfaces.json');x=js('SOURCE_ASSEMBLY.json');sup=js('SUPPLIER_BINDINGS.json')
 ck('source hash',pin(s.encode())==a['source']);ck('audit hash',pin(t.encode())==a['audit'])
 ck('two imports',re.findall(r'^import (.+)$',s,re.M)==['NormalSixteenSixRowsLowCarryPersistence','ActualAncestorPhaseClosure'])
 names=['same_six_rows_exclude_next_lower','same_u26_nine_one_nine_six_rows_ancestor_transition']
 ck('public names',re.findall(r'^theorem (\w+)',s,re.M)==names)
 ck('literal names',re.findall(r'^theorem (\w+)',t,re.M)==['literal_'+n for n in names])
 ck('no placeholders',re.search(r'\b(sorry|admit|axiom|sorryAx)\b',s) is None)
 ck('generic26',g['arity']==26 and len(g['arguments'])==26)
 ck('actual51',a['actual51_arguments']==old['actual51_arguments'] and len(a['actual51_arguments'])==51 and a['additional_actual_premises']==0)
 ck('unchanged source telescope',a['actual51_binders'].replace(names[1],'same_u26_nine_one_nine_six_rows_low_carry')==old['actual51_binders'])
 ck('unchanged literal telescope',a['literal_binders'].replace('literal_'+names[1],'literal_same_u26_nine_one_nine_six_rows_low_carry')==old['literal_binders'])
 for key,file,binder,end in [('parent_source_result_verbatim','reference/LowCarryParent.lean.txt',old['actual51_binders'],':= by'),('parent_expanded_literal_result_verbatim','reference/LowCarryParentAudit.lean.txt',old['literal_binders'],':=\n  P196.Research.NormalSixteenSixRowsLowCarryPersistence.')]:
  oldtext=txt(file);start=oldtext.index(binder)+len(binder)
  exact=re.sub(r'^\s*:\s*','',oldtext[start:oldtext.index(end,start)]).rstrip()
  ck('complete '+key,a[key]==exact)
 for cp in sup['private_copies']:
  ck('copy '+cp['name'],s.count(cp['text'])==1 and pin(cp['text'].encode())==cp['binding'])
 expected=x['source_prefix']+''.join(cp['text'] for cp in sup['private_copies'])+txt('NEW_GENERIC_PROOFS.lean.txt')+a['actual51_binders']+' :\n  ('+a['parent_source_result_verbatim']+'\n  ) ∧ ('+a['appended_conclusion']+') '+txt('ACTUAL51_NEW_PROOF.lean.txt')+x['source_suffix']
 ck('whole source assembly',s==expected)
 expected=x['audit_prefix']+g['literal_header']+' :=\n  P196.Research.'+a['module']+'.'+g['name']+' '+' '.join(g['arguments'])+'\n\n'+a['literal_binders']+' :\n  ('+a['parent_expanded_literal_result_verbatim']+'\n  ) ∧ ('+a['expanded_literal_appended_conclusion']+') :=\n  P196.Research.'+a['module']+'.'+names[1]+' '+' '.join(a['actual51_arguments'])+x['audit_suffix']
 ck('whole literal audit assembly',t==expected)
 ck('expanded new literal predicates',not any(n in a['expanded_literal_appended_conclusion'] for n in ['Matched','Mismatch','UpperFourSixRows']) and 'UpperFourSixRows' not in g['literal_header'] and 'LowerMismatch' not in g['literal_header'])
 ck('parent actual application','same_u26_nine_one_nine_six_rows_low_carry\n    '+' '.join(a['actual51_arguments']) in s)
 ck('checked phase transfer reused',all(n in s and not re.search(r'^(?:private )?theorem '+n+r'\b',s,re.M) for n in ['same_matched_ancestor_phase_step','same_upper_ancestor_phase_step']))
 ck('same A/P witnesses',all(n in txt('ACTUAL51_NEW_PROOF.lean.txt') for n in ['same_six_rows_exclude_next_lower A P U V W L 39','same_matched_ancestor_phase_step A P V 39','same_upper_ancestor_phase_step A P V 39']))
 ck('width from original Q history',all(n in s for n in ['have not43 : L ≠ 43','hQ.2.2.2.1 20 room20','hQ20.symm.trans (symmetry.trans hQ22)']))
 sanity=js('NEW_LOWER_PORT_SANITY_REPORT.json')
 ck('new forty closed ports saved',sanity['ports']==40 and len(sanity['records'])==40 and sanity['compatible']==0 and not any(r['compatible'] for r in sanity['records']))
 ck('no old exploration rerun',scope['old_30000_state_exploration_rerun'] is False and scope['old_scalar_suites_rerun'] is False and sanity['old_state_exploration_rerun'] is False)
 for label,src,aud,report,expected in [('phase','reference/ActualAncestorPhaseClosure/source.lean','reference/ActualAncestorPhaseClosure/audit.lean','reference/ActualAncestorPhaseClosure/LEAN_VERIFICATION.json',sup['phase']),('parent','reference/LowCarryParent.lean.txt','reference/LowCarryParentAudit.lean.txt','reference/LowCarryParentNativeReport.json',sup['parent'])]:
  n=js(report)
  ck(label+' source',pin(data(src))==n['source']==expected['source'])
  ck(label+' audit',pin(data(aud))==n['audit']==expected['audit'])
  ck(label+' checked object',n['object']==expected['object'])
  ck(label+' saved three stages',n['status'].startswith('PASS_COMPILE_OFFICIAL_REPLAY') and len(n['stages'])==3 and all(q['returncode']==0 for q in n['stages']))
  ck(label+' standard axioms',set(n['axioms'])<={'propext','Classical.choice','Quot.sound'})
 ck('source f2 snapshot',scope['source_task']['agentNumber']==468 and scope['source_task']['fence']==2)
 ck('uncompiled source only',a['status']=='SOURCE_ONLY_UNCOMPILED' and a['native_executions']==0 and a['object'] is None and scope['new_native_processes']==0)
 ck('no closure or admission claim',a['full_six_state_closure'] is False and scope['canonical_pool_admission'] is False and scope['P196']=='UNDECIDED')
 return {'schema':1,'status':'PASS_CURRENT_SOURCE_DATA_ONLY_UNCOMPILED' if all(r['pass'] for r in records) else 'FAIL_CURRENT_SOURCE_DATA','checks':len(records),'failed':sum(not r['pass'] for r in records),'records':records,'new40_port_report_authenticated_without_rerun':True,'old_30000_search_rerun':False,'historical_scalar_suites_rerun':0,'native_executions':0}
if __name__=='__main__':
 r=verify(sys.argv[1])
 with pathlib.Path(sys.argv[2]).open('x') as f:f.write(json.dumps(r,indent=2)+'\n')
 print(json.dumps({k:r[k] for k in ['status','checks','failed']}))
 if r['failed']:raise SystemExit(1)
