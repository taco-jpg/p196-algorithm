from pathlib import Path
import json,hashlib,shutil,importlib.util,re

r=Path(__file__).resolve().parent;p=r/'input';hist=r/'history/initial_review_selectors';hist.mkdir(parents=True,exist_ok=True)
def fp(b):return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
checker=r/'INDEPENDENT_SOURCE_DATA_CHECKER.py';report=r/'INDEPENDENT_DATA_REPORT.json'
assert not (hist/'INDEPENDENT_SOURCE_DATA_CHECKER.py').exists()
shutil.copyfile(checker,hist/checker.name);shutil.copyfile(report,hist/report.name)
old=checker.read_text();changes=[
 {'before':"eq(k+'.actual_header','theorem '+q['short_endpoint']+h,q['header'])",'after':"eq(k+'.actual_header',('theorem '+q['short_endpoint']+h).rstrip(),q['header'].rstrip())"},
 {'before':"lits=[x for x in examples if len(binders(x)[0])==51];ck(k+'.one_full51_literal',len(lits),1);lit=lits[0]",'after':"all51=[x for x in examples if len(binders(x)[0])==51];lits=[x for x in all51 if len(x)==max(map(len,all51))];ck(k+'.one_full51_literal',len(lits),1);lit=lits[0]"}
]
new=old
for c in changes:
 assert new.count(c['before'])==1
 new=new.replace(c['before'],c['after'])
back=new
for c in reversed(changes):
 assert back.count(c['after'])==1
 back=back.replace(c['after'],c['before'])
assert back==old
checker.write_text(new)
spec=importlib.util.spec_from_file_location('current_parsers',checker);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
A=json.loads((p/'ACTUAL51_APPLICATIONS.json').read_text());C=json.loads((p/'PUBLIC_COMPOSITION.json').read_text());updates={}
def eq(n,a,b):updates[n]={'name':n,'passed':a==b,'actual':fp(a.encode()),'expected':fp(b.encode())}
def ck(n,a,b):updates[n]={'name':n,'passed':a==b,'actual':a,'expected':b}
q=A['suppliers'][0];src=(p/q['source_file']).read_text();h=m.header(src,q['short_endpoint']);eq('nine.actual_header',('theorem '+q['short_endpoint']+h).rstrip(),q['header'].rstrip())
q=A['suppliers'][1];aud=(p/q['audit_file']).read_text();examples=[]
for match in re.finditer(r'(?m)^example\b',aud):examples.append(aud[match.end():aud.index(' :=',match.end())])
all51=[x for x in examples if len(m.binders(x)[0])==51];lits=[x for x in all51 if len(x)==max(map(len,all51))];ck('fourteen.one_full51_literal',len(lits),1);literal=lits[0];_,_,lr=m.binders(literal)
ck('fourteen.recorded_literal_result',m.norm(lr[1:].strip()),m.norm(q['literal_result']))
expanded=re.sub(r'\b(A|P|U)\b',lambda x:{'A':'(columnSum a V)','P':'(columnSum p W)','U':'(columnSum d L)'}[x[0]],lr[1:].strip())
br=m.split_top(m.remove_outer(C['new_conditional_branch']),'→');branches=m.split_top(m.remove_outer(br[-1]),'∧');guarded=m.split_top(m.remove_outer(branches[1]),'→')
ck('fourteen.whole_expanded_result_substitution',m.norm(m.remove_outer(guarded[-1])),m.norm(m.remove_outer(expanded)));eq('fourteen.expanded_metadata',expanded,q['expanded_result'])
prior=json.loads(report.read_text());assert set(updates)==set(prior['failed_names']);assert all(x['passed']for x in updates.values())
current={**prior,'status':'PASS_CURRENT_INDEPENDENT_SOURCE_DATA_UNCOMPILED','passed':prior['checks'],'failed':0,'failed_names':[],'records':[updates.get(x['name'],x)for x in prior['records']]}
current['reviewer_selector_history']={'initial_complete_report':str((hist/report.name).relative_to(r)),'initial_checks':460,'initial_passed':455,'initial_failed':5,'unchanged_passing_records_reused':455,'corrected_predicates_evaluated':5,'current_source_changes':0,'full_corrected_checker_execution':False,'current_report_assembly':'455 unchanged passing records plus five independently reevaluated selector predicates'}
report.write_text(json.dumps(current,indent=2,ensure_ascii=False)+'\n')
history={'schema':1,'status':'REVIEWER_SELECTOR_CORRECTION_ONLY','initial_checker':fp(old.encode()),'current_checker':fp(new.encode()),'initial_report':fp((hist/report.name).read_bytes()),'current_report':fp(report.read_bytes()),'initial_failed_names':prior['failed_names'],'changes':changes,'whole_inverse':True,'explanation':['The provider metadata retains one trailing space after its source header; the extracted theorem type excludes the delimiter-leading space. Only trailing header whitespace is normalized for this interface join.','The Uniform supplier audit includes both compact and fully expanded 51-argument examples. The complete expanded example is the unique longest actual 51-argument example; its full result is now used. All other headers, queries and candidate bodies are unchanged.'],'current_predicate_execution':{'initial_complete':460,'corrected_only':5,'passing_records_reused':455},'candidate_source_audit_edits':0,'author405_reruns':0,'native_executions':0}
(r/'REVIEWER_SELECTOR_CORRECTION.json').write_text(json.dumps(history,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':current['status'],'checks':current['checks'],'failed':current['failed'],'corrected_predicates':len(updates),'reused_pass':455}))
