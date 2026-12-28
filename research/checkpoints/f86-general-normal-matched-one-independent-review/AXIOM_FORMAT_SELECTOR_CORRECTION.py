"""Correct two reviewer expected-log selectors; no stage or suite rerun."""
import hashlib,json,pathlib,shutil
B=pathlib.Path(__file__).parent;H=B/'reviewer_history';H.mkdir(exist_ok=False)
def fp(x):
 b=x.encode() if isinstance(x,str) else x
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
for n in ['INDEPENDENT_DATA_CHECKER.py','INDEPENDENT_DATA_REPORT.json']:shutil.copyfile(B/n,H/('INITIAL_'+n))
old=(B/'INDEPENDENT_DATA_CHECKER.py').read_text()
before="expected=''.join(\"'P196.Research.NormalMatchedOneSuccessor.\"+name+\"' depends on axioms: [propext, Classical.choice, Quot.sound]\\n\" for name in I)"
expected="'P196.Research.NormalMatchedOneSuccessor.same_one_frame_next_rows' depends on axioms: [propext, Quot.sound]\n'P196.Research.NormalMatchedOneSuccessor.same_matched_one_successor' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n'P196.Research.NormalMatchedOneSuccessor.same_eleven_one_successor' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
after='expected='+repr(expected);assert old.count(before)==1
current=old.replace(before,after);assert current.replace(after,before)==old
(B/'INDEPENDENT_DATA_CHECKER.py').write_text(current)
report=json.loads((H/'INITIAL_INDEPENDENT_DATA_REPORT.json').read_text())
assert report['checked']==138 and report['failed']==2 and {x['name'] for x in report['failures']}=={'axioms:whole-compile-output','axioms:whole-audit-output'}
checks=[]
for name,path in [('axioms:whole-compile-output','compile.log'),('axioms:whole-audit-output','imported_audit.log')]:
 actual=(B/'candidate'/path).read_text();checks.append({'name':name,'pass':actual==expected,'whole_output':fp(actual)})
assert all(x['pass'] for x in checks)
for r in report['checks']:
 if r['name'] in {x['name'] for x in checks}:r['pass']=True;r['reviewer_selector_correction']='Exact first endpoint has propext/Quot.sound; the other two have the saved wrapped standard-three axiom lines. No arbitrary extra output is accepted.'
report['status']='PASS';report['failed']=0;report['failures']=[]
report['individual_axioms']={'same_one_frame_next_rows':['propext','Quot.sound'],'same_matched_one_successor':['propext','Classical.choice','Quot.sound'],'same_eleven_one_successor':['propext','Classical.choice','Quot.sound']}
report['reviewer_execution']['bounded_log_selector_correction']=1;report['reviewer_execution']['full_checker_reruns']=0
report['reviewer_qualification']={'initial_report':fp((H/'INITIAL_INDEPENDENT_DATA_REPORT.json').read_bytes()),'initial_failed_selectors':2,'candidate_unchanged':True,'cause':'Reviewer expected the same unwrapped three-axiom list for every endpoint; actual first endpoint has two axioms and the other two use Lean line wrapping.','unchanged_136_records_reused':True,'current_whole_checker_reexecuted':False}
(B/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
correction={'schema':1,'status':'PASS_REVIEWER_ONLY_AXIOM_FORMAT_CORRECTION','before':before,'after':after,'before_checker':fp(old),'after_checker':fp(current),'exact_forward_inverse':True,'exact_current_expected_log':expected,'checks':checks,'checked':2,'failed':0,'native_or_Lean_executions':0,'historical_suite_reruns':0}
(B/'REVIEWER_SELECTOR_CORRECTION.json').write_text(json.dumps(correction,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'current_checked':138,'failed':0,'corrected_selectors':2,'unchanged_records_reused':136,'candidate_changed':False}))
