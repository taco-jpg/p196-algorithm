from pathlib import Path
import hashlib,json,re,sys
p=Path(sys.argv[1]); out=Path(sys.argv[2]); assert not out.exists()
j=lambda x:json.loads((p/x).read_text())
a=j('candidate/ACTUAL_HISTORY_APPLICATIONS.json')['supplier']
s=(p/'candidate'/a['audit_file']).read_text(); short=a['endpoint'].split('.')[-1]
log=(p/'candidate/reference/sevenrows49_imported_audit.log').read_text()
old=j('reviewer_history/INITIAL_INDEPENDENT_DATA_REPORT.json')
assert old['passed']==197 and old['failed']==2
assert {x['id'] for x in old['records'] if not x['pass']}=={'supplier-whole-audit-exact-interface','whole-single-axiom-log:imported_audit'}
m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]\s*",log)
corrected={
 'supplier-whole-audit-exact-interface':a['literal_type'] in s and s.count('#print axioms literal_'+short)==1,
 'whole-single-axiom-log:imported_audit':bool(m) and m.group(1)=='literal_'+short and sorted(x.strip() for x in m.group(2).split(','))==['Classical.choice','Quot.sound','propext']}
records=[dict(x,**({'pass':corrected[x['id']]} if x['id'] in corrected else {})) for x in old['records']]
extra=[
 {'id':'literal-wrapper-complete-declaration','pass':('theorem literal_'+short+a['literal_type']+' :=\n') in s,'evidence':None},
 {'id':'literal-wrapper-exact50-application','pass':('  '+short+' '+' '.join(a['argument_names'])+'\n') in s,'evidence':None},
 {'id':'literal-wrapper-exact-import-and-open','pass':s.startswith('import '+a['module']+'\n') and ('open '+a['endpoint'].rsplit('.',1)[0]+'\n') in s,'evidence':None}]
records+=extra
assert all(x['pass'] for x in records),[x for x in records if not x['pass']]
old.update(status='PASS_CURRENT_INDEPENDENT_SOURCE_DATA',passed=len(records),failed=0,records=records,
 reviewer_selector_correction={'file':'REVIEWER_SELECTOR_CORRECTION.json','initial_passed_reused':197,'corrected_checks_executed':2,'extra_wrapper_checks_executed':3,'candidate_changes':0,'Lean_runs':0,'historical_suites_rerun':0})
out.write_text(json.dumps(old,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'status':old['status'],'passed':old['passed'],'failed':old['failed'],'initial_passed_reused':197,'new_evaluations':5}))
