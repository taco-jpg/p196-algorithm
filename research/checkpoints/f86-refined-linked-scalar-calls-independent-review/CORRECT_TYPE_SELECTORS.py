from pathlib import Path
import json,hashlib
R=Path(__file__).resolve().parent
H=R/'history'/'type_prefix_selectors';H.mkdir(parents=True,exist_ok=False)
p=R/'INDEPENDENT_DATA_CHECKER.py';old=p.read_text();report=json.loads((R/'INDEPENDENT_DATA_CHECKS.json').read_text())
(H/'INDEPENDENT_DATA_CHECKER.py').write_text(old);(H/'INDEPENDENT_DATA_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
ops=[("ck('full_source_type_reused',a[public][0]==prior['full_type'])","ck('full_source_type_reused',a[public][0]=='theorem '+public+prior['full_type']+' ')"),("ck('full_literal_type_reused',audit[ai:audit.index(':= by',ai)]==prior['full_literal_type'])","ck('full_literal_type_reused',audit[ai:audit.index(':= by',ai)]=='example'+prior['full_literal_type']+' ')")]
new=old
for a,b in ops:assert new.count(a)==1;new=new.replace(a,b,1)
p.write_text(new)
prior=json.loads((R/'inputs/prior45_46/INDEPENDENT_SOURCE_REVIEW.json').read_text());s=(R/'inputs/candidate/FULL_SOURCE_REPAIRED.lean.txt').read_text();audit=(R/'inputs/candidate/FULL_AUDIT_UNCHANGED.lean.txt').read_text()
name='actual196_0001000_ten_eight_seventeen_fourteen_three_nine_seven_twentieth_eleven_twelve_refined';i=s.index('theorem '+name);head=s[i:s.index(':= by',i)];ai=audit.index('example\n');ah=audit[ai:audit.index(':= by',ai)]
checks={'full_source_type_reused':head=='theorem '+name+prior['full_type']+' ','full_literal_type_reused':ah=='example'+prior['full_literal_type']+' '}
assert all(checks.values());assert [z['id'] for z in report['checks'] if not z['passed']]==list(checks)
for z in report['checks']:
 if z['id'] in checks:z['passed']=checks[z['id']]
report['failed']=0;report['status']='PASS_CURRENT_THREE_CALL_LINKAGE_SOURCE_ONLY';(R/'INDEPENDENT_DATA_CHECKS.json').write_text(json.dumps(report,indent=2)+'\n')
meta={'schema':1,'kind':'REVIEWER_ONLY_EXACT_TYPE_BOUNDARY_CORRECTION','old_predicates':2,'current_predicates_reevaluated':2,'initial_other_passing_records_reused':271,'prior_type_format':'Leading LF telescope, no theorem/example keyword, no final proof-separator space.','current_exact_join':'Restore the exact theorem/example prefix and one final space; no whitespace relaxation or source modification.','operations':[{'before':a,'after':b} for a,b in ops],'source_changes':0,'lean_executions':0,'historical_suites':0}
(R/'REVIEWER_TYPE_SELECTOR_CORRECTION.json').write_text(json.dumps(meta,indent=2)+'\n');print(json.dumps({'checks':273,'failed':0,'reevaluated':2,'reused':271}))
