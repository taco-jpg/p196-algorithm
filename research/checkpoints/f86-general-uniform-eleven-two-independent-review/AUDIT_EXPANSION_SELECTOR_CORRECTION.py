"""Correct two reviewer-only literal-expansion selectors; no stage or suite rerun."""
import hashlib,json,pathlib,re
B=pathlib.Path(__file__).parent
def fp(s):
 b=s.encode() if isinstance(s,str) else s
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def decl(s,n):
 m=re.search(r'(?m)^(?:private )?(?:theorem|def|abbrev) '+re.escape(n)+r'\b',s);assert m
 tail=s[m.start():];end=re.search(r'\n(?=(?:private )?(?:theorem|def|abbrev) |#print axioms|end )',tail)
 return tail[:end.start() if end else len(tail)].rstrip()+'\n'
old=(B/'reviewer_history/INITIAL_INDEPENDENT_COMPONENT_DATA_CHECKER.py').read_text()
current=(B/'INDEPENDENT_COMPONENT_DATA_CHECKER.py').read_text()
before=".replace('(Q U L) i','Q U L i')";after=".replace('(Q U L) i','Q U L i',1)"
assert old.count(before)==1 and old.replace(before,after)==current and current.replace(after,before)==old
report=json.loads((B/'reviewer_history/INITIAL_INDEPENDENT_DATA_REPORT.json').read_text())
assert report['failed']==2 and report['check_count']==130 and all(x['name'].startswith('audit:complete-expanded-literal:') for x in report['failures'])
P=B/'candidate';source=(P/'UniformElevenTwoExclusion.lean').read_text();audit=(P/'UniformElevenTwoExclusionAudit.lean').read_text()
frame=(B/'dependencies/FRAME_SOURCE.lean.txt').read_text();seven=(B/'dependencies/SEVEN_SOURCE.lean.txt').read_text()
framebody=decl(frame,'Frame').split(' :=\n',1)[1].strip();runbody=decl(seven,'RunFrame').split(' :=\n',1)[1].strip()
qframe=re.sub(r'\bq\b','(Q U L)',framebody).replace('(Q U L) i','Q U L i',1)
expandedrun=runbody.replace('Frame (Q U L) L i','('+qframe+')')
examples=[audit[m.end():audit.index(' := by',m.end())] for m in re.finditer(r'(?m)^example\b',audit)]
checks=[]
for (name,meta),literal in zip(json.loads((P/'PUBLIC_INTERFACES.json').read_text()).items(),examples):
 header=decl(source,name).split(' := by',1)[0]
 typ=header[len('theorem '+name):]
 expanded=typ.replace('RunFrame U L i','('+expandedrun+')').replace('Frame (Q U L) L i','('+qframe+')')
 ok=re.sub(r'\s+','',expanded)==re.sub(r'\s+','',literal)
 checks.append({'name':'audit:complete-expanded-literal:'+name,'pass':ok,'complete_expanded_source_type':expanded,'complete_literal_audit_type':literal})
assert len(checks)==2 and all(x['pass'] for x in checks)
for r in report['checks']:
 if r['name'] in [x['name'] for x in checks]:r['pass']=True;r['reviewer_selector_correction']='Only the leading q i application is deparenthesized; carry (Q U L) i retains its function argument parentheses.'
report['status']='PASS';report['failed']=0;report['failures']=[]
report['reviewer_execution']['bounded_selector_correction']=1
report['reviewer_execution']['historical_full_checker_reruns']=0
report['reviewer_qualification']={'initial_report':fp((B/'reviewer_history/INITIAL_INDEPENDENT_DATA_REPORT.json').read_bytes()),'initial_failed_selectors':2,'cause':'Reviewer global replacement incorrectly removed parentheses inside carry (Q U L) i. Candidate source and audit were unchanged and are correct.','current_whole_checker_executed':False,'current_two_selectors_executed':True,'unchanged_128_records_reused':True}
(B/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
correction={'schema':1,'status':'PASS_REVIEWER_ONLY_LITERAL_EXPANSION_CORRECTION','before':before,'after':after,'before_checker':fp(old),'after_checker':fp(current),'exact_forward_inverse':True,'source':fp(source),'audit':fp(audit),'checks':checks,'checked':2,'failed':0,'native_executions':0,'historical_suite_reruns':0}
(B/'REVIEWER_SELECTOR_CORRECTION.json').write_text(json.dumps(correction,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({'final_check_count':130,'failed':0,'corrected_selectors':2,'unchanged_records_reused':128,'candidate_changed':False}))
