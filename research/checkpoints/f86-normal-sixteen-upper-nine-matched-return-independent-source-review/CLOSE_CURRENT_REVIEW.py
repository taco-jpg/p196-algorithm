from pathlib import Path
import ast, hashlib, json, re

BASE=Path('/workspace/scratch/uniform-upper-nine-matched-return-independent-review-0001')
PACKET=BASE/'packet'
CAND=Path('/workspace/scratch/cap-normal-sixteen-upper-nine-matched-return-0001/packet')

# Load only pure parsing/expansion functions from this reviewer's checker.
# The author checker and the earlier 255 passing predicates are not executed.
own=(BASE/'REVIEW_CURRENT.py').read_text()
parsed=ast.parse(own)
names={'fp','tokens','close_at','strip_outer','split_top','declarations','subst_terms','expand'}
selected=[n for n in parsed.body if isinstance(n,ast.FunctionDef) and n.name in names]
selected += [n for n in parsed.body if isinstance(n,ast.Assign) and any(isinstance(t,ast.Name) and t.id=='DECL' for t in n.targets)]
ns={'re':re,'hashlib':hashlib}
exec(compile(ast.Module(body=selected,type_ignores=[]),str(BASE/'REVIEW_CURRENT.py'),'exec'),ns)
ns['templates']=json.loads((CAND/'LITERAL_EXPANSION_TEMPLATES.json').read_text())['templates']
source=(CAND/'source/NormalSixteenUpperNineMatchedReturn.lean').read_text()
audit=(CAND/'audit/NormalSixteenUpperNineMatchedReturnAudit.lean').read_text()
name='same_u26_nine_one_nine_upper_matched_returns'
sd=ns['declarations'](source)[name]
ad=ns['declarations'](audit)['literal_'+name]
fresh=[{'name':'literal.actual51_expanded_telescope','passed':ns['expand'](sd['telescope'])==ns['expand'](ad['telescope']),
        'evidence':'Both exact inherited telescopes expanded with independently validated definition bodies.'}]
history=json.loads((CAND/'AUTHOR_DATA_SELECTOR_CORRECTION.json').read_text())
before=(CAND/'history/INITIAL_AUTHOR_DATA_CHECKER.js').read_text()
after=(CAND/'AUTHOR_DATA_CHECKER.js').read_text()
trim_before=before[:-1] if before.endswith('\n') else before
trim_after=after[:-1] if after.endswith('\n') else after
fresh.append({'name':'history.checker_before_pre_final_LF_binding','passed':ns['fp'](trim_before)==history['before']})
fresh.append({'name':'history.checker_after_pre_final_LF_binding','passed':ns['fp'](trim_after)==history['after']})
reconstructed=trim_before
for op in history['operations']:
    if reconstructed.count(op['before'])!=1:
        raise RuntimeError('Expected unique historical selector replacement')
    reconstructed=reconstructed.replace(op['before'],op['after'],1)
fresh.append({'name':'history.checker_exact_two_operations_then_final_LF','passed':reconstructed+'\n'==after})
fresh.append({'name':'history.exact_final_LF_qualification','passed':before==trim_before+'\n' and after==trim_after+'\n'})
initial=json.loads((PACKET/'history/INITIAL_INDEPENDENT_DATA_REPORT.json').read_text())
reused=[r for r in initial['records'] if r['passed']]
assert len(reused)==255 and len(initial['records'])==256
records=reused+fresh
report={**initial,'status':'PASS_SOURCE_ONLY' if all(r['passed'] for r in records) else 'REVIEWER_CHECKS_NEED_INSPECTION',
        'check_count':len(records),'passed':sum(r['passed'] for r in records),'failed':sum(not r['passed'] for r in records),
        'records':records,'execution_history':{'initial_predicates':256,'initial_passed':255,'initial_failed':1,
          'passing_records_reused_without_rerun':255,'current_fresh_predicates':len(fresh),
          'author_111_executions':0,'native_executions':0,'candidate_changes':0}}
(PACKET/'INDEPENDENT_DATA_REPORT.json').write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
qualification={'schema':1,'status':'EXACT_HISTORICAL_TEXT_SCOPE_QUALIFICATION',
  'metadata_file':'AUTHOR_DATA_SELECTOR_CORRECTION.json',
  'meaning':'The before/after fingerprints describe the historical checker strings before the final file LF. The immutable before/after file bodies each add exactly one LF. The two operations recover the entire current file after that explicit LF; current recipe/readback fingerprints bind the actual file bytes.',
  'before_file':ns['fp'](before),'after_file':ns['fp'](after),
  'before_historical_string':ns['fp'](trim_before),'after_historical_string':ns['fp'](trim_after),
  'source_audit_or_checker_mutation':False,'author_checker_executed':False}
(PACKET/'HISTORICAL_CHECKER_LF_SCOPE.json').write_text(json.dumps(qualification,indent=2)+'\n')
print(json.dumps({'checks':report['check_count'],'passed':report['passed'],'failed':report['failed'],
  'fresh_predicates':len(fresh),'reused_predicates':len(reused),'failed_names':[r['name'] for r in records if not r['passed']]}))
