from pathlib import Path
import json,sys
from INDEPENDENT_SOURCE_DATA_CHECKER import verify

r=Path(sys.argv[1]);out=Path(sys.argv[2]);report=verify(r)
# Reproduction recomputes every current predicate. This field describes the
# preserved original review execution, not the reproduction being requested.
h=json.loads((r/'REVIEWER_SELECTOR_CORRECTION.json').read_text())
report['reviewer_selector_history']={'initial_complete_report':'history/initial_review_selectors/INDEPENDENT_DATA_REPORT.json','initial_checks':h['current_predicate_execution']['initial_complete'],'initial_passed':h['current_predicate_execution']['passing_records_reused'],'initial_failed':len(h['initial_failed_names']),'unchanged_passing_records_reused':h['current_predicate_execution']['passing_records_reused'],'corrected_predicates_evaluated':h['current_predicate_execution']['corrected_only'],'current_source_changes':0,'full_corrected_checker_execution':False,'current_report_assembly':'455 unchanged passing records plus five independently reevaluated selector predicates'}
out.write_text(json.dumps(report,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:report[k]for k in ['status','checks','passed','failed','failed_names']}));sys.exit(bool(report['failed']))
