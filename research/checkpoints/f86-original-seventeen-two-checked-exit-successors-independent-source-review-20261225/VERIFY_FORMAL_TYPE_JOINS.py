from pathlib import Path
import json,sys
from INDEPENDENT_SOURCE_DATA_CHECKER import header,binders,norm

r=Path(sys.argv[1]);p=r/'input'
old=json.loads((p/'reference/ParentActualHistoryApplications.json').read_text())['supplier']['source_type']
oldformals=binders(old)[0][:48]
suppliers=json.loads((p/'ACTUAL51_APPLICATIONS.json').read_text())['suppliers']
records=[]
for s in suppliers:
    current=binders(header((p/s['source_file']).read_text(),s['short_endpoint']))[0][:48]
    a=[(n,norm(t))for n,t in current];b=[(n,norm(t))for n,t in oldformals]
    records.append({'name':s['key']+'.all_first48_formal_types_equal_retained_derivation','passed':a==b,'actual':a,'expected':b})
result={'schema':1,'status':'PASS_SAME_HISTORY_FORMAL_TYPE_JOINS'if all(x['passed']for x in records)else'FAIL','checks':2,'failed':sum(not x['passed']for x in records),'records':records,'scope':'Current supplier formal types compared to the retained parent derivation interface. U26=9 and the two extra guards are checked separately in the main current review.','native_executions':0,'old_suite_reruns':0}
Path(sys.argv[2]).write_text(json.dumps(result,indent=2,ensure_ascii=False)+'\n')
print(json.dumps({k:result[k]for k in ['status','checks','failed']}));sys.exit(bool(result['failed']))
