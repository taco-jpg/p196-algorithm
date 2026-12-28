from pathlib import Path
import hashlib,json,shutil
B=Path(__file__).resolve().parent;P=B/'packet'
def fp(b):return dict(bytes=len(b),sha256=hashlib.sha256(b).hexdigest(),git_blob_sha1=hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),mode='100644')
def rows():return [dict(path=str(p.relative_to(P)),**fp(p.read_bytes())) for p in sorted(P.rglob('*')) if p.is_file()]
def put(n,v):
 p=P/n;assert not p.exists();p.write_text(json.dumps(v,indent=2,ensure_ascii=False)+'\n')
assert not (P/'FINALIZE_DATA_METADATA.py').exists();shutil.copyfile(__file__,P/'FINALIZE_DATA_METADATA.py')
report=json.loads((P/'AUTHOR_DATA_REPORT.json').read_text());assert report['failed']==0 and report['check_count']>170
inputs=[r for r in rows() if r['path'] not in ['AUTHOR_DATA_REPORT.json','CHECK_COMPONENT_DATA.py']]
put('AUTHOR_DATA_INPUT_RECIPE.json',dict(schema=1,entry='verify(packet_directory)',command=['python3','CHECK_COMPONENT_DATA.py','PACKET_DIRECTORY','OUTPUT_REPORT.json'],checker=fp((P/'CHECK_COMPONENT_DATA.py').read_bytes()),ordered_whole_inputs=inputs,input_count=len(inputs),expected_report=fp((P/'AUTHOR_DATA_REPORT.json').read_bytes()),expected_checks=report['check_count'],expected_failed=0,actual_author_execution_count=1,historical_suite_runs=0,Lean_calls=0))
put('SOURCE_PACKET_MANIFEST.json',dict(schema=1,root='research/checkpoints/f86-general-normal-sixteen-eighteen-return-successor',parent='8d078ebae14123f584a679013cf71ff74644c13d',status='CHECKED_CONDITIONAL_COMPONENT',rows=rows(),manifest_self_excluded=True,full_original196_chain_compiled=False,independent_review_pending=True,preexecution_fields_historical=True))
(B/'PACKET_MANIFEST.json').write_text(json.dumps(dict(schema=1,rows=rows()),indent=2)+'\n')
print(json.dumps(dict(files=len(rows()),inputs=len(inputs),bytes=sum(x['bytes'] for x in rows()),checks=report['check_count'],failed=0)))
