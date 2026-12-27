from pathlib import Path
import importlib.util,json,hashlib,sys
D=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).parent
spec=importlib.util.spec_from_file_location('data_only_original_review',D/'review_original.py');m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
raw=(D/'INPUTS.json').read_text();result=m.review(json.loads(raw),raw);body=json.dumps(result,indent=2,ensure_ascii=False)+'\n'
assert body==(D/'REVIEW.json').read_text(),'Whole independent report mismatch'
out={'schema':'p196-prefix-room-core-original-reproduction-v1','status':'PASS','python_version':sys.version,'checker':m.pin((D/'review_original.py').read_bytes()),'inputs':m.pin(raw),'report':m.pin(body),'checks':result['passed'],'findings':result['findings_count'],'whole_report_exact':True,'target_object_base64_complete':True,'old_binary_replay_scope':'Portable replay checks exact local hash observations for accepted old objects; it does not reacquire their bodies.','native':0,'provider_originals':0,'refs':0}
(D/'REPRODUCTION.json').write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out))
