import hashlib,json,pathlib,re,sys
NAME='OuterElevenTenEightSeventeenFourteenThreeNineSeventeenthSupport'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(p):
 p=pathlib.Path(p);checks=[]
 def ck(name,condition,detail=None):
  checks.append({'name':name,'passed':bool(condition),'detail':detail})
  if not condition:raise ValueError(name)
 bindings=json.loads((p/'BODY_BINDINGS.json').read_text())['files']
 for n,wanted in bindings.items():ck('whole_file:'+n,fp((p/n).read_bytes())==wanted,wanted)
 original=(p/'prior/FailedSource.lean.txt').read_text();current=(p/f'{NAME}.lean.txt').read_text();audit=(p/'FullTypeAudit.lean.txt').read_text();ops=json.loads((p/'REPAIR_OPERATIONS.json').read_text())['operations'];s=original
 for i,op in enumerate(ops):
  j=op['offset'];ck('forward_span:'+str(i),s[j:j+len(op['before'])]==op['before'],op['kind']);s=s[:j]+op['after']+s[j+len(op['before']):]
 ck('whole_forward',s==current)
 for i,op in reversed(list(enumerate(ops))):
  j=op['offset'];ck('inverse_span:'+str(i),s[j:j+len(op['after'])]==op['after'],op['kind']);s=s[:j]+op['before']+s[j+len(op['after']):]
 ck('whole_inverse',s==original)
 def heads(s):return {m.group(0):s[m.start():s.index(':=',m.end())] for m in re.finditer(r'^(?:private )?theorem \w+',s,re.M)}
 oldh,newh=heads(original),heads(current);ck('declaration_inventory',list(oldh)==list(newh))
 for n,t in oldh.items():ck('complete_header:'+n,newh[n]==t)
 types=json.loads((p/'PUBLIC_TYPES.json').read_text());oldtypes=json.loads((p/'prior/PUBLIC_TYPES.json').read_text());ep=types['endpoint'].split('.')[-1]
 for k in ('complete_source_type','complete_literal_audit_type','prior_complete_source_type','prior_complete_literal_audit_type','new_appendix','audit'):ck('retained_type_field:'+k,types[k]==oldtypes[k])
 ck('source_literal_full_type',('theorem '+ep+types['complete_source_type']+' := by') in current)
 ck('literal_full_audit_type',types['complete_literal_audit_type'] in audit)
 ck('full_original_boundary',(types['original_binders'],types['original_premises'],types['conclusion_implications'])==(17,14,5))
 ck('current_type_source_binding',types['source']=={'file':NAME+'.lean.txt',**fp(current)})
 ck('audit_binding',types['audit']=={'file':'FullTypeAudit.lean.txt',**fp(audit)})
 ck('imports_options_namespaces_exact',re.findall(r'^(?:import|open|set_option|namespace|end) .+$',current,re.M)==re.findall(r'^(?:import|open|set_option|namespace|end) .+$',original,re.M))
 ck('no_source_escape',re.search(r'\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|implemented_by|unsafe|run_tac)\b|^axiom\b',current,re.M) is None)
 closure=json.loads((p/'EXACT_SOURCE_CLOSURE.json').read_text());prior=json.loads((p/'PRIOR_EXACT_SOURCE_CLOSURE.json').read_text());rev=json.loads(json.dumps(closure));rev['current_target']['source']=prior['current_target']['source'];rev['qualification']=prior['qualification'];ck('exact_closure_inverse',rev==prior)
 ck('closure_current_source_binding',closure['current_target']['source']==types['source'])
 run=json.loads((p/'prior/OriginalRun.json').read_text());ck('failed_original_aggregate',run['status']=='failed');ck('four_actual_stages',len(run['stages'])==4 and run['native_processes_started']==4)
 for i,r in enumerate(run['stages']):ck('actual_stage:'+str(i),r['status']==('passed' if i<3 else 'failed') and r['returncode']==(0 if i<3 else 1))
 ck('original_error_binding',run['stages'][-1]['log_sha256']==fp((p/'prior/OriginalCompileFailure.log').read_bytes())['sha256'])
 ck('first_target_only',len(run['targets'])==1 and run['targets'][0]['module'].endswith('ThreeFifteenthSupport'))
 ck('thirty_five_type_annotations',sum(o['kind']=='concrete_definitional_row_type' for o in ops)==35)
 return {'schema':1,'status':'PASS_SOURCE_REPAIR_DATA_ONLY_UNCOMPILED','check_count':len(checks),'failed':0,'source':fp(current),'audit':fp(audit),'checks':checks,'native_execution':0,'P196':'UNDECIDED'}
if __name__=='__main__':
 p=pathlib.Path(sys.argv[1]);r=verify(p);b=(json.dumps(r,indent=2,ensure_ascii=False)+'\n').encode();out=pathlib.Path(sys.argv[2]) if len(sys.argv)>2 else p/'AUTHOR_DATA_CHECKS.json';out.write_bytes(b);print(json.dumps({'status':r['status'],'check_count':r['check_count'],'report':fp(b)}))
