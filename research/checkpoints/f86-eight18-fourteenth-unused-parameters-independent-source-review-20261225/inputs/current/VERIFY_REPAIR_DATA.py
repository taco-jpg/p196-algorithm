import hashlib,json,pathlib,re,sys
NAME='OuterElevenTenEightEighteenFourteenthSupport'
def fp(b):
 if isinstance(b,str):b=b.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
def verify(p):
 p=pathlib.Path(p);rows=[]
 def ck(n,c,d=None):
  rows.append({'name':n,'passed':bool(c),'detail':d})
  if not c:raise ValueError(n)
 for n,w in json.loads((p/'BODY_BINDINGS.json').read_text())['files'].items():ck('whole_file:'+n,fp((p/n).read_bytes())==w,w)
 old=(p/'prior/FailedSource.lean.txt').read_text();new=(p/(NAME+'.lean.txt')).read_text();ops=json.loads((p/'REPAIR_OPERATIONS.json').read_text())['operations'];s=old
 for i,o in enumerate(ops):
  j=o['offset'];ck('exact_old_token:'+str(i),s[j:j+len(o['old'])]==o['old']);ck('private_header:'+str(i),s.rfind('private theorem '+o['theorem'],0,j)>=0 and s.rfind(':=',0,j)<s.rfind('private theorem '+o['theorem'],0,j));ck('underscore_only:'+str(i),o['new']=='_'+o['old']);s=s[:j]+o['new']+s[j+len(o['old']):]
 ck('complete_forward',s==new)
 for i,o in reversed(list(enumerate(ops))):
  j=o['offset'];ck('exact_new_token:'+str(i),s[j:j+len(o['new'])]==o['new']);s=s[:j]+o['old']+s[j+len(o['new']):]
 ck('complete_inverse',s==old);ck('exactly_five_added_bytes',len(new.encode())==len(old.encode())+5 and len(ops)==5)
 pub='theorem actual196_0001000_ten_eight_eighteen_fourteenth_support';typ=lambda s:s[s.index(pub):s.index(':=',s.index(pub))];ck('complete_public_type',typ(new)==typ(old)==(p/'PUBLIC_TYPE.txt').read_text())
 audit=(p/'FullTypeAudit.lean.txt').read_text();ck('literal_audit_retained',fp(audit)['sha256']=='fe9e41f472f8b608ff4074d6d61aad2a512fe9d32c2aef21455dfe10b7fa6fe9')
 ck('imports_options_exact',re.findall(r'^(?:import|open|set_option|namespace|end) .+$',old,re.M)==re.findall(r'^(?:import|open|set_option|namespace|end) .+$',new,re.M))
 ck('no_escape',re.search(r'\b(?:sorry|admit|sorryAx|native_decide|ofReduceBool|unsafe|run_tac|implemented_by)\b|^axiom\b',new,re.M) is None)
 run=json.loads((p/'prior/OriginalRun.json').read_text());ck('failed_aggregate',run['status']=='failed');ck('one_native_process',run['native_processes_started']==1 and len(run['stages'])==1);ck('no_accepted_targets',run['targets']==[]);stage=run['stages'][0];ck('actual_compile_failure',stage['stage']=='compile' and stage['status']=='failed' and stage['returncode']==1);log=(p/'prior/OriginalCompileFailure.log').read_bytes();ck('original_log_join',fp(log)['sha256']==stage['log_sha256']);ck('exact_five_warning_errors',len(re.findall(r': error: unused variable `[^`]+`',log.decode()))==len(re.findall(r': error:',log.decode()))==5);ck('no_error_generated_axiom','sorryAx' not in log.decode())
 return {'schema':1,'status':'PASS_FIVE_PRIVATE_PARAMETER_REPAIR_DATA_ONLY_UNCOMPILED','check_count':len(rows),'failed':0,'source':fp(new),'audit':fp(audit),'checks':rows,'native_execution':0,'P196':'UNDECIDED'}
if __name__=='__main__':
 p=pathlib.Path(sys.argv[1]);r=verify(p);b=(json.dumps(r,indent=2,ensure_ascii=False)+'\n').encode();out=pathlib.Path(sys.argv[2]) if len(sys.argv)>2 else p/'AUTHOR_DATA_CHECKS.json';out.write_bytes(b);print(json.dumps({'status':r['status'],'checks':r['check_count'],'report':fp(b)}))
