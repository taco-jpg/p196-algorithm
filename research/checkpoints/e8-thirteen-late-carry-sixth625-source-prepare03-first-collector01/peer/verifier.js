function verifyQ13Collector(input,G){
 const checks=[];function check(id,ok,detail){checks.push({id,pass:!!ok,...(detail===undefined?{}:{detail})});}
 const inv=JSON.parse(input.inverse.text);
 function pin(role,p){const a=G.textPin(input[role].text);check(role+".git",a.git_blob===(p.git_blob??p.git_blob_sha));check(role+".sha256",a.sha256===p.sha256);check(role+".bytes",a.bytes===p.bytes);}
 for(const role of ["publisher","workflow","baseline_publisher","baseline_workflow","inverse"])pin(role,input[role].pin);
 pin("publisher",inv.publisher);pin("workflow",inv.workflow);pin("baseline_publisher",inv.publisher_baseline);pin("baseline_workflow",inv.workflow_baseline);
 for(const role of ["publisher","workflow"]){
  const baseline=input["baseline_"+role].text,current=input[role].text,ops=inv[role+"_operations"];
  let forward=baseline;const stages=[];
  for(const [oi,op]of ops.entries()){
   const before=forward,rs=op.regions;
   check(role+"."+oi+".nonempty",rs.length>0);
   check(role+"."+oi+".unique_order",rs.every((x,i)=>i===0||rs[i-1].before_start+rs[i-1].before.length<=x.before_start));
   for(const[j,x]of rs.entries()){check(role+"."+oi+"."+j+".old",before.slice(x.before_start,x.before_start+x.before.length)===x.before);check(role+"."+oi+"."+j+".changed",x.before!==x.after);}
   for(const x of [...rs].reverse())forward=forward.slice(0,x.before_start)+x.after+forward.slice(x.before_start+x.before.length);
   for(const[j,x]of rs.entries())check(role+"."+oi+"."+j+".new",forward.slice(x.after_start,x.after_start+x.after.length)===x.after);
   stages.push({before,after:forward});
  }
  check(role+".full_forward",forward===current);
  let reverse=current;
  for(let oi=ops.length-1;oi>=0;oi--){for(const x of [...ops[oi].regions].reverse()){check(role+"."+oi+".reverse_region."+x.after_start,reverse.slice(x.after_start,x.after_start+x.after.length)===x.after);reverse=reverse.slice(0,x.after_start)+x.before+reverse.slice(x.after_start+x.after.length);}check(role+"."+oi+".reverse_stage",reverse===stages[oi].before);}
  check(role+".full_reverse",reverse===baseline);
 }
 function funcs(s){
  const rows=[];for(const m of s.matchAll(/^([ \t]*)def ([A-Za-z_][A-Za-z0-9_]*)\([^\n]*\):/gm)){
   const indent=m[1].length,start=m.index,header=m[0].slice(indent);let end=s.length,pos=s.indexOf("\n",start)+1;
   while(pos>0&&pos<s.length){const next=s.indexOf("\n",pos),line=s.slice(pos,next<0?s.length:next);if(line.trim()&&!line.trimStart().startsWith("#")&&(line.match(/^[ \t]*/)[0].length<=indent)){end=pos;break;}if(next<0)break;pos=next+1;}
   rows.push({name:m[2],indent,header,body:s.slice(start,end).trimEnd()});
  }return rows;
 }
 const old=funcs(input.baseline_publisher.text),cur=funcs(input.publisher.text);
 check("functions.exact11",old.length===11&&cur.length===11);
 for(const [i,x]of old.entries()){const y=cur[i];check("function."+x.name+".name",y?.name===x.name);check("function."+x.name+".header",y?.header===x.header);if(x.name!=="main")check("function."+x.name+".full_body",y?.body===x.body);}
 check("class.NoRedirect",input.publisher.text.slice(input.publisher.text.indexOf("class NoRedirect"),input.publisher.text.indexOf("\ndef sha"))===input.baseline_publisher.text.slice(input.baseline_publisher.text.indexOf("class NoRedirect"),input.baseline_publisher.text.indexOf("\ndef sha")));
 const s=input.publisher.text,b=input.baseline_publisher.text;
 const start=s.indexOf("        for aid in (18098846626, 18098741770):"),bs=b.indexOf("        for aid in (18096066192, 18096040093):");
 check("receipt.first.explicit_tuple",start>0);check("receipt.id_descending",18098846626>18098741770);
 const body=s.slice(s.indexOf("\n",start)+1,s.indexOf("\n        flush()\n",start));
 const oldbody=b.slice(b.indexOf("\n",bs)+1,b.indexOf("\n        flush()\n",bs));
 check("archive.complete_body_identity",body===oldbody,{bytes:G.textPin(body).bytes});
 check("archive.raw_zip_flush_before_open",body.indexOf('            flush()\n')<body.indexOf('            with zipfile.ZipFile'));
 check("archive.directory_flush_before_guards",body.indexOf('                flush()\n')<body.indexOf('                assert 0 < len(infos) <= 10000'));
 check("archive.receipt_member_flush_qualification",body.includes('STATE["artifacts"][-1]["status"] = "EXACT_ARCHIVE_AND_MEMBERS_PREPARED"; save()')&&!body.endsWith("flush()"));
 const required=[
  'ORIGINAL_RUN = 52410116126','ORIGINAL_JOB = 162119800010','ORIGINAL_HEAD = "53650936a7327724b2ccde1d65920dbbff05a897"',
  '18098846626: (493, "eccb99f43be7b3a5f83aef5c47cefd66f64a9e74d43614239d1232fa4cca8698", "original_upload_receipt")',
  '18098741770: (8680822, "e574a2187a171673d60b2aac1e66b05c076f258408a92a7c8a1353548bf804c8", "original_output")',
  'PREFIX = "reports/research/EightThirteenLateCarrySixth625Prepare03/52410116126"',
  'assert original["status"] == "completed" and original["conclusion"] == "success"',
  'assert jobs["jobs"][0]["conclusion"] == "success"',
  'assert original["head_branch"] == "research/e8-thirteen-late-carry-sixth625-source-prepare03"',
  'assert original["path"] == ".github/workflows/research-e8-thirteen-late-carry-sixth625-source-prepare03.yml"',
  'assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
  'assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"',
  'assert os.environ["GITHUB_EVENT_NAME"] == "push"',
  'TOKEN = os.environ.pop("GH_TOKEN")',
  'MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2',
  'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))',
  'resource.setrlimit(resource.RLIMIT_CPU, (600, 600))',
  'signal.setitimer(signal.ITIMER_REAL, 1200)',
  'assert path in ("/git/blobs", "/git/trees")',
  'assert path.startswith(("/actions/", "/git/commits/"))',
  'FAILED_PRESERVE_ORIGINAL_ATTEMPT_NO_RETRY'
 ];
 required.forEach((x,i)=>check("fixed_guard."+i,s.includes(x)));
 const wf=input.workflow.text;
 [
  "p.stat().st_size == 16887",input.publisher.pin.sha256,
  "timeout --signal=TERM --kill-after=30s 1260s python3",
  "timeout-minutes: 30","cancel-in-progress: false","persist-credentials: false",
  "r['commit_writes']==r['ref_writes']==r['proof_calls']==r['intake_calls']==r['source_helper_calls']==0",
  "r['output_tree']==r['current_tree']"
 ].forEach((x,i)=>check("workflow_guard."+i,wf.includes(x)));
 check("publisher_only_declared_regions",inv.publisher_operations.length===12&&inv.publisher_operations.reduce((n,x)=>n+x.regions.length,0)===16);
 check("workflow_only_declared_regions",inv.workflow_operations.length===5&&inv.workflow_operations.reduce((n,x)=>n+x.regions.length,0)===14);
 check("prior_cache_identity_qualified",inv.prior_identity_not_claimed===true);
 return {schema:"p196.e8.q13-prep03-collector-narrow-independent-checks.v1",execution:"PURE_JAVASCRIPT_STATIC_REVIEW_NO_PYTHON_OR_RUNTIME",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,functions:cur.map(x=>({name:x.name,header:x.header,complete_definition_pin:G.textPin(x.body)})),archive_body_pin:G.textPin(body),candidate_review:"NOT_IN_THIS_NARROW_REVIEW",actual_source_freeze:null,proof_acceptance:null};
}
