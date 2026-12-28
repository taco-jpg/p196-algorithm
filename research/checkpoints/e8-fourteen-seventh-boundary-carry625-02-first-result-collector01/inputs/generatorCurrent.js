function deriveQ14Native02Collector(I,T,G){
 const c=JSON.parse(T.config),bp=T.baseline_publisher,bw=T.baseline_workflow;
 const eq=(p,q)=>["git_blob","sha256","bytes"].every(k=>p[k]===q[k]);
 if(!eq(G.textPin(bp),I.baseline_publisher)||!eq(G.textPin(bw),I.baseline_workflow)||!eq(G.textPin(T.config),I.config))throw Error("exact immutable input mismatch");
 if(c.executed_baseline.candidate.commit!=="ee4da634c6dc38b71ea500f9c6ce112e5fb01fab"||c.producer.conclusion!=="failure"||c.producer.attempt!==1)throw Error("executed baseline/terminal");
 if(c.archives.length!==2||c.archives[0].id!==18085403579||c.archives[1].id!==18085938330||!c.archives.every(a=>Number.isSafeInteger(a.bytes)&&a.bytes>0&&/^[0-9a-f]{64}$/.test(a.sha256)))throw Error("original tuples");
 const groups={publisher:[],workflow:[]};
 function edit(role,s,label,before,after,count){if(before===after)throw Error("empty change "+label);const positions=[];for(let at=0;(at=s.indexOf(before,at))>=0;at+=before.length)positions.push(at);if(positions.length!==count)throw Error("literal count "+label+" "+positions.length);const out=s.split(before).join(after);groups[role].push({label,before,after,count,positions_utf16:positions,after_positions_utf16:positions.map((p,i)=>p+i*(after.length-before.length)),before_source:G.textPin(s),after_source:G.textPin(out)});return out;}
 let p=bp,w=bw;
 p=edit("publisher",p,"subject_description","Preserve exact successful Heads SOURCE03 native03 over Seam625 artifacts as immutable Git objects only.","Preserve exact "+c.subject+" artifacts as immutable Git objects only.",1);
 p=edit("publisher",p,"collector_identity","e8-heads-source03-seam625-native03-first-result-collector01",c.namespace,3);
 p=edit("publisher",p,"producer_run","ORIGINAL_RUN = 52359174997","ORIGINAL_RUN = "+c.producer.run,1);
 p=edit("publisher",p,"producer_job","ORIGINAL_JOB = 161946382398","ORIGINAL_JOB = "+c.producer.job,1);
 p=edit("publisher",p,"producer_head",'ORIGINAL_HEAD = "34172ac614d36a39701df0bc246277a5ae1a8886"','ORIGINAL_HEAD = "'+c.producer.head+'"',1);
 const oldExpected=bp.match(/^EXPECTED = \{\n[\s\S]*?^\}/m)?.[0];if(!oldExpected)throw Error("EXPECTED");
 const nextExpected="EXPECTED = {\n"+c.archives.map(a=>"    "+a.id+': ('+a.bytes+', "'+a.sha256+'", "'+a.label+'"),').join("\n")+"\n}";
 p=edit("publisher",p,"exact_original_archive_tuples",oldExpected,nextExpected,1);
 p=edit("publisher",p,"immutable_original_prefix",'PREFIX = "reports/research/EightHeadsSource03Seam625Native03/52359174997"','PREFIX = "'+c.output_prefix+'"',1);
 p=edit("publisher",p,"producer_branch",'assert original["head_branch"] == "research/e8-heads-source03-seam625-native03"','assert original["head_branch"] == "'+c.producer.branch+'"',1);
 p=edit("publisher",p,"producer_workflow",'assert original["path"] == ".github/workflows/research-e8-heads-source03-seam625-native03.yml"','assert original["path"] == "'+c.producer.workflow+'"',1);
 p=edit("publisher",p,"terminal_original_run",'original["conclusion"] == "success"','original["conclusion"] == "failure"',1);
 p=edit("publisher",p,"terminal_original_job",'jobs["jobs"][0]["conclusion"] == "success"','jobs["jobs"][0]["conclusion"] == "failure"',1);
 const pp=G.textPin(p);
 w=edit("workflow",w,"subject_description","E8 immutable original successful Heads SOURCE03 native03 over Seam625 result publication","E8 immutable original "+c.subject+" result publication",1);
 w=edit("workflow",w,"collector_identity","e8-heads-source03-seam625-native03-first-result-collector01",c.namespace,7);
 w=edit("workflow",w,"publisher_directory","research/ci/e8_heads_source03_seam625_native03_first_result_collector01_v1",c.control_directory,4);
 w=edit("workflow",w,"publisher_byte_guard","assert p.stat().st_size == 15210","assert p.stat().st_size == "+pp.bytes,1);
 w=edit("workflow",w,"publisher_digest_guard","84081b315abd484f6e1a17ea3d753de1bcd2a9269aa35aeb2a67a10a742ef6c6",pp.sha256,1);
 return{schema:"p196.e8-q14-native02-first-collector.derivation.v1",publisher:p,workflow:w,pins:{publisher:pp,workflow:G.textPin(w)},baseline:{publisher:G.textPin(bp),workflow:G.textPin(bw)},groups,actual_acquisition_order:c.archives.map(a=>a.id),archive_loop_changed:false,poststage:false};
}