function reviewRepair(i,H,M,patch){
 const J=x=>JSON.stringify(x,null,2)+"\n",eq=(a,b)=>H.canon(a)===H.canon(b),fp=x=>H.fingerprint(x),checks=[],C=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(i.prefix+": "+name);},d=JSON.parse(i.delta),e=d.executable,t=JSON.parse(i.template),inst=JSON.parse(i.installation);
 C("Only one TARGETS runner edit",e.runner.groups.length===1&&e.runner.groups[0].old_text.startsWith("TARGETS = ")&&e.runner.groups[0].new_text.startsWith("TARGETS = ")&&e.runner.groups[0].occurrences===1);
 C("Only source hash and runner hash workflow edits",e.workflow.groups.length===2&&e.workflow.groups.every(x=>x.occurrences===2&&/^[a-f0-9]{64}$/.test(x.old_text)&&/^[a-f0-9]{64}$/.test(x.new_text)));
 for(const [kind,raw,old] of [["runner",i.runner,i.oldRunner],["workflow",i.workflow,i.oldWorkflow]]){
  C(kind+" complete baseline pin",eq(fp(old),e[kind].baseline));
  C(kind+" complete current pin",eq(fp(raw),e[kind].current));
  C(kind+" exact forward transformation",M.applyTextGroups(old,e[kind].groups)===raw);
  C(kind+" exact inverse transformation",M.applyTextGroups(raw,e[kind].groups,true)===old);
 }
 const old={};for(const md of d.metadata_documents){const raw=i.metadata[md.name];C(md.name+" complete current pin",eq(fp(raw),md.current));old[md.name]=patch(JSON.parse(raw),md,true,H);C(md.name+" complete prior metadata recovered",eq(fp(J(old[md.name])),md.baseline));C(md.name+" complete forward metadata replay",J(patch(old[md.name],md,false,H))===raw);}
 const parse=r=>{let x=r.match(/^TARGETS = (.*)$/m)[1];return x.startsWith("json.loads(")?JSON.parse(JSON.parse(x.slice(11,-1))):JSON.parse(x.replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false").replace(/\bNone\b/g,"null"));};
 const qs=parse(i.runner),q=qs[0],oq=parse(i.oldRunner)[0];C("One complete current target",qs.length===1&&q.module===oq.module);
 const allowed=["source_pin","source_git_sha1","source_review_blob","source_review_publication","source_review_path","source_review_origin","source_review_scope","source_origin_publication","source_origin_root","source_origin","audit_origin","source_status","audit_canonical_published_filename","source_publication"];
 C("Only exact source proof repair and reviewed authority differ",Object.keys(q).filter(k=>!eq(q[k],oq[k])).every(k=>allowed.includes(k))&&Object.keys(oq).every(k=>k in q));
 C("Source exact repaired bytes",eq(q.source_pin,[fp(i.source).bytes,fp(i.source).sha256])&&q.source_git_sha1===fp(i.source).git_blob_sha1);
 C("Full literal audit unchanged",eq(q.audit_pin,oq.audit_pin)&&q.audit_git_sha1===oq.audit_git_sha1&&q.audit_git_sha1===fp(i.audit).git_blob_sha1);
 C("Genuine repaired source peer",q.source_review_blob===fp(i.sourcePeer).git_blob_sha1&&JSON.parse(i.sourcePeer).status.startsWith("PASS"));
 const bb=d.actual_failed_baseline??d.actual_baseline;C("Actual original control review bound",fp(i.oldPeer).git_blob_sha1===bb.genuine_control_review.git_blob_sha1);
 C("Complete same four query orders",eq(q.source_commands,oq.source_commands)&&eq(q.audit_commands,oq.audit_commands)&&q.source_queries.length===4&&q.audit_queries.length===4&&eq(q.source_queries,oq.source_queries)&&eq(q.audit_queries,oq.audit_queries));
 const gates=r=>[...r.matchAll(/self\.stage\(base \+ "[^"]+", "leaf", "([^"]+)"/g)].map(x=>x[1]);C("All exact proof gates retained",eq(gates(i.runner),["compile","default_replay","full_literal_audit"])&&eq(gates(i.runner),gates(i.oldRunner)));
 C("Exact manifest selected records unchanged",eq(JSON.parse(i.manifest).objects,JSON.parse(i.oldManifest).objects)&&JSON.parse(i.manifest).objects.length===i.providers);
 C("All identity records unchanged",fp(i.identities).git_blob_sha1===i.identityGit);
 C("Exact provider parts unchanged",JSON.parse(i.manifest).objects.reduce((n,x)=>n+x.parts.length,0)===i.parts);
 C("All archive identity records unchanged",eq(JSON.parse(i.manifest).archives,JSON.parse(i.oldManifest).archives));
 C("Exact selected manifest bound",eq(t.closed_manifest_pin,[fp(i.manifest).bytes,fp(i.manifest).sha256]));
 C("Execution resource controls unchanged",eq(t.limits,old.template.limits)&&t.runner_budget_seconds===old.template.runner_budget_seconds);
 C("Runtime pin unchanged",t.standard_pins_sha256===old.template.standard_pins_sha256);
 C("Current complete runner and workflow bound",t.approved_runner_sha256===fp(i.runner).sha256&&t.approved_workflow_sha256===fp(i.workflow).sha256);
 C("New claim and ACT selected by new repaired source",t.claim_path.endsWith(fp(i.source).sha256+".json")&&t.activation_path.endsWith(fp(i.source).sha256+".json")&&t.claim_path!==old.template.claim_path);
 C("Disabled before fresh authority",t.enabled===false&&t.activation_id===null&&t.approved_preparation_commit===null&&t.owner_authorization===null&&t.current_control_review_pin===null);
 const current=fp(i.sourcePeer),auth=t.current_source_authority;C("Current source authority exact",eq(auth.source,fp(i.source))&&eq(auth.audit,fp(i.audit))&&eq(auth.source_peer,current));
 C("Historical failed source and charge retained",JSON.stringify(t).includes(i.priorCharge)&&JSON.stringify(t).includes(bb.head));
 C("No provider runs or new native admission in this review",i.providerRuns===0&&i.nativeRuns===0);
 const bodies=i.bodies;for(const row of inst.operative_files){const raw=bodies[row.path];C("Exact operative file "+row.path,typeof raw==="string"&&fp(raw).git_blob_sha1===row.git_blob_sha1&&fp(raw).bytes===row.bytes&&fp(raw).sha256===row.sha256);}
 return{schema:"p196-current-focused-repair-control-checks-v1",status:"PASS",checks,comparison_count:checks.length,metadata_documents:d.metadata_documents.length,provider_runs:0,native_runs:0,old_source_or_provider_suites_repeated:false};
}