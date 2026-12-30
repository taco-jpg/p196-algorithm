function maintenancePeer(c,H){
 const rows=[],a=(id,pass)=>rows.push({id,pass:!!pass}),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const pin=(s,p)=>{const q=H.fingerprint(s);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.git_blob_sha1===p.git_blob_sha1;};
 const repl=(s,b,n,k)=>{if(!b||s.split(b).length-1!==k)throw Error("Replacement occurrence");return s.split(b).join(n);};
 const w=c.worker,y=c.workflow,d=c.delta;
 for(const [id,body,p]of [["worker",w,d.worker_span.current],["workflow",y,d.workflow.current],["old_worker",c.oldWorker,d.worker_span.original],["old_workflow",c.oldWorkflow,d.workflow.original]])a("identity."+id,pin(body,p));
 a("inverse.worker_forward",repl(c.oldWorker,d.worker_span.before,d.worker_span.after,1)===w);
 a("inverse.worker_reverse",repl(w,d.worker_span.after,d.worker_span.before,1)===c.oldWorker);
 let f=c.oldWorkflow,r=y;for(const g of d.workflow.changes)f=repl(f,g.before,g.after,g.count);for(const g of [...d.workflow.changes].reverse())r=repl(r,g.after,g.before,g.count);
 a("inverse.workflow_forward",f===y);a("inverse.workflow_reverse",r===c.oldWorkflow);
 a("inverse.exact_groups",d.workflow.changes.length===3&&eq(d.workflow.changes.map(x=>x.count),[2,1,1]));
 a("candidate.commit",c.api.candidate.sha===c.desc.candidate.commit);
 a("candidate.tree",c.api.candidate.tree.sha===c.desc.candidate.tree);
 a("candidate.ordered_parents",eq(c.api.candidate.parents.map(x=>x.sha),c.desc.candidate.ordered_parents));
 const m=c.api.compare_file_metadata.map(x=>({git_blob_sha1:x.sha,path:x.filename})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 a("candidate.exact204_added",m.length===204&&c.api.compare_file_metadata.every(x=>x.status==="added"));
 a("candidate.exact_whole_map",JSON.stringify(m)+"\n"===c.mapText&&pin(c.mapText,c.desc.candidate.added_map));
 for(const p of ["tools","lean"]){const x=c.api.candidate_root_tree.tree.find(x=>x.path===p),z=c.api.first_parent_root_tree.tree.find(x=>x.path===p);a("candidate.subtree."+p,!!x&&!!z&&x.type==="tree"&&z.type==="tree"&&x.sha===z.sha);}
 for(const [path,v]of Object.entries(c.inputs))a("baseline."+path,pin(v.body,v.pin));
 for(const b of c.bodyRows)a("current_body."+b.path,b.pass);
 for(const s of c.patterns){const text=s.source==="workflow"?y:s.source==="verify"?c.verify:w;let part=text;if(s.start){const i=text.indexOf(s.start),j=text.indexOf(s.end,i+s.start.length);if(i<0||j<=i||text.indexOf(s.start,i+s.start.length)>=0)throw Error("Source anchor "+s.id);part=text.slice(i,j);}a(s.id,s.all.every(x=>part.includes(x))&&(s.none||[]).every(x=>!part.includes(x)));}
 a("workflow.current_pin_join",y.split(d.worker_span.current.sha256).length-1===2&&y.includes('"bytes": '+d.worker_span.current.bytes)&&y.includes(d.worker_span.current.git_blob_sha1));
 a("workflow.two_credential_free_checkouts",y.split("persist-credentials: false").length-1===2);
 a("workflow.no_install_remote_mutation",!/\b(?:curl|wget|pip install|git push|git update-ref|git commit|gh workflow run)\b/.test(y));
 a("authority.disabled",c.desc.authority.installation===false&&c.desc.authority.execution===false&&c.plan.status==="NOT_INSTALLED_NOT_STARTED");
 a("authority.live_fields_null",["actual_main_head","actual_main_tree","bootstrap_commit","current_genuine_peer","maintenance_run","checked_tree"].every(k=>c.desc.authority[k]===null));
 a("current.operative_pins",c.desc.operative_files.every(p=>pin(c.bodies[p.repository_path.endsWith(".py")?"MAIN_PREPARATION_MAINTENANCE.py":"WORKFLOW.yml.txt"],p)));
 a("current.plan_pins",c.plan.files.every(p=>pin(c.bodies[p.packet_path],p)));
 a("history.exact_ten_commits",eq(c.history.worker,c.history.verify)&&eq(c.history.worker,c.history.physical)&&c.history.worker.length===10);
 a("outputs.exact_five_audit_paths",eq(c.auditPaths,c.expectedAudit));
 return{schema:"p196-main-maintenance-genuine-current-static-review-v1",rows,count:rows.length,passed:rows.filter(x=>x.pass).length,status:rows.every(x=>x.pass)?"PASS_STATIC_ONLY":"FAIL",worker_execution:0,old_or_author_suites:0,provider:0,native:0,ref_mutation:0};
}
