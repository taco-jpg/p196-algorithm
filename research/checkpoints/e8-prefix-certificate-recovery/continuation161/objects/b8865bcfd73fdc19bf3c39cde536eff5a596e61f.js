function verify(d){
 const checks=[]; const stable=x=>JSON.stringify(x&&typeof x==="object"?(Array.isArray(x)?x.map(y=>JSON.parse(stable(y))):Object.fromEntries(Object.keys(x).sort().map(k=>[k,JSON.parse(stable(x[k]))]))):x);
 const ck=(label,ok,detail)=>{checks.push({label,status:ok?"PASS":"FAIL",...(detail===undefined?{}:{detail})});}; const eq=(label,a,b)=>ck(label,stable(a)===stable(b));
 const {freeze:f,phase:q,validation:v,staging:s,plan:p,required:r,map:m,commit:c,changed:z,upload:u,receipt:o,graft:g,author:a,pins}=d;
 ck("original preparation identity",o.original_head==="a98051ca29bdabad39b9e4a951db62a464f5e650"&&String(o.original_run)==="52240269960"&&String(o.original_job)==="161547895026");
 ck("complete original graft",g.status==="PASS"&&g.file_count===393&&g.check_count===438&&g.graft==="e272e1d7a28b72225b9440d07266b8b5e328c7d5",g.graft);
 ck("original prefix",g.prefix==="reports/research/EightSevenSixteenCrop623Source02/52240269960");
 for(const [label,pin] of Object.entries(pins)){const hit=o.files.filter(x=>x.git_blob_sha===pin.git_blob);ck("full original body pin "+label,hit.some(x=>x.bytes===pin.bytes&&x.sha256===pin.sha256));}
 const id=a.accepted_input.identity;for(const [label,x]of[["freeze",f.actual_input],["phase",q.accepted_input],["staging",s.native_input],["required",r.input],["plan",p.native_input]])eq(label+" actual Crop623 identity",x,id);
 ck("actual Crop623 map count",Object.keys(m).length===623);ck("required101 count",r.count===101&&Object.keys(r.records).length===101&&r.original_record_count===100&&r.accepted_crop_count===1);
 ck("no new canonical map",r.canonical_map_created===false);eq("required source targets",r.target_order,p.target_order);
 eq("required pending provider list",r.pending_external_source_dependencies,[]);eq("staging pending provider list",p.seven_sixteen_crop623_staging.pending_external_source_dependencies,[]);
 for(const [name,rec]of Object.entries(r.records)){eq("required complete record "+name,rec,m[name]);eq("actual staging complete record "+name,s.accepted_dependency_bindings[name],m[name]);}
 eq("actual staging complete set",Object.keys(s.accepted_dependency_bindings).sort(),Object.keys(r.records).sort());eq("plan exact dependency names",p.seven_sixteen_crop623_staging.accepted_dependency_names.slice().sort(),Object.keys(r.records).sort());
 const closure=new Set(),visiting=new Set();function walk(n){if(!n.startsWith("P196."))return;if(closure.has(n))return;ck("dependency acyclic "+n,!visiting.has(n));if(visiting.has(n))return;visiting.add(n);ck("dependency present "+n,!!m[n]);if(m[n])for(const j of m[n].imports||[])walk(j);visiting.delete(n);closure.add(n);}
 const target="P196.NeutralNineCap.EightBulkSevenSixteenSecondCover",t=p.modules[target];eq("only selected target",p.target_order,[target]);eq("only plan module",Object.keys(p.modules),[target]);eq("direct target import",t.imports,["P196.NeutralNineCap.EightBulkLeftBoundaryCropClock"]);for(const j of t.imports)walk(j);eq("independently derived dependency closure",Array.from(closure).sort(),Object.keys(r.records).sort());
 eq("exact public endpoints",t.endpoints,a.public_endpoints);ck("exact source identity",t.sha256===pins.source.sha256&&t.bytes===pins.source.bytes&&pins.source.git_blob==="33ef4d12451c2064fc0b31e7c9c15c88109afb9d");
 eq("actual source commit",f.source_commit,c.source_commit);eq("actual source tree",f.source_tree,c.source_tree);eq("actual local source branch",f.branch,c.local_branch);eq("actual parent",f.parent_commit,c.parent_commit);
 ck("LOCAL source is frozen not compiled",f.status==="SEVEN_SIXTEEN_CROP623_FROZEN_NOT_COMPILED"&&c.status==="LOCAL_SOURCE_COMMIT_CREATED_NOT_COMPILED");
 ck("exact compiler scope",f.target_count===1&&f.proof_modules===1&&f.literal_modules===0&&f.printed_endpoints===2&&f.required_project_dependencies===101&&q.target_count===1&&q.printed_endpoints===2);
 for(const [name,x]of[["freeze",f],["phase",q]])for(const key of["compiler_invocations","checker_invocations","original_intake_main_invocations"])ck(name+" zero "+key,x[key]===0);
 for(const key of["predicate_or_graph_queries","remote_ref_mutations"])ck("freeze zero "+key,f[key]===0);
 for(const key of["compiler_invoked","checker_invoked","intake_main_invoked","predicate_evaluated","source_commit_or_context_created","git_mutation","new_acceptance_claimed"])ck("staging zero "+key,s[key]===false);
 ck("source remains uncompiled",f.all_new_targets_uncompiled===true&&s.all_new_targets_uncompiled===true&&u.new_targets_uncompiled===true);
 ck("zero acceptance credit",f.new_acceptance_claimed===false&&q.acceptance_claimed===false&&u.new_acceptance_claimed===false&&c.new_acceptance_claimed===false);
 for(const key of["builds","replays","axiom_audits","printed_endpoints","selected_proof_modules"])ck("maintenance zero "+key,v[key]===0);
 ck("zero-proof source maintenance pass",v.status==="SOURCE_MAINTENANCE_PASS_ZERO_PROOF_SCOPE");
 ck("source preparation upload passed",u.status==="SEVEN_SIXTEEN_SOURCE_PREPARATION_AND_PRESERVATION_PASS"&&u.proof_actions===0&&u.original_intake_main_calls===0&&u.original_accepted_proofs_retried===false);
 ck("all accepted source files preserved",f.all_preexisting_sources_preserved&&s.all_accepted_source_files_preserved&&z.all_preexisting_sources_preserved);
 eq("changed selected source",z.selected_new_source_modules,[target]);
 for(const [label,x]of[["freeze",f],["phase",q],["staging",s]])ck(label+" actual source plan identity",x.source_input_plan_sha256===pins.plan.sha256);
 ck("freeze plan byte length",f.source_plan.bytes===pins.plan.bytes);
 ck("actual changed-files binding",f.changed_files_sha256===pins.changed.sha256);ck("actual staging binding",f.staging_review_sha256===pins.staging.sha256&&q.staging_review_sha256===pins.staging.sha256);ck("actual maintenance binding",f.source_validation_sha256===pins.validation.sha256);
 const changedByPath=Object.fromEntries(z.files.map(x=>[x.path,x]));for(const x of s.writes){const y=changedByPath[x.path];ck("staged write bound "+x.path,!!y&&y.bytes===x.bytes&&y.sha256===x.sha256);}
 const sourceWrite=s.writes.filter(x=>x.path===t.path);ck("one exact selected source write",sourceWrite.length===1&&sourceWrite[0].sha256===t.sha256&&sourceWrite[0].bytes===t.bytes);
 const bundle=o.files.filter(x=>x.path.endsWith("/"+f.bundle.path));ck("opaque bundle metadata bound",bundle.length===1&&bundle[0].git_blob_sha==="793ff124cec648d57fada3233c03d54f16f7cdc3"&&bundle[0].bytes===f.bundle.bytes&&bundle[0].sha256===f.bundle.sha256);
 ck("canonical graft zero body reads",g.opaque_body_reads===0&&g.original_downloads===0);
 return {schema:"e8-leading716-source02-actual-freeze-semantic-checks-v1",status:checks.every(x=>x.status==="PASS")?"PASS":"FAIL",checks,check_count:checks.length,derived_closure_count:closure.size,p196_status:"UNDECIDED",new_kernel_results:0};
}
