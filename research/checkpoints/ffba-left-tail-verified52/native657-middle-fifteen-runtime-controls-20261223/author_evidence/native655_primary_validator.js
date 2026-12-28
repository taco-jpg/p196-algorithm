function validateNative655(input,H) {
 const out=[]; const check=(name,pass,detail)=>{out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),old=input.oldPlan,now=input.plan;
 check("frozen_parent",now.base_authority.commit==="dc55467e98afba21fce0177d9244c69000b53e91");
 check("frozen_tree",now.base_authority.tree==="6d200f0fbd2f7e8f0645a474c657723a90238779");
 check("current700_authority_literal",same(now.authority,old.authority));
 check("single_Copy367_provider_literal",same(now.providers,old.providers));
 check("provider_catalog_literal",same(now.provider_catalog,old.provider_catalog));
 check("runtime_transport_literal",same(now.runtime,old.runtime));
 check("all_resources_literal",same(now.resources,old.resources));
 check("builder_literal",same(now.builder,old.builder));
 check("acceptance_literal",same(now.acceptance,old.acceptance));
 check("exact29",now.targets.length===29);
 check("exact345bodies",now.targets.reduce((n,t)=>n+t.theorem_body_count,0)===345);
 check("exact189audits",now.targets.reduce((n,t)=>n+t.expected_audits.length,0)===189);
 check("exact789298sourcebytes",now.targets.reduce((n,t)=>n+t.source_bytes,0)===789298);
 const actualSource=H.id(input.repairedSource);
 for(const k of ["bytes","sha256","git_blob"])check("repaired_source_"+k,actualSource[k]===input.repairIdentity[k]);
 check("first_source_id",now.targets[0].source_git_blob===actualSource.git_blob&&now.targets[0].source_sha256===actualSource.sha256&&now.targets[0].source_bytes===actualSource.bytes);
 const protectedFields=["position","module","direct_imports","expected_audits","theorem_body_count","autoImplicit_false","max_heartbeats","source_file"];
 for(const k of protectedFields)check("target1_"+k,same(now.targets[0][k],old.targets[0][k]));
 for(let i=1;i<29;i++)check("other_literal_target_"+(i+1),same(now.targets[i],old.targets[i]));
 check("all_audit_lines_literal",same(input.failedSource.split("\n").filter(s=>/^#print axioms /.test(s)),input.repairedSource.split("\n").filter(s=>/^#print axioms /.test(s))));
 const core=new Map(input.core.pairs.map((p,i)=>[p.module,{...p,ordinal:i+1}]));
 const closure=new Map(input.closure.pairs.map(p=>[p.module,p]));
 check("core700",input.core.accepted_count===700&&core.size===700);
 check("closure367",closure.size===367&&input.closure.accepted_pairs===367);
 for(const r of input.closure.pairs){const c=core.get(r.module);check("accepted_tuple:"+r.module,!!c&&c.ordinal===r.ordinal&&c.source_sha256===r.source_sha256&&c.object_sha256===r.object_sha256&&same(c.imports,r.imports));}
 const positions=new Map(now.targets.map((t,i)=>[t.module,i]));
 const needed=new Set();
 function visit(m){if(!m.startsWith("P196."))return;if(positions.has(m))return;const c=core.get(m);if(!c)throw Error("Missing accepted project import "+m);if(needed.has(m))return;needed.add(m);for(const x of c.imports)visit(x);}
 for(let i=0;i<now.targets.length;i++){
  const t=now.targets[i];check("no_accepted_target:"+t.module,!core.has(t.module));
  for(const m of t.direct_imports){if(!m.startsWith("P196."))continue;check("topological:"+t.module+":"+m,positions.has(m)?positions.get(m)<i:closure.has(m));visit(m);}
  const r=input.oldRows.find(r=>r.path===t.source_file);
  check("current_source_route:"+t.module,i===0?actualSource.git_blob===t.source_git_blob:!!r&&r.git_blob===t.source_git_blob&&r.bytes===t.source_bytes&&r.sha256===t.source_sha256);
  const a=input.audits.targets[i];check("audit_binding:"+t.module,a.module===t.module&&a.source_sha256===t.source_sha256&&same(a.expected_full_names,t.expected_audits));
 }
 check("recursive_exact367_no_unused",needed.size===367&&[...needed].every(m=>closure.has(m)));
 check("29_full_functions",input.delta.functions.length===29);
 check("26_literal_functions",input.delta.functions.filter(f=>f.literal).length===26);
 for(const f of input.delta.functions){
  check("function_hash:"+f.path+":"+f.name,same(H.id(f.complete_before),f.before_identity)&&same(H.id(f.complete_after),f.after_identity));
  check("function_delta:"+f.path+":"+f.name,f.literal?f.complete_before===f.complete_after:f.complete_after===f.complete_before.replaceAll("native654","native655"));
 }
 check("strict_verifier_literal",input.delta.functions.find(f=>f.name==="verify_success").literal);
 check("dynamic_receipt_join_literal",input.delta.functions.find(f=>f.name==="verify_providers").literal);
 check("all128_numeric_tokens_literal",input.numeric.tokens.length===128&&input.numeric.tokens.every(x=>x.literal));
 for(const f of input.delta.files){
  let after=f.complete_before.replaceAll("native654","native655");
  if(f.path==="run_new_targets.py"||f.path==="restore_runtime36.py")after=after.replace(H.id(input.oldPlanText).sha256,"__NATIVE655_PLAN_SHA_PENDING_FINAL_BINDINGS__");
  if(f.path==="workflow.template.yml.txt")after=after.replace(H.id(input.oldRuntimeText).sha256,"__NATIVE655_MANIFEST_SHA_PENDING_FINAL_BINDINGS__");
  check("whole_file_exact_successor:"+f.path,after===f.complete_after);
  const apply=(source,inverse)=>{const ls=source.split("\n");for(const h of [...f.hunks].reverse()){const at=inverse?h.new_start:h.old_start,a=inverse?h.after:h.before,b=inverse?h.before:h.after;if(!same(ls.slice(at,at+a.length),a))throw Error("Hunk input mismatch");ls.splice(at,a.length,...b);}return ls.join("\n");};
  check("full_forward:"+f.path,apply(f.complete_before,false)===f.complete_after);
  check("full_inverse:"+f.path,apply(f.complete_after,true)===f.complete_before);
 }
 const w=input.templates["workflow.template.yml.txt"];
 check("six_steps",(w.match(/^      - name:/gm)||[]).length===6);
 check("one_provider_script",(w.match(/copy_original652_selected367\.py/g)||[]).length===1);
 check("one_enclosing_zip_exclusion",(w.match(/^            !/gm)||[]).length===1&&w.includes("!"+ "${{ runner.temp }}/p196_native655_original652_copy367/P196_Original652_52171748365.zip"));
 check("exact_branch",w.includes("refs/heads/ci/ffba-middle-fifteen-native655-20261223")&&w.includes("github.run_attempt == 1"));
 check("no_stale_current_native654_label",!Object.values(input.templates).some(s=>s.includes("native654")));
 check("source_review_Tail124",now.targets[0].source_review.checks_adopted_not_rerun===124&&now.targets[0].source_review.git_blob==="8063f484e3288d1644841b8be2255420045bde55");
 return {schema:"p196-native655-primary-author-static-validation/v1",checks:out,passed:out.filter(x=>x.pass).length,failed:out.filter(x=>!x.pass),count:out.length,subject_executions:0,prior_checks_replayed:0};
}