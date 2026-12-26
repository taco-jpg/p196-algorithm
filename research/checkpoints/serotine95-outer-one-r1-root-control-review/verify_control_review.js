function verifyFixedCohort(input,U) {
 const checks=[];const check=(name,pass,detail=null)=>{checks.push({name,pass:Boolean(pass),...(detail===null?{}:{detail})});};
 const bytes=x=>U.utf8encode(x),sha=x=>U.sha256(bytes(x));
 const canon=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const {scope,contract,delta,coreDirectory,coreSources,coreReviews,files,project,inventory}=input;
 const leafMap=new Map([...coreDirectory,...coreSources,...coreReviews].filter(x=>x.type==="file").map(x=>[x.path,x]));
 const binding=(label,body,pin,gitBlob)=>{check(label+"_bytes",bytes(body).length===pin.bytes);check(label+"_sha256",sha(body)===pin.sha256);check(label+"_git_blob",gitBlob===pin.git_blob);};
 for (const [role,pin] of Object.entries(contract.roles)) {
  const f=files[role];binding(role,f.content,pin,f.sha);const actual=leafMap.get(pin.path);
  check(role+"_actual_core_metadata",actual?.sha===pin.git_blob&&actual?.size===pin.bytes);
 }
 for(const type of ["controller","workflow"]){
  const d=delta[type],old=input.baseline[type].content,current=files[type].content;
  let forward=old;
  for(const p of d.patches){const n=forward.split(p.before).length-1;check(type+"_patch_"+(p.ordinal ?? p.label)+"_occurrences",n===(p.occurrences ?? 1));forward=forward.split(p.before).join(p.after);}
  check(type+"_complete_forward_exact",forward===current);
  let inverse=current;
  for(const p of [...d.patches].reverse()){const n=inverse.split(p.after).length-1;check(type+"_inverse_patch_"+(p.ordinal ?? p.label)+"_occurrences",n===(p.occurrences ?? 1));inverse=inverse.split(p.after).join(p.before);}
  check(type+"_complete_inverse_exact",inverse===old);
  check(type+"_baseline_digest",sha(old)===d.before.sha256);
  check(type+"_current_digest",sha(current)===d.after.sha256);
 }
 check("exact_patch_counts",delta.controller.patches.length===input.expected.controller_patches&&delta.workflow.patches.length===input.expected.workflow_patches);
 const regions=body=>{
  const lines=body.split("\n"),out={};let active=null,className=null;
  const flush=()=>{if(active){out[active.name]=active.lines.join("\n").trimEnd()+"\n";active=null;}};
  for(const line of lines){
   const cls=/^class (\w+)/.exec(line);if(cls){flush();className=cls[1];continue;}
   const def=/^( {0,4})def (\w+)\(/.exec(line);
   if(def){flush();if(!def[1])className=null;active={name:def[1]?className+"."+def[2]:def[2],lines:[line]};continue;}
   if(active&&/^\S/.test(line)&&!line.startsWith("#")){flush();className=null;}
   if(active)active.lines.push(line);
  }flush();return out;
 };
 const before=regions(input.baseline.controller.content),after=regions(files.controller.content);
 const changed=Object.keys(after).filter(k=>after[k]!==before[k]);
 check("all_callable_regions_present",Object.keys(after).length===32&&Object.keys(before).length===32);
 check("exact_changed_callable_regions",canon(changed)===canon(input.expected.changed_callable_regions ?? ["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]),changed);
 for(const name of ["restore_original_imports","prepare","native_limits","child_limits","NativeGate.stage","NativeGate.direct_dependencies","NativeGate.require_integrity","observed_axioms"])check(name+"_complete_body_unchanged",before[name]===after[name]);
 const ctl=files.controller.content;
 check("strict_warning_and_single_thread",ctl.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'));
 check("native_limits_retained",ctl.includes("CAP=8*1024**3")&&ctl.includes("BUDGET=1200"));
 check("new_dependency_acceptance_guard",after["NativeGate.direct_dependencies"].includes('assert module in self.accepted'));
 check("compile_replay_audit_exact_sequence",JSON.stringify([...after["NativeGate.execute"].matchAll(/self\.stage\(index,"(compile|replay|audit)",target\)/g)].map(x=>x[1]))===JSON.stringify(["compile","replay","audit"]));
 check("acceptance_after_full_audit",after["NativeGate.execute"].indexOf("self.accepted[module]=accepted")>after["NativeGate.execute"].indexOf("assert audit_axioms==compile_axioms"));
 check("allowed_axioms_standard_only",ctl.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
 check("target_descriptor",sha(canon(scope.targets))===contract.target_descriptor_sha256);
 check("exact_scope_counts",scope.targets.length===input.expected.modules&&scope.new_module_count===input.expected.modules&&scope.new_endpoint_count===input.expected.endpoints&&scope.new_native_stages===input.expected.stages&&scope.old_module_count===1);
 check("unfrozen_no_reviews_or_base",scope.status!=="FROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 const freeze=new Set(["status","source_commit","activation_base","root_control_review","independent_control_review"]);
 check("only_freeze_fields_changed_since_core",canon(Object.fromEntries(Object.entries(scope).filter(([k])=>!freeze.has(k))))===canon(Object.fromEntries(Object.entries(input.coreScope).filter(([k])=>!freeze.has(k))))); 
 check("no_live_target_workflow",input.workflows.filter(x=>x.name.startsWith("research-serotine95-")).every(x=>x.name==="research-serotine95-metadata.yml"));
 check("project_counts",project.new_module_count===input.expected.modules&&project.new_endpoint_count===input.expected.endpoints&&project.new_native_stages===input.expected.stages&&project.old_module_count===1);
 check("project_source_targets",canon(project.new_modules)===canon(scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 check("project_exact_order",canon(project.project_order)===canon([...project.old_modules.map(x=>x.module),...scope.targets.map(x=>x.module)]));
 const seen=new Set();for(const n of [...project.old_modules,...project.new_modules]){const dep=n.imports.filter(x=>x.startsWith("P196."));check(n.module+"_closed_prior_imports",dep.every(x=>seen.has(x))&&canon(dep)===canon(project.project_edges[n.module]));seen.add(n.module);}
 check("only_original_foundation_selected",project.old_modules.length===1&&project.old_modules[0].module==="P196.Foundations.LychrelDigitSums"&&project.native_reexecution_of_old===0&&project.unselected_dependencies.length===0);
 check("foundation_original_object_identity",project.old_modules[0].object_sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4");
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],p=input.pairs[i],rev=p.review,full=inventory.modules[i];
  check(t.module+"_peer_pending_no_blockers",rev.status==="SOURCE_API_PASS_NATIVE_PENDING"&&rev.native_acceptance===false&&rev.blockers.length===0&&rev.checks_failed===0&&rev.independent_of_source_author===true);
  check(t.module+"_actual_peer_pair",rev.reviewed_commit===t.source_origin_commit&&rev.module===t.module);
  check(t.module+"_peer_full_type_flag",rev.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"]){const f=p[role];const pin={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};binding(t.module+"_"+role,f.content,pin,f.sha);const act=leafMap.get(t[role+"_path"]);check(t.module+"_"+role+"_core",act?.sha===f.sha&&act?.size===pin.bytes);}
  const pub={},exp={};for(const m of p.source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){pub[t.module+"."+m[1]]=p.source.content.slice(m.index+m[0].length,p.source.content.indexOf(":=",m.index+m[0].length)).trim();}
  const ex=[...p.audit.content.matchAll(/^example\b/gm)];
  for(let j=0;j<ex.length;j++)exp[t.endpoints[j]]=p.audit.content.slice(ex[j].index+ex[j][0].length,p.audit.content.indexOf(":=",ex[j].index+ex[j][0].length)).trim();
  check(t.module+"_all_exact_full_types",canon(pub)===canon(exp)&&canon(pub)===canon(rev.full_public_types)&&canon(exp)===canon(rev.full_expanded_types)&&canon(pub)===canon(full.full_public_types)&&canon(exp)===canon(full.full_expanded_types));
  check(t.module+"_full_count",Object.keys(pub).length===t.endpoints.length&&ex.length===t.endpoints.length);
  check(t.module+"_no_holes_or_custom_axioms",!/\b(?:sorry|admit|axiom)\b/.test(p.source.content.replace(/#print axioms[^\n]*/g,"").replace(/\/-[\s\S]*?-\//g,"")));
  const rpin=t.original_source_review,act=leafMap.get(input.prefix+"/"+rpin.local_file);
  check(t.module+"_original_peer_graft",act?.sha===rpin.git_blob&&act?.size===rpin.bytes);
 }
 check("full_inventory_counts",inventory.new_module_count===input.expected.modules&&inventory.new_endpoint_count===input.expected.endpoints&&inventory.modules.length===input.expected.modules);
 for(const g of input.grafts){const x=leafMap.get(input.prefix+"/"+g.path);check("graft_"+g.path,x?.sha===g.git_blob&&x?.size===g.bytes);}
 check("root_source_binding_prior_checks",input.priorSourceChecks.length===input.expected.prior_source_checks&&input.priorSourceChecks.every(x=>x.pass));
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,changed_callable_regions:changed,
  native_coverage:"PENDING; this is an executable control/source review only.",operations:{native:0,original_log:0,original_artifact_payload:0,accepted_proof_replay:0}};
}
