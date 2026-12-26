function review(input,H){
 const checks=[]; const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ck(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
 const canon=x=>JSON.stringify(sort(x)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 function sort(x){if(Array.isArray(x))return x.map(sort);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]));return x;}
 function patches(label,before,after,ops){
  let x=before;
  for(const p of ops){const n=x.split(p.before).length-1;ck(label+"_forward_"+p.id,n===p.occurrences,{occurrences:n,expected:p.occurrences});x=x.split(p.before).join(p.after);}
  ck(label+"_whole_forward",x===after);
  x=after;
  for(const p of [...ops].reverse()){const n=x.split(p.after).length-1;ck(label+"_inverse_"+p.id,n===p.occurrences,{occurrences:n,expected:p.occurrences});x=x.split(p.after).join(p.before);}
  ck(label+"_whole_inverse",x===before);
 }
 function regions(txt){
  const lines=txt.match(/[^\n]*\n|[^\n]+$/g)||[],off=[];let pos=0;for(const l of lines){off.push(pos);pos+=l.length;}
  const raw=[];
  for(let i=0;i<lines.length;i++){const m=/^([ \t]*)(def|class) ([A-Za-z_]\w*)/.exec(lines[i]);if(!m)continue;const indent=m[1].length;let j=i+1;for(;j<lines.length;j++){const t=lines[j];if(!t.trim()||t.trimStart().startsWith("#"))continue;const d=/^[ \t]*/.exec(t)[0].length;if(d<=indent)break;}raw.push({name:m[3],kind:m[2],indent,start:off[i],end:j<lines.length?off[j]:txt.length,body:lines.slice(i,j).join("")});}
  for(let i=0;i<raw.length;i++){const r=raw[i],parents=raw.slice(0,i).filter(p=>p.start<r.start&&p.end>=r.end&&p.indent<r.indent);r.name=[...parents.map(p=>p.name.split(".").at(-1)),r.name].join(".");}
  return Object.fromEntries(raw.map(r=>[r.name,r]));
 }
 patches("controller",input.base_controller,input.controller,input.delta.controller.ordered_substitutions);
 patches("workflow",input.base_workflow,input.workflow,input.delta.workflow.ordered_substitutions);
 ck("provider_complete_unchanged",input.provider===input.base_provider);
 const rb=regions(input.base_controller),ra=regions(input.controller);
 ck("whole_region_inventory",eq(Object.keys(rb),Object.keys(ra))&&Object.keys(ra).length===35);
 for(const r of input.function_bindings.regions){const a=ra[r.name],b=rb[r.name];ck("region_"+r.name,!!a&&!!b&&eq(H(a.body),r.after)&&eq(H(b.body),r.before)&&(a.body===b.body)===r.byte_identical);}
 const changed=Object.keys(ra).filter(n=>ra[n].kind==="def"&&!["NativeGate.stage.kill_group","NativeGate.stage.interrupt"].includes(n)&&ra[n].body!==rb[n].body);
 ck("five_changed_callables",eq(changed,input.function_bindings.changed_whole_callables));
 ck("runtime_stage_exact",ra["NativeGate.stage"].body===rb["NativeGate.stage"].body);
 ck("foundation_restoration_exact",ra.restore_original_imports.body===rb.restore_original_imports.body);
 ck("prepare_exact",ra.prepare.body===rb.prepare.body);
 ck("limits_exact",ra.native_limits.body===rb.native_limits.body&&ra.child_limits.body===rb.child_limits.body);
 const scope=input.scope,contract=input.contract;
 ck("target_descriptor_hash",H(canon(scope.targets)).sha256===contract.target_descriptor_sha256);
 ck("fixed_counts",scope.new_module_count===3&&scope.new_endpoint_count===5&&scope.new_native_stages===9&&scope.old_module_count===1);
 ck("foundation_only_old",eq(input.project.old_modules.map(x=>x.module),["P196.Foundations.LychrelDigitSums"]));
 ck("all_new_foundation_only",scope.targets.every(t=>eq(t.imports,["P196.Foundations.LychrelDigitSums"])));
 ck("project_order",eq(input.project.project_order,["P196.Foundations.LychrelDigitSums",...scope.targets.map(t=>t.module)]));
 ck("project_targets",eq(input.project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 ck("old_native_credit_zero",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&input.project.native_reexecution_of_old===0);
 ck("inactive_scope",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 ck("source_commit_binding",scope.source_commit===input.expected_core||scope.source_commit===null);
 ck("native_cardinality_guard",input.controller.includes("assert len(self.receipts)==9 and len(self.accepted)==3"));
 ck("final_receipt_cardinality",input.controller.includes('"strict_compilations":3,"official_same_object_replays":3,"native_processes":9'));
 ck("collect_three_audits",input.controller.includes("for index in range(1,4):"));
 ck("full_review_index_domain",input.controller.includes("assert index in (0,1,2)"));
 ck("worker_limits",input.controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&input.controller.includes("CAP=8*1024**3")&&input.controller.includes("BUDGET=1200"));
 ck("depth2_and_explicit_supplier_fetch",input.workflow.includes("fetch-depth: 2")&&input.controller.includes('"fetch","--no-tags","--depth=1","origin",commit'));
 ck("axiom_allowlist",input.controller.includes('ALLOWED={"propext","Classical.choice","Quot.sound"}'));
 const type_results=[];
 for(let i=0;i<scope.targets.length;i++){
  const t=scope.targets[i],v=input.targets[i],p=v.review;
  ck("target_"+i+"_module",p.module===t.module&&eq(p.endpoints,t.endpoints));
  ck("target_"+i+"_source_peer_status",p.schema==="p196-independent-source-api-review-v1"&&p.status==="SOURCE_API_PASS_NATIVE_PENDING"&&p.checks_failed===0&&eq(p.blockers,[])&&p.native_acceptance===false);
  ck("target_"+i+"_reviewed_origin",p.reviewed_commit===t.source_origin_commit);
  for(const role of ["source","audit"]){
   const hp=H(v[role]),e=p[role];
   ck("target_"+i+"_"+role+"_body_pin",hp.bytes===t[role+"_bytes"]&&hp.sha256===t[role+"_sha256"]&&hp.git_blob===t[role+"_git_blob"]);
   ck("target_"+i+"_"+role+"_paired_origin",e.commit===t[role+"_origin_commit"]&&e.path===t[role+"_origin_path"]&&e.bytes===hp.bytes&&e.sha256===hp.sha256&&e.git_blob_sha1===hp.git_blob);
  }
  ck("target_"+i+"_review_pin",eq(H(v.review_raw),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  const imports=[...v.source.matchAll(/^import (.+)$/gm)].map(m=>m[1]),ai=[...v.audit.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  ck("target_"+i+"_imports",eq(imports,t.imports)&&eq(ai,[t.module]));
  const pub={},audit={};const ms=[...v.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],es=[...v.audit.matchAll(/^example\b/gm)];
  for(const m of ms){const start=m.index+m[0].length,end=v.source.indexOf(":=",start);pub[t.module+"."+m[1]]=v.source.slice(start,end).trim();}
  for(let j=0;j<es.length;j++){const start=es[j].index+es[j][0].length,end=v.audit.indexOf(":=",start);audit[t.endpoints[j]]=v.audit.slice(start,end).trim();}
  ck("target_"+i+"_public_domain",eq(Object.keys(pub),t.endpoints)&&es.length===t.explicit_imported_types&&es.length===t.endpoints.length);
  ck("target_"+i+"_whole_audit_equality",eq(pub,audit));
  ck("target_"+i+"_genuine_public_map",eq(pub,p.full_public_types)&&eq(audit,p.full_expanded_types)&&p.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const sc=[...v.source.matchAll(/^#print axioms (.+)$/gm)],ac=[...v.audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  ck("target_"+i+"_raw_axiom_commands",eq(sc.map(m=>m[1]),t.source_axiom_commands)&&eq(ac,t.audit_axiom_commands)&&eq(ac,t.endpoints));
  ck("target_"+i+"_namespace",eq([...v.source.matchAll(/^namespace (.+)$/gm)].map(m=>m[1]),[t.module])&&eq([...v.source.matchAll(/^end (.+)$/gm)].map(m=>m[1]),[t.module]));
  const ns=v.source.indexOf("namespace "+t.module+"\n"),ne=v.source.lastIndexOf("end "+t.module);
  ck("target_"+i+"_axiom_command_resolution",sc.every(m=>m.index>ns&&m.index<ne)&&eq(sc.map(m=>m[1].includes(".")?m[1]:t.module+"."+m[1]),t.endpoints)&&eq(t.source_axiom_resolved_endpoints,t.endpoints));
  ck("target_"+i+"_no_trust_extension",!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(v.source)&&!/\b(?:sorry|admit|axiom|native_decide|unsafe)\b/.test(v.audit));
  type_results.push({module:t.module,endpoints:t.endpoints,full_types:pub,type_bytes:Object.fromEntries(Object.entries(pub).map(([k,x])=>[k,H(x).bytes]))});
 }
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,type_results,regions:ra};
}

function reviewAll(input,H){
 const r=review(input,H),ck=(id,pass,detail)=>r.checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),s=input.supplement;
 const fix=s.summary_repair.correction,old=s.superseded_controller,now=input.controller;
 ck("root_summary_fix_single_occurrence",old.split(fix.before).length===2&&now.split(fix.after).length===2);
 ck("root_summary_fix_full_forward",old.replace(fix.before,fix.after)===now);
 ck("root_summary_fix_full_inverse",now.replace(fix.after,fix.before)===old);
 ck("genuine_third_source_origin",s.third_source_origin===input.targets[2].source);
 ck("genuine_third_audit_origin",s.third_audit_origin===input.targets[2].audit);
 ck("genuine_third_peer_origin",s.third_peer_origin===input.targets[2].review_raw);
 ck("prior_first_edge_peer_reused_exact",s.first_peer_origin===input.targets[0].review_raw);
 ck("prior_ninefourteen_source_reused_exact",s.second_source_origin===input.targets[1].source);
 ck("prior_ninefourteen_audit_reused_exact",s.second_audit_origin===input.targets[1].audit);
 ck("prior_ninefourteen_peer_reused_exact",eq(s.second_peer_origin,input.targets[1].review));
 for(const g of s.grafts){const e=s.core_directory.find(x=>x.name===g.path);ck("actual_original_graft_metadata_"+g.path,!!e&&e.type==="file"&&e.sha===g.git_blob&&e.size===g.bytes);}
 function set(o,path,v){let p=o;for(const k of path.slice(0,-1))p=p[k];p[path.at(-1)]=v;}
 let fields=0;const core=input.expected_core,delta=s.final_delta;
 for(const f of delta.frames){
  const b=f.before,a=f.after,actual=s.final_bodies[f.path],item=s.core_directory.find(x=>x.name===f.path);
  ck("final_before_raw_pin_"+f.path,!!item&&H(b.text).git_blob===item.sha&&H(b.text).bytes===item.size&&H(b.text).sha256===b.sha256);
  ck("final_after_raw_body_"+f.path,actual===a.text&&eq(H(actual),{bytes:a.bytes,sha256:a.sha256,git_blob:a.git_blob}));
  let x=JSON.parse(b.text);for(const ch of f.changes){let p=x;for(const k of ch.path)p=p[k];ck("final_field_before_"+f.path+"_"+ch.path.join("."),p===ch.before&&ch.before===null&&ch.after===core);set(x,ch.path,ch.after);fields++;}
  ck("final_full_forward_"+f.path,JSON.stringify(x,null,2)+"\n"===a.text);
  x=JSON.parse(a.text);for(const ch of [...f.changes].reverse())set(x,ch.path,ch.before);
  ck("final_full_inverse_"+f.path,JSON.stringify(x,null,2)+"\n"===b.text);
 }
 ck("final_exact_five_documents_seven_fields",delta.frames.length===5&&fields===7&&delta.changed_documents===5&&delta.changed_fields===7);
 const scope=JSON.parse(s.final_bodies["scope.json"]),contract=JSON.parse(s.final_bodies["CONTROL_REVIEW_CONTRACT.json"]);
 ck("final_bound_current_core",delta.core_commit===core&&delta.required_reviewed_commit===core&&scope.source_commit===core&&contract.reviewed_commit===core);
 ck("final_scope_still_unfrozen",scope.status==="UNFROZEN"&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
 ck("final_targets_immutable",eq(scope.targets,input.scope.targets));
 ck("final_six_roles_exact",eq(contract.roles,input.contract.roles));
 const paths=s.final_compare.files.map(x=>x.path.slice(s.prefix.length+1)).sort();
 ck("final_actual_diff_exact",eq(paths,["scope.json","CONTROL_REVIEW_CONTRACT.json","READINESS.json","INPUT_MANIFEST.json","PREPARATION_MANIFEST.json","FINAL_BINDING_DELTA.json","SOURCE_READBACK_RECEIPT.json","PUBLICATION_READBACK.json"].sort()),"Five current snapshot-binding documents, full binding delta, corrected-source readback receipt, and final publication receipt; all eight actual changed paths are documentary.");
 ck("complete_target_and_original_bytes_unchanged",s.total_compare.files.every(x=>!/(\/sources\/|\/reviews\/|original_provider\.py$|original92-|original-foundation-|PROJECT_CLOSURE\.json$|INTAKE\.json$|ORIGINAL_GIT_BINDINGS\.json$|\.yml\.txt$)/.test(x.path)));
 const receiptPath=s.prefix+"/SOURCE_READBACK_RECEIPT.json";
 ck("final_corrected_source_receipt_actual_blob",H(s.final_bodies["SOURCE_READBACK_RECEIPT.json"]).git_blob===s.final_compare.files.find(x=>x.path===receiptPath).sha);
 r.checks_passed=r.checks.filter(x=>x.pass).length;r.checks_failed=r.checks.filter(x=>!x.pass).length;
 return r;
}
