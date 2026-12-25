function verifyIndexRetryControl(I,H){
 const checks=[],fixtures=[];
 const canon=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x),eq=(a,b)=>canon(a)===canon(b);
 const check=(id,ok,evidence)=>checks.push({id,status:ok?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
 function inverse(label,before,after,patches){let s=before;patches.forEach((p,i)=>{const ok=s.slice(p.offset,p.offset+p.before.length)===p.before;check(label+".forward."+i,ok,p.id);if(!ok)throw Error(label+" forward");s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);});check(label+".whole_forward",s===after);for(let i=patches.length-1;i>=0;i--){const p=patches[i],ok=s.slice(p.offset,p.offset+p.after.length)===p.after;check(label+".inverse."+i,ok,p.id);if(!ok)throw Error(label+" inverse");s=s.slice(0,p.offset)+p.before+s.slice(p.offset+p.after.length);}check(label+".whole_inverse",s===before);}
 const src=I.controller,old=I.old_controller,s=I.scope,t=s.targets,c=I.contract;
 check("controller.two_literals",I.delta.controller.substitutions.length===2);
 inverse("controller",old,src,I.delta.controller.substitutions);
 check("controller.before_pin",same(H(old),I.delta.controller.before));
 check("controller.after_pin",same(H(src),I.delta.controller.after));
 check("controller.actual_baseline_identity",I.trees.baseline["prepare_head749_filter_arithmetic_gate.py"].sha===H(old).git_blob);
 check("workflow.byte_identical",I.workflow===I.old_workflow&&I.delta.workflow.substitutions.length===0);
 check("workflow.actual_before_after",same(H(I.workflow),I.delta.workflow.before)&&same(H(I.workflow),I.delta.workflow.after));
 const fields=(a,b,p=[])=>{if(eq(a,b))return[];if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){const out=[];for(const k of new Set([...Object.keys(a),...Object.keys(b)])){const ae=Object.hasOwn(a,k),be=Object.hasOwn(b,k);if(ae&&be)out.push(...fields(a[k],b[k],[...p,k]));else out.push({path:[...p,k],before_exists:ae,after_exists:be,before:ae?a[k]:null,after:be?b[k]:null});}return out;}return[{path:p,before_exists:true,after_exists:true,before:a,after:b}];};
 const apply=(v,fs,rev=false)=>{v=JSON.parse(JSON.stringify(v));for(const f of fs){let p=v;for(const k of f.path.slice(0,-1))p=p[k];const side=rev?"before":"after",k=f.path.at(-1);if(f[side+"_exists"])p[k]=f[side];else delete p[k];}return v;};
 I.delta.metadata.forEach((d,i)=>{const b=I.metadata[i].before,a=I.metadata[i].after,bj=JSON.parse(b),aj=JSON.parse(a);check("metadata."+i+".pins",same(H(b),d.before)&&same(H(a),d.after));check("metadata."+i+".six_fields",d.field_changes.length===6);check("metadata."+i+".exact_field_delta",eq(fields(bj,aj),d.field_changes));check("metadata."+i+".field_forward",eq(apply(bj,d.field_changes),aj));check("metadata."+i+".field_inverse",eq(apply(aj,d.field_changes,true),bj));inverse("metadata."+i,b,a,d.text_substitutions);});
 I.final_delta.changes.forEach((d,i)=>{const x=I.final_metadata[i];check("final_metadata."+i+".actual_path",x.path===d.path);check("final_metadata."+i+".pins",same(H(x.before),d.before)&&same(H(x.after),d.after));inverse("final_metadata."+i,x.before,x.after,d.substitutions);});
 const blocks=x=>{const ms=[...x.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)],out={};ms.forEach((m,i)=>out[m[1]]=x.slice(m.index,ms[i+1]?.index??x.length));return out;};
 const methods=x=>{const ms=[...x.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)],out={};ms.forEach((m,i)=>out[m[1]]=x.slice(m.index,ms[i+1]?.index??x.length));return out;};
 const cb=blocks(src),ob=blocks(old),cm=methods(cb.NativeGate),om=methods(ob.NativeGate);
 check("runtime.top_level_count",Object.keys(cb).length===26&&eq(Object.keys(cb),Object.keys(ob)));
 check("runtime.only_preflight_span_differs",eq(Object.keys(cb).filter(k=>cb[k]!==ob[k]),["preflight"]));
 check("runtime.seven_native_methods",Object.keys(cm).length===7&&eq(cm,om)&&cb.NativeGate===ob.NativeGate);
 check("runtime.32_callables",I.functions.functions.length===32);
 for(const f of I.functions.functions){const is=f.name.startsWith("NativeGate."),k=is?f.name.slice(11):f.name,b=(is?om:ob)[k],a=(is?cm:cb)[k];check("span."+f.name+".pins",same(H(b),f.before)&&same(H(a),f.after));check("span."+f.name+".identity",f.unchanged===(b===a));}
 check("runtime.31_unchanged",I.functions.functions.filter(x=>x.unchanged).length===31);
 const oldHash=I.delta.selected_source.before.source_sha256,newHash=t[0].source_sha256;
 check("runtime.preflight_only_hash",cb.preflight===ob.preflight.replace(oldHash,newHash)&&ob.preflight.split(oldHash).length===2);
 check("runtime.descriptor_only_global_hash",I.delta.controller.substitutions[0].after==='TARGET_DESCRIPTOR_SHA="'+c.target_descriptor_sha256+'"');
 check("scope.fixed_counts",[s.new_module_count,s.new_endpoint_count,s.new_native_stages,s.old_module_count].join("/")==="2/5/6/7");
 check("scope.two_targets",t.length===2&&t.flatMap(x=>x.endpoints).length===5);
 check("scope.descriptor",H(canon(t)).sha256===c.target_descriptor_sha256);
 check("scope.target0_exact_descriptor",eq(t[0],I.delta.selected_source.after));
 check("scope.target1_full_unchanged",eq(t[1],I.old_scope.targets[1])&&eq(t[1],I.delta.unchanged_local_target));
 check("scope.targets_preserve_all_public_contracts",t.every((x,i)=>["module","endpoints","imports","source_axiom_commands","normalized_source_axiom_commands","audit_axiom_commands","explicit_imported_types"].every(k=>eq(x[k],I.old_scope.targets[i][k]))));
 check("scope.unfrozen",s.status==="UNFROZEN");
 for(const k of ["source_commit","activation_base","root_control_review","independent_control_review"])check("scope.null_"+k,s[k]===null);
 for(const k of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])check("scope.zero_"+k,s[k]===0);
 check("scope.no_pending119_or_canonical_run",eq(s.pending119_dependencies,[])&&s.canonical_verifier_invoked===false);
 check("scope.branch_unchanged",s.activation_branch===I.old_scope.activation_branch&&I.workflow.includes("branches: ["+s.activation_branch+"]"));
 check("source.new_review_copy_authentic",I.reviews[0]===I.authentic_repair_review);
 check("source.original_review_copy_authentic",same(H(I.original_review_copy),I.delta.genuine_review_binding.original));
 check("source.local_review_copy_unchanged",I.reviews[1]===I.old_local_review);
 const allTypes={},allExpanded={};
 t.forEach((x,i)=>{
   const b=I.sources[i],a=I.audits[i],r=JSON.parse(I.reviews[i]),bp=H(b),ap=H(a);
   check("target."+i+".source_pin",bp.bytes===x.source_bytes&&bp.sha256===x.source_sha256&&bp.git_blob===x.source_git_blob);
   check("target."+i+".audit_pin",ap.bytes===x.audit_bytes&&ap.sha256===x.audit_sha256&&ap.git_blob===x.audit_git_blob);
   check("target."+i+".report_pin",same(H(I.reviews[i]),x.original_source_review));
   check("target."+i+".review_schema",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
   check("target."+i+".review_subject",r.reviewed_commit===x.source_origin_commit&&r.module===x.module&&eq(r.endpoints,x.endpoints));
   check("target."+i+".review_outcome",r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false);
   check("target."+i+".expanded_flag",r.full_expanded_audit_matches_public_type_byte_for_byte===true);
   for(const role of ["source","audit"]){const p=role==="source"?bp:ap,q=r[role];check("target."+i+"."+role+".review_origin",q.commit===x[role+"_origin_commit"]&&q.path===x[role+"_origin_path"]);check("target."+i+"."+role+".review_pin",p.bytes===q.bytes&&p.sha256===q.sha256&&p.git_blob===q.git_blob_sha1);}
   const imports=z=>z.split("\n").map(y=>y.trim()).filter(y=>y.startsWith("import ")).map(y=>y.slice(7));
   const queries=z=>[...z.matchAll(/^#print axioms (.+)$/gm)].map(y=>y[1]);
   check("target."+i+".imports",eq(imports(b),x.imports)&&eq(imports(a),[x.module]));
   check("target."+i+".queries",eq(queries(b),x.source_axiom_commands)&&eq(queries(a),x.audit_axiom_commands));
   const pub={},exp={};for(const m of b.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm))pub[x.module+"."+m[1]]=b.slice(m.index+m[0].length,b.indexOf(":=",m.index+m[0].length)).trim();
   const exs=[...a.matchAll(/^example\b/gm)];exs.forEach((m,j)=>exp[x.endpoints[j]]=a.slice(m.index+m[0].length,a.indexOf(":=",m.index+m[0].length)).trim());
   check("target."+i+".exact_declaration_inventory",eq(Object.keys(pub),x.endpoints)&&exs.length===x.explicit_imported_types&&exs.length===x.endpoints.length);
   for(const e of x.endpoints){check("type."+e+".all_bindings",pub[e]===exp[e]&&pub[e]===r.full_public_types[e]&&exp[e]===r.full_expanded_types[e]&&pub[e]===I.types.types[e]);allTypes[e]=pub[e];allExpanded[e]=exp[e];}
 });
 check("audit.both_original_identities_preserved",t.every((x,i)=>x.audit_git_blob===I.old_scope.targets[i].audit_git_blob));
 check("project.old_records_and_selection_unchanged",I.project.old_module_count===7&&I.project.new_module_count===2&&eq(I.project.new_modules,t.map(x=>({module:x.module,imports:x.imports,endpoints:x.endpoints}))));
 for(const name of ["PROJECT_CLOSURE.json","FULL_TYPE_INVENTORY.json","LEGACY_IMPORTS.json","ORIGINAL_GIT_BINDINGS.json","INTAKE.json","restore_existing_head312_imports.py","original_provider.py"]){check("retained."+name,eq(I.trees.baseline[name],I.trees.snapshot[name])&&eq(I.trees.snapshot[name],I.trees.final[name]));}
 check("runtime.Std_and_project_dependency_body",cm.direct_dependencies===om.direct_dependencies&&cm.direct_dependencies.includes('if module=="Std":'));
 for(const role of Object.keys(c.required_roles))check("contract.role."+role,same(H(I.role_texts[role]),c.required_roles[role]));
 check("contract.strict_schema_counts",c.required_review_schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&c.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&[c.new_module_count,c.new_endpoint_count,c.new_native_stages,c.old_module_count].join("/")==="2/5/6/7");
 check("contract.source_snapshot",c.reviewed_commit===I.snapshot&&c.source_snapshot_commit===I.snapshot&&I.manifest.source_snapshot===I.snapshot);
 check("contract.authentic_repair_origin",c.current_repair_source_review.commit==="93f25d49ed59847635f88d85768e0bfe8ccb0ae0"&&same(H(I.reviews[0]),c.current_repair_source_review));
 check("original.graft_count",I.grafts.grafts.length===59);
 for(const g of I.grafts.grafts)check("original_graft."+g.path,["baseline","snapshot","final"].every(k=>I.trees[k][g.path]?.sha===g.git_blob&&I.trees[k][g.path]?.size===g.bytes),{git_blob:g.git_blob,bytes:g.bytes});
 for(const f of I.exe_inputs)check("snapshot.input."+f,eq(I.trees.snapshot[f],I.trees.final[f]));
 for(const x of t)for(const role of ["source","audit"]){const path=x[role+"_path"].slice(I.prefix.length+1);check("snapshot.selected."+path,eq(I.trees.snapshot[path],I.trees.final[path])&&I.trees.final[path].sha===x[role+"_git_blob"]);}
 check("snapshot.all_native_inputs_same",!I.snapshot_compare.files.some(x=>I.exe_inputs.includes(x.filename.slice(I.prefix.length+1))||x.filename.includes("/sources/")));
 check("snapshot.only_six_documents",eq(I.snapshot_compare.files.map(x=>x.filename.slice(I.prefix.length+1)).sort(),["CHECKPOINT.md","CONTROL_REVIEW_CONTRACT.json","INDEX_RETRY_FINAL_METADATA_DELTA.json","INDEX_RETRY_READBACK_RECEIPT.json","NINE_TAIL_PREPARATION_MANIFEST.json","READINESS.json"].sort()));
 check("snapshot.actual_tree",I.snapshot_commit.sha===I.snapshot&&I.snapshot_commit.tree.sha===I.manifest.source_snapshot_tree);
 check("snapshot.real_parent_origins",eq(I.snapshot_commit.parents.map(x=>x.sha),[I.delta.baseline,t[0].original_source_review.commit,t[0].source_origin_commit]));
 check("preparation.exact_18_scoped_paths",I.base_compare.files.length===18&&I.base_compare.files.every(x=>x.filename.startsWith(I.prefix+"/")));
 check("preparation.original_failure_tree_unchanged",eq(I.trees.baseline.evidence,I.trees.snapshot.evidence)&&eq(I.trees.snapshot.evidence,I.trees.final.evidence));
 check("failure.acceptance_partition",I.delta.original_failed_run.accepted_target_count===0&&I.delta.original_failed_run.source_objects_created===0&&I.delta.original_failed_run.local_certificate==="NOT_ATTEMPTED");
 check("failure.genuine_saved_identity",I.delta.original_failed_run.git_blob==="d5f89d8a9701fc225f7fa891fdb5719b8c3516d0"&&I.delta.original_failed_run.sha256==="951c0dbfd1745e56f4a0b81e92974f2da2656c32dc2500a6270042f575e65dff");
 check("failure.failed_axiom_output_not_accepted",I.delta.original_failed_run.failed_sorryAx_output==="REJECTED_FAILED_ELABORATION_OUTPUT");
 check("readiness.no_acceptance_or_execution",I.readiness.native_calls===0&&I.readiness.activation===false&&I.readiness.intake_validator_invocations===0&&I.readiness.scope_status==="UNFROZEN");
 check("workflow.depth_two_retained",I.workflow.includes("fetch-depth: 2"));
 check("workflow.exact_sha_fetch_retained",cb.preflight.includes('"fetch","--no-tags","--depth=1","origin",commit')&&cb.preflight.includes('git("merge-base","--is-ancestor",base,"HEAD")'));
 check("workflow.no_active_proof_workflow",I.workflows.filter(x=>/^research-serotine95-.*\.yml$/.test(x.name)).every(x=>x.name==="research-serotine95-metadata.yml"));
 check("workflow.actual_inventory_same",eq(I.workflows,I.snapshot_workflows));
 for(const item of I.manifest.exact_files){const path=item.path.slice(I.prefix.length+1),actual=I.trees.final[path];check("manifest.actual."+path,actual?.sha===item.git_blob&&actual?.size===item.bytes);}
 const normalization=(index,x)=>{if(index===0){return x.module===t[0].module&&x.source_sha256===newHash&&eq(x.source_axiom_commands,t[0].source_axiom_commands)&&eq(x.audit_axiom_commands,t[0].audit_axiom_commands)&&eq(x.source_axiom_commands.map(n=>x.module+"."+n),x.normalized_source_axiom_commands)&&eq(x.normalized_source_axiom_commands,x.endpoints);}return index===1&&eq(x.source_axiom_commands,x.normalized_source_axiom_commands)&&eq(x.normalized_source_axiom_commands,x.audit_axiom_commands)&&eq(x.audit_axiom_commands,x.endpoints);};
 const mutated=(v,change)=>{const r=JSON.parse(JSON.stringify(v));change(r);return r;};
 const tests=[["current_exact_repair",0,t[0],true],["old_hash_rejected",0,mutated(t[0],x=>x.source_sha256=oldHash),false],["wrong_module_rejected",0,mutated(t[0],x=>x.module+="X"),false],["missing_query_rejected",0,mutated(t[0],x=>x.source_axiom_commands.pop()),false],["wrong_audit_order_rejected",0,mutated(t[0],x=>x.audit_axiom_commands.reverse()),false],["local_exact_unchanged",1,t[1],true],["extra_target_rejected",2,t[1],false]];
 for(const[name,index,target,expected]of tests){const actual=normalization(index,target);fixtures.push({name,expected,actual,status:actual===expected?"PASS":"FAIL",execution:"JavaScript metadata model of the exact unchanged Python guard; no Python or native invocation"});}
 return{checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,fixtures,fixtures_passed:fixtures.filter(x=>x.status==="PASS").length,fixtures_failed:fixtures.filter(x=>x.status==="FAIL").length,full_public_types:allTypes,full_expanded_types:allExpanded,descriptor_sha256:H(canon(t)).sha256};
}