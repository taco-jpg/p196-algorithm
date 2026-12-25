function verifyWidth19Control(I,H) {
  const checks=[];
  const canon=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
  const eq=(a,b)=>canon(a)===canon(b);
  const check=(id,condition,evidence)=>{checks.push({id,status:condition?"PASS":"FAIL",...(evidence===undefined?{}:{evidence})});};
  const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);
  const src=I.controller,old=I.old_controller,wf=I.workflow,owf=I.old_workflow;
  function patches(label,before,after,p) {
    let s=before;
    p.forEach((x,i)=>{const ok=s.slice(x.offset,x.offset+x.before.length)===x.before;check(label+".forward."+i,ok,x.id);if(!ok)throw Error(label+" forward offset "+i);s=s.slice(0,x.offset)+x.after+s.slice(x.offset+x.before.length);});
    check(label+".whole_forward",s===after);
    for(let i=p.length-1;i>=0;i--){const x=p[i],ok=s.slice(x.offset,x.offset+x.after.length)===x.after;check(label+".inverse."+i,ok,x.id);if(!ok)throw Error(label+" inverse offset "+i);s=s.slice(0,x.offset)+x.before+s.slice(x.offset+x.after.length);}
    check(label+".whole_inverse",s===before);
  }
  check("controller.patch_count",I.delta.controller.substitutions.length===19);
  check("workflow.patch_count",I.delta.workflow.substitutions.length===5);
  patches("controller",old,src,I.delta.controller.substitutions);
  patches("workflow",owf,wf,I.delta.workflow.substitutions);
  for(const [label,b,a,d] of [["controller",old,src,I.delta.controller],["workflow",owf,wf,I.delta.workflow]]) {
    check(label+".baseline_pin",samePin(H(b),d.before));
    check(label+".current_pin",samePin(H(a),d.after));
  }
  const fieldDiff=(a,b,path=[])=>{
    if(eq(a,b))return [];
    const ao=a&&typeof a==="object"&&!Array.isArray(a),bo=b&&typeof b==="object"&&!Array.isArray(b);
    if(ao&&bo){let out=[];for(const k of [...new Set([...Object.keys(a),...Object.keys(b)])]){const ae=Object.hasOwn(a,k),be=Object.hasOwn(b,k);if(ae&&be)out.push(...fieldDiff(a[k],b[k],[...path,k]));else out.push({path:[...path,k],before_exists:ae,after_exists:be,before:ae?a[k]:null,after:be?b[k]:null});}return out;}
    return [{path,before_exists:true,after_exists:true,before:a,after:b}];
  };
  const setFields=(obj,fields,reverse=false)=>{
    const r=JSON.parse(JSON.stringify(obj));
    for(const f of fields){let p=r;for(const k of f.path.slice(0,-1))p=p[k];const last=f.path.at(-1),side=reverse?"before":"after";if(f[side+"_exists"])p[last]=f[side];else delete p[last];}return r;
  };
  I.delta.metadata.forEach((d,i)=>{
    const m=I.metadata[i],a=JSON.parse(m.before),b=JSON.parse(m.after);
    check("metadata."+i+".baseline_pin",samePin(H(m.before),d.before));
    check("metadata."+i+".current_pin",samePin(H(m.after),d.after));
    check("metadata."+i+".field_count",d.field_changes.length===[10,13,8][i]);
    check("metadata."+i+".exact_fields",eq(fieldDiff(a,b),d.field_changes));
    check("metadata."+i+".field_forward",eq(setFields(a,d.field_changes),b));
    check("metadata."+i+".field_inverse",eq(setFields(b,d.field_changes,true),a));
    patches("metadata."+i,m.before,m.after,d.text_substitutions);
  });
  function blocks(text) {
    const ms=[...text.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)[(:]/gm)],out={};
    for(let i=0;i<ms.length;i++){const end=ms[i+1]?.index??text.length;out[ms[i][1]]=text.slice(ms[i].index,end<0?text.length:end);}return out;
  }
  function methods(cls) {
    const ms=[...cls.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\(/gm)],out={};
    for(let i=0;i<ms.length;i++)out[ms[i][1]]=cls.slice(ms[i].index,ms[i+1]?.index??cls.length);return out;
  }
  const cb=blocks(src),ob=blocks(old),cm=methods(cb.NativeGate),om=methods(ob.NativeGate);
  check("callables.complete_top_level_inventory",Object.keys(cb).length===26&&eq(Object.keys(cb),Object.keys(ob)));
  check("callables.complete_native_inventory",Object.keys(cm).length===7&&eq(Object.keys(cm),Object.keys(om)));
  const changed=Object.keys(cb).filter(k=>cb[k]!==ob[k]);
  check("callables.only_five_top_level_changes",eq(changed,["load_scope","bind_control_review","preflight","NativeGate","collect"]));
  check("callables.only_execute_method_changes",eq(Object.keys(cm).filter(k=>cm[k]!==om[k]),["execute"]));
  check("callables.manifest_32",I.functions.functions.length===32);
  for(const f of I.functions.functions) {
    const is=f.name.startsWith("NativeGate."),k=is?f.name.slice(11):f.name,b=(is?om:ob)[k],a=(is?cm:cb)[k];
    check("span."+f.name+".baseline_pin",typeof b==="string"&&samePin(H(b),f.baseline));
    check("span."+f.name+".current_pin",typeof a==="string"&&samePin(H(a),f.current));
    check("span."+f.name+".identity",f.unchanged===(a===b));
  }
  check("callables.27_protected_spans",I.functions.functions.filter(f=>f.unchanged).length===27);
  for(const k of ["stage","__init__","sources","objects","require_integrity","direct_dependencies"])check("native.exact_"+k,cm[k]===om[k]);
  for(const k of ["restore_original_imports","provider_module","prepare","native_limits","child_limits","observed_axioms","execute","main"])check("runtime.exact_"+k,cb[k]===ob[k]);
  const parseLiteral=(name,close)=>{
    const start=src.indexOf(name+"=")+name.length+1,end=src.indexOf(close,start)+close.length;
    return JSON.parse(src.slice(start,end));
  };
  const mods=parseLiteral("EXPECTED_MODULES","]"),eps=parseLiteral("EXPECTED_ENDPOINTS","]"),oldmods=parseLiteral("EXPECTED_OLD_MODULES","]");
  const targets=I.scope.targets,target=targets[0],project=I.project;
  check("scope.one_target",targets.length===1&&eq(mods,targets.map(t=>t.module)));
  check("scope.two_endpoints",eps.length===2&&eq(eps,targets.flatMap(t=>t.endpoints)));
  check("scope.fixed_counts",[I.scope.new_module_count,I.scope.new_endpoint_count,I.scope.new_native_stages,I.scope.old_module_count].join("/")==="1/2/3/7");
  check("scope.unfrozen",I.scope.status==="UNFROZEN");
  for(const key of ["source_commit","activation_base","root_control_review","independent_control_review"])check("scope.null_"+key,I.scope[key]===null);
  for(const key of ["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"])check("scope.zero_"+key,I.scope[key]===0);
  check("scope.no_pending119",eq(I.scope.pending119_dependencies,[]));
  check("scope.no_canonical_verifier",I.scope.canonical_verifier_invoked===false);
  check("scope.unchanged_sources",I.scope.target_sources_unchanged===true&&target.source_or_audit_edited===false);
  check("scope.authentic_receipts",I.scope.authentic_original_receipt_binding===true);
  check("scope.branch_exact",I.scope.activation_branch==="research/serotine95-width19-sixteen-terminal-20261224"&&src.includes('BRANCH="'+I.scope.activation_branch+'"')&&wf.includes("branches: ["+I.scope.activation_branch+"]"));
  check("scope.descriptor_hash",H(canon(targets)).sha256===I.contract.target_descriptor_sha256&&src.includes('TARGET_DESCRIPTOR_SHA="'+I.contract.target_descriptor_sha256+'"'));
  check("project.same_seven_old_modules",eq(project.old_modules,I.old_project.old_modules)&&oldmods.length===7&&eq(oldmods,project.old_modules.map(x=>x.module)));
  check("project.one_new_module",project.new_modules.length===1&&project.new_modules[0].module===target.module&&eq(project.new_modules[0].endpoints,eps));
  check("project.one_direct_Foundation_import",eq(target.imports,["P196.Foundations.LychrelDigitSums"])&&eq(project.new_modules[0].imports,target.imports));
  check("project.six_explicit_unused_context",eq(project.retained_unused_context_modules,oldmods.filter(x=>!target.imports.includes(x)))&&project.retained_unused_context_modules.length===6);
  check("project.zero_old_reexecution",project.native_reexecution_of_old===0&&project.old_modules.every(x=>x.new_native_calls===0));
  check("project.exact_order",eq(project.project_order,[...oldmods,target.module]));
  check("project.old_edges_unchanged",oldmods.every(x=>eq(project.project_edges[x],I.old_project.project_edges[x])));
  check("project.new_edges",eq(project.project_edges[target.module],target.imports));
  check("project.fixed_counts",[project.new_module_count,project.new_endpoint_count,project.new_native_stages,project.old_module_count].join("/")==="1/2/3/7");
  check("source.genuine_origin_bytes",I.source===I.source_origin);
  check("audit.genuine_origin_bytes",I.audit===I.audit_origin);
  check("source_review.genuine_origin_bytes",I.source_review===I.review_origin);
  for(const role of ["source","audit"]) {
    const actual=H(I[role]),r=I.review[role];
    check(role+".target_pin",actual.bytes===target[role+"_bytes"]&&actual.sha256===target[role+"_sha256"]&&actual.git_blob===target[role+"_git_blob"]);
    check(role+".review_origin",r.commit===target[role+"_origin_commit"]&&r.path===target[role+"_origin_path"]);
    check(role+".review_pin",actual.bytes===r.bytes&&actual.sha256===r.sha256&&actual.git_blob===r.git_blob_sha1);
  }
  check("source_review.target_pin",samePin(H(I.source_review),target.original_source_review));
  check("source_review.strict_schema",I.review.schema==="p196-independent-source-api-review-v1"&&I.review.status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("source_review.origin_subject",I.review.reviewed_commit===target.source_origin_commit&&I.review.module===target.module&&eq(I.review.endpoints,eps));
  check("source_review.zero_blockers",I.review.checks_failed===0&&eq(I.review.blockers,[]));
  check("source_review.pending_native",I.review.native_acceptance===false);
  check("source_review.expanded_flag",I.review.full_expanded_audit_matches_public_type_byte_for_byte===true);
  const pub={};for(const m of I.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const end=I.source.indexOf(":=",m.index+m[0].length);pub[target.module+"."+m[1]]=I.source.slice(m.index+m[0].length,end).trim();}
  const exp={},exs=[...I.audit.matchAll(/^example\b/gm)];
  exs.forEach((m,i)=>exp[eps[i]]=I.audit.slice(m.index+m[0].length,I.audit.indexOf(":=",m.index+m[0].length)).trim());
  check("type.exact_two_publics",eq(Object.keys(pub),eps));
  check("type.exact_two_examples",exs.length===2&&target.explicit_imported_types===2);
  for(const e of eps){
    check("type."+e.split(".").at(-1)+".public_review",pub[e]===I.review.full_public_types[e]);
    check("type."+e.split(".").at(-1)+".audit_review",exp[e]===I.review.full_expanded_types[e]);
    check("type."+e.split(".").at(-1)+".complete_equality",pub[e]===exp[e]&&pub[e]===I.types.types[e]);
  }
  const imports=s=>s.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  const queries=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  check("source.exact_imports",eq(imports(I.source),target.imports));
  check("audit.exact_import",eq(imports(I.audit),[target.module]));
  check("source.exact_axiom_queries",eq(queries(I.source),eps)&&eq(target.source_axiom_commands,eps));
  check("audit.exact_axiom_queries",eq(queries(I.audit),eps)&&eq(target.audit_axiom_commands,eps));
  check("source.no_command_normalization",I.contract.source_command_normalization===false&&I.contract.source_review_adapter===null&&I.source===I.source_origin&&I.audit===I.audit_origin);
  for(const [role,item] of Object.entries(I.contract.required_roles))check("contract.role."+role,samePin(H(I.role_texts[role]),item)&&item.path===I.prefix+"/"+I.role_names[role]);
  check("contract.exact_schema_status",I.contract.required_review_schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&I.contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
  check("contract.source_snapshot",I.contract.reviewed_commit===I.snapshot&&I.contract.source_snapshot_commit===I.snapshot&&I.manifest.source_snapshot_commit===I.snapshot);
  check("contract.fixed_counts",[I.contract.new_module_count,I.contract.new_endpoint_count,I.contract.new_native_stages,I.contract.old_module_count].join("/")==="1/2/3/7");
  const literals=[
    ["strict_flags",'FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'],
    ["memory_cap","CAP=8*1024**3"],["wall_budget","BUDGET=1200"],["depth_one_fetch",'"fetch","--no-tags","--depth=1","origin",commit'],
    ["base_ancestry",'git("merge-base","--is-ancestor",base,"HEAD")'],["immutable_tools",'git("diff","--exit-code",base,"--","lean","tools")'],
    ["source_snapshot_lock",'git("show",scope["source_commit"]+":"+SOURCE_PACKET+"/"+name)==path.read_bytes()'],
    ["genuine_review_blob",'raw=git("show",origin)'],["source_review_schema",'"p196-independent-source-api-review-v1"'],
    ["source_origin_bytes",'git("show",origin)==path.read_bytes()'],
    ["stage_counts",'assert len(self.receipts)==3 and len(self.accepted)==1'],
    ["receipt_native_counts",'"strict_compilations":1,"official_same_object_replays":1,"native_processes":3'],
    ["receipt_old_files",'"old_source_object_files_unchanged":14'],["receipt_null_keys",'"trace":None,"canonical_replay_key":None']
  ];
  for(const [k,v] of literals)check("runtime.guard."+k,src.includes(v),v);
  check("workflow.depth2",wf.includes("fetch-depth: 2")&&!wf.includes("fetch-depth: 0"));
  check("workflow.commands_identical",eq(wf.split("\n").filter(x=>/^\s*(run:|python3 |taskset |ulimit |set -o |R95_CPU=)/.test(x)),owf.split("\n").filter(x=>/^\s*(run:|python3 |taskset |ulimit |set -o |R95_CPU=)/.test(x))));
  check("workflow.resources_identical",wf.includes("timeout-minutes: 40")&&wf.includes('LEAN_NUM_THREADS: "1"')&&wf.includes("ulimit -v 8388608")&&wf.includes("ulimit -t 1200"));
  check("workflow.only_push",wf.includes("\non:\n  push:\n")&&!wf.includes("workflow_dispatch")&&!wf.includes("schedule:"));
  check("workflow.read_permissions",wf.includes("permissions:\n  contents: read\n  actions: read"));
  check("workflow.failure_preservation",wf.split("if: always()").length-1===4&&wf.includes("if-no-files-found: error"));
  check("original.graft_count",I.grafts.grafts.length===59);
  for(const g of I.grafts.grafts){
    const b=I.tree_bindings.baseline[g.path],s=I.tree_bindings.snapshot[g.path],f=I.tree_bindings.final[g.path];
    check("graft."+g.path,!!b&&!!s&&!!f&&[b,s,f].every(x=>x.sha===g.git_blob&&x.size===g.bytes),{git_blob:g.git_blob,bytes:g.bytes});
  }
  for(const k of I.executable_input_files)check("snapshot.input."+k,eq(I.tree_bindings.snapshot[k],I.tree_bindings.final[k]));
  check("snapshot.source_audit_stable",["sources/OuterElevenNineSixteenWidthNineteenExclusion.lean.txt","sources/Width19ImportedAudit.lean.txt"].every(k=>eq(I.tree_bindings.snapshot[k],I.tree_bindings.final[k])));
  check("snapshot.only_documentary_successors",eq(I.snapshot_compare.files.map(x=>x.filename.slice(I.prefix.length+1)).sort(),["CHECKPOINT.md","CONTROL_REVIEW_CONTRACT.json","READINESS.json","WIDTH19_PREPARATION_MANIFEST.json","WIDTH19_READBACK_RECEIPT.json","WIDTH19_SOURCE_API_BINDINGS.json"].sort()));
  check("snapshot.actual_tree",I.snapshot_commit.sha===I.snapshot&&I.snapshot_commit.tree.sha===I.manifest.source_snapshot_tree);
  check("snapshot.base_and_review_parents",eq(I.snapshot_commit.parents.map(x=>x.sha),[I.delta.preparation_base,target.original_source_review.commit]));
  check("snapshot.no_active_r95_workflow",I.workflow_inventory.filter(x=>/^research-serotine95-.*\.yml$/.test(x.name)).every(x=>x.name==="research-serotine95-metadata.yml"));
  check("snapshot.workflow_inventory_unchanged",eq(I.workflow_inventory,I.snapshot_workflow_inventory));
  check("preparation.exact_22_paths",I.preparation_compare.files.length===22&&I.preparation_compare.files.every(x=>x.filename.startsWith(I.prefix+"/")));
  check("readiness.truthful_pending",I.readiness.native_acceptance===false&&I.readiness.activation===false&&I.readiness.scope_status==="UNFROZEN"&&I.readiness.root_control_review===null&&I.readiness.activation_base===null);
  check("historical.review_unchanged",samePin(H(I.historical_review),I.contract.historical_prior_control_review));
  return {checks,checks_passed:checks.filter(x=>x.status==="PASS").length,checks_failed:checks.filter(x=>x.status==="FAIL").length,full_public_types:pub,full_expanded_types:exp,descriptor_sha256:H(canon(targets)).sha256,callable_counts:{top_level:26,methods:7,protected_callable_spans:27}};
}