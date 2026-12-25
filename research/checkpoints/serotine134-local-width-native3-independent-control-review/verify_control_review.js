function fnSpans(code){const ms=[...code.matchAll(/^(def|class) ([A-Za-z0-9_]+)/gm)],out={};for(let i=0;i<ms.length;i++){const block=code.slice(ms[i].index,i+1<ms.length?ms[i+1].index:code.length);if(ms[i][1]==="def")out[ms[i][2]]=block;else {const mm=[...block.matchAll(/^    def ([A-Za-z0-9_]+)/gm)];for(let j=0;j<mm.length;j++)out[ms[i][2]+"."+mm[j][1]]=block.slice(mm[j].index,j+1<mm.length?mm[j+1].index:block.length);}}return out;}

function reviewLocalWidthControls(I,H) {
 const checks=[];const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const json=s=>JSON.parse(s),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pin=(label,body,want)=>{const p=H(body);ck(label+".bytes",p.bytes===want.bytes);ck(label+".sha256",p.sha256===want.sha256);ck(label+".git_blob",p.git_blob===(want.git_blob||want.git_blob_sha1));return p;};
 const s=I.scope,p=I.project,d=I.delta,c=I.controller,w=I.workflow;
 pin("baseline.controller",I.baselineController,d.controller.baseline);pin("current.controller",c,d.controller.result);
 pin("baseline.workflow",I.baselineWorkflow,d.workflow.baseline);pin("current.workflow",w,d.workflow.result);
 function patches(label,start,arr,finish){let t=start;for(let i=0;i<arr.length;i++){const x=arr[i],at=x.offset_utf16;ck(label+".forward_exact_site."+i,t.slice(at,at+x.before.length)===x.before);if(t.slice(at,at+x.before.length)!==x.before)throw Error(label+" offset "+i);t=t.slice(0,at)+x.after+t.slice(at+x.before.length);}ck(label+".whole_forward",t===finish);for(let i=arr.length-1;i>=0;i--){const x=arr[i],at=x.offset_utf16;ck(label+".inverse_exact_site."+i,t.slice(at,at+x.after.length)===x.after);if(t.slice(at,at+x.after.length)!==x.after)throw Error(label+" inverse "+i);t=t.slice(0,at)+x.before+t.slice(at+x.after.length);}ck(label+".whole_inverse",t===start);}
 ck("controller.exact22",d.controller.patches.length===22);patches("controller",I.baselineController,d.controller.patches,c);
 ck("workflow.exact4",d.workflow.patches.length===4);patches("workflow",I.baselineWorkflow,d.workflow.patches,w);
 for(const [name,old,now] of [["scope",I.baselineScope,I.scopeText],["project",I.baselineProject,I.projectText],["types",I.baselineTypes,I.typesText]]){
   pin("metadata."+name+".before",old,d.metadata[name].baseline);pin("metadata."+name+".after",now,d.metadata[name].result);patches("metadata."+name,old,d.metadata[name].patches,now);
 }
 const fnSpans=I.extractFunctions,bs=fnSpans(I.baselineController),cs=fnSpans(c);
 const changes=Object.keys(cs).filter(n=>bs[n]!==cs[n]);
 ck("functions.exact32",Object.keys(bs).length===32&&Object.keys(cs).length===32);
 ck("functions.changed_exact_five",eq(changes,["load_scope","bind_control_review","preflight","NativeGate.execute","collect"]));
 for(const name of Object.keys(cs)){ck("function.present."+name,Object.hasOwn(bs,name));if(!changes.includes(name))ck("function.unchanged."+name,bs[name]===cs[name]);}
 ck("functions.exact27",Object.keys(cs).length-changes.length===27);
 for(const b of I.functionBindings.bindings){
   pin("function_pin.before."+b.name,bs[b.name],b.before);pin("function_pin.after."+b.name,cs[b.name],b.after);
   ck("function_pin.equality."+b.name,(bs[b.name]===cs[b.name])===b.byte_identical);
 }
 ck("adapter.body_unchanged",I.adapter===I.baselineAdapter);pin("adapter.identity",I.adapter,I.functionBindings.original_adapter);
 ck("provider.original_pin",c.includes('PROVIDER_SHA="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59"'));
 ck("restoration.body_exact",cs.restore_original_imports===bs.restore_original_imports&&cs.prepare===bs.prepare);
 ck("NativeGate.stage_exact",cs["NativeGate.stage"]===bs["NativeGate.stage"]);
 ck("native.resource_functions_exact",cs.native_limits===bs.native_limits&&cs.child_limits===bs.child_limits);
 ck("native.strict_flags_unchanged",c.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')&&c.includes("CAP=8*1024**3")&&c.includes("BUDGET=1200"));
 ck("native.Std_dispatch_exact",cs["NativeGate.direct_dependencies"]===bs["NativeGate.direct_dependencies"]&&cs["NativeGate.direct_dependencies"].includes("7d3771da25b893da62564bf8198487ff28f01af5cbd410be88d493a4921b2bb1"));
 ck("workflow.depth2",w.includes("fetch-depth: 2"));
 ck("workflow.permissions_unchanged",w.includes("contents: read")&&w.includes("actions: read")&&!w.includes("contents: write"));
 ck("workflow.budget_singleCPU",w.includes("ulimit -v 8388608")&&w.includes("ulimit -s 65536")&&w.includes("ulimit -t 1200")&&w.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 ck("workflow.native_commands_identical",eq(w.match(/^ *run:.*(?:\n(?: {10}.*| *$))*/gm),I.baselineWorkflow.match(/^ *run:.*(?:\n(?: {10}.*| *$))*/gm)));
 ck("preflight.missing_origin_explicit_depth1",cs.preflight.includes('["git","-C",str(ROOT),"fetch","--no-tags","--depth=1","origin",commit]'));
 ck("preflight.base_ancestor_guard",cs.preflight.includes('git("merge-base","--is-ancestor",base,"HEAD")==b""'));
 ck("preflight.active_scope_origin_guard",cs.preflight.includes('if k not in FREEZE_FIELDS'));
 ck("preflight.original_source_byte_guard",cs.preflight.includes('assert git("show",origin)==path.read_bytes()'));
 ck("scope.unfrozen",s.status==="UNFROZEN"&&s.source_commit===null&&s.activation_base===null&&s.root_control_review===null&&s.independent_control_review===null);
 ck("scope.exact3_7_9_7",s.new_module_count===3&&s.new_endpoint_count===7&&s.new_native_stages===9&&s.old_module_count===7&&s.targets.length===3&&s.targets.flatMap(t=>t.endpoints).length===7);
 ck("scope.zero_old_native",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>s[k]===0)&&s.canonical_verifier_invoked===false);
 ck("scope.accepted_targets_excluded",s.targets.every(t=>!t.module.includes("SixteenWidthNineteen")&&!t.module.includes("OneColumn"))&&s.targets[0].source_origin_commit==="3069e3c2d98efa99abe6edf7868f98df4fb9d933");
 ck("scope.activation_branch",s.activation_branch==="research/serotine95-local-width20-width21-20261224"&&c.includes('BRANCH="'+s.activation_branch+'"')&&w.includes("branches: ["+s.activation_branch+"]"));
 const canonical=o=>o===null||typeof o!=="object"?o:Array.isArray(o)?o.map(canonical):Object.fromEntries(Object.keys(o).sort().map(k=>[k,canonical(o[k])]));
 const descriptor=H(JSON.stringify(canonical(s.targets))).sha256;
 ck("scope.descriptor_exact",descriptor===I.contract.target_descriptor_sha256&&c.includes('TARGET_DESCRIPTOR_SHA="'+descriptor+'"'));
 const oldProject=json(I.baselineProject);
 ck("old.project_records_exact",eq(p.old_modules,oldProject.old_modules));
 ck("old.seven_module_order_exact",eq(p.project_order.slice(0,7),oldProject.project_order.slice(0,7)));
 ck("old.legacy_bytes_exact",I.legacy===I.baselineLegacy);
 ck("old.original_bindings_bytes_exact",I.originalBindings===I.baselineOriginalBindings);
 ck("old.intake_bytes_exact",I.intake===I.baselineIntake);
 ck("project.topology",p.project_order.length===10&&eq(p.project_order.slice(7),s.targets.map(t=>t.module)));
 ck("project.new_records_match",eq(p.new_modules,s.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints}))));
 let seen=new Set();for(const node of [...p.old_modules,...p.new_modules]){const deps=node.imports.filter(n=>n.startsWith("P196."));ck("project.edge."+node.module,eq(p.project_edges[node.module],deps)&&deps.every(n=>seen.has(n)));seen.add(node.module);}
 ck("project.Std_unrelabelled",eq(s.targets[0].imports,["Std"])&&eq(s.targets[1].imports,["P196.Foundations.LychrelDigitSums"])&&eq(s.targets[2].imports,["P196.Foundations.LychrelDigitSums"]));
 const grafts=json(I.originalBindings).grafts;ck("grafts.exact59",grafts.length===59);
 for(const g of grafts){const n=I.entries[g.path];ck("graft.original_identity."+g.path,n?.sha===g.git_blob&&n?.size===g.bytes);}
 const currentTypes={},auditTypes={};
 for(let i=0;i<s.targets.length;i++){
  const t=s.targets[i],v=I.targetInputs[i],r=json(v.review);
  for(const role of ["source","audit"]){const pinWant={bytes:t[role+"_bytes"],sha256:t[role+"_sha256"],git_blob:t[role+"_git_blob"]};pin("target."+i+"."+role,v[role],pinWant);ck("target."+i+"."+role+".origin_bytes",v[role]===v["origin_"+role]);}
  pin("target."+i+".review",v.review,t.original_source_review);ck("target."+i+".review.origin_bytes",v.review===v.origin_review);
  ck("target."+i+".review.schema",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING");
  ck("target."+i+".review.origin",r.reviewed_commit===t.source_origin_commit&&r.module===t.module&&eq(r.endpoints,t.endpoints));
  ck("target."+i+".review.pass",r.checks_failed===0&&eq(r.blockers,[])&&r.native_acceptance===false&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
  for(const role of ["source","audit"]){const rr=r[role];ck("target."+i+".review."+role,rr.commit===t[role+"_origin_commit"]&&rr.path===t[role+"_origin_path"]&&rr.bytes===t[role+"_bytes"]&&rr.sha256===t[role+"_sha256"]&&rr.git_blob_sha1===t[role+"_git_blob"]);}
  const imports=v.source.split("\n").filter(l=>l.trim().startsWith("import ")).map(l=>l.trim().slice(7)),ai=v.audit.split("\n").filter(l=>l.trim().startsWith("import ")).map(l=>l.trim().slice(7));
  ck("target."+i+".imports",eq(imports,t.imports)&&eq(ai,[t.module]));
  const sc=[...v.source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ac=[...v.audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  ck("target."+i+".source_commands",eq(sc,t.source_axiom_commands)&&eq(sc,t.endpoints));ck("target."+i+".audit_commands",eq(ac,t.audit_axiom_commands)&&eq(ac,t.endpoints));
  const pub={};for(const m of v.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const end=v.source.indexOf(":=",m.index+m[0].length);pub[t.module+"."+m[1]]=v.source.slice(m.index+m[0].length,end).trim();}
  const ex=[...v.audit.matchAll(/^example\b/gm)],exp={};ck("target."+i+".audit_count",ex.length===t.explicit_imported_types&&ex.length===t.endpoints.length);
  for(let n=0;n<ex.length;n++){const m=ex[n],end=v.audit.indexOf(":=",m.index+m[0].length);exp[t.endpoints[n]]=v.audit.slice(m.index+m[0].length,end).trim();}
  ck("target."+i+".public_set",eq(Object.keys(pub),t.endpoints));
  for(const ep of t.endpoints){ck("target."+i+".full_type."+ep,pub[ep]===exp[ep]&&pub[ep]===r.full_public_types[ep]&&exp[ep]===r.full_expanded_types[ep]&&pub[ep]===I.types.types[ep]);currentTypes[ep]=pub[ep];auditTypes[ep]=exp[ep];}
 }
 ck("types.all7",Object.keys(currentTypes).length===7&&I.types.endpoint_count===7);
 ck("types.same_line_zero_arg_local",currentTypes[s.targets[0].endpoints[1]].startsWith(":"));
 ck("types.three_zero_arg_width21",s.targets[2].endpoints.every(e=>currentTypes[e].startsWith(":")));
 ck("source_snapshot.controller_exact",I.snapshotController===c);
 ck("source_snapshot.scope_exact",I.snapshotScope===I.scopeText);
 const roles={controller:["prepare_head749_filter_arithmetic_gate.py",c],adapter:["restore_existing_head312_imports.py",I.adapter],workflow:["research-serotine95-head749-filter-arithmetic.yml.txt",w],project_closure:["PROJECT_CLOSURE.json",I.projectText],original_import_bindings:["LEGACY_IMPORTS.json",I.legacy]};
 const rolePins={};
 for(const [role,[name,body]]of Object.entries(roles)){const v=H(body),e=I.entries[name];rolePins[role]={path:I.prefix+"/"+name,...v};ck("role."+role+".actual_snapshot",e?.sha===v.git_blob&&e?.size===v.bytes);const req=I.contract.required_roles[role];ck("role."+role+".contract_path",req.path===rolePins[role].path);if(req.sha256)ck("role."+role+".contract_pin",req.sha256===v.sha256&&req.bytes===v.bytes&&req.git_blob===v.git_blob);}
 ck("contract.exact_schema",I.contract.required_review_schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&I.contract.required_status==="CONTROL_SOURCE_PASS_NATIVE_PENDING");
 ck("contract.actual_snapshot",I.contract.reviewed_commit===I.snapshot&&I.contract.source_snapshot_commit===I.snapshot);
 ck("contract.actual_counts",I.contract.new_module_count===3&&I.contract.new_endpoint_count===7&&I.contract.new_native_stages===9&&I.contract.old_module_count===7);
 ck("contract.no_adapter",I.contract.generic_review_schema_changed===false&&I.contract.source_review_adapter===null&&I.contract.source_command_normalization===false);
 for(const name of ["CONTROL_REVIEW_CONTRACT.json","READINESS.json","CHECKPOINT.md"]){const x=I.documentary.files[name],after=I.documentaryTexts[name];pin("documentary."+name+".result",after,x.result);let before=after;for(let k=x.patches.length-1;k>=0;k--){const z=x.patches[k],at=z.offset_utf16;if(before.slice(at,at+z.after.length)!==z.after)throw Error("document inverse "+name);before=before.slice(0,at)+z.before+before.slice(at+z.after.length);}pin("documentary."+name+".baseline",before,x.baseline);patches("documentary."+name,before,x.patches,after);}
 ck("metadata_only.no_active_workflow",I.workflows.filter(x=>x.name.startsWith("research-serotine95-")).every(x=>x.name==="research-serotine95-metadata.yml"));
 ck("diff.exact28_paths",I.compare.files.length===28&&I.compare.behind_by===0&&I.compare.files.every(f=>f.filename.startsWith(I.prefix+"/")));
 ck("diff.original_grafts_untouched",grafts.every(g=>!I.compare.files.some(f=>f.filename===I.prefix+"/"+g.path)));
 const basePeer=json(I.baselinePeer);ck("prior_review.genuine",basePeer.schema==="p196-r95-head312-fourth-incoming-control-review-v1"&&basePeer.status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&basePeer.reviewed_commit==="503c953357b22c6bb627cc790e5b2867af1ef983"&&basePeer.controller.git_blob===H(I.baselineController).git_blob);
 return {schema:"p196-local-width-native3-independent-control-checks-v1",checks,checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,controller_patches:22,workflow_patches:4,metadata_patch_counts:{scope:10,project:7,types:3},function_count:32,unchanged_functions:27,changed_functions:changes,old_grafts:59,target_descriptor_sha256:descriptor,roles:rolePins,full_public_types:currentTypes,full_expanded_types:auditTypes,source_math_reproofs:0,native_calls:0,payload_reads:0,original_artifact_calls:0};
}
