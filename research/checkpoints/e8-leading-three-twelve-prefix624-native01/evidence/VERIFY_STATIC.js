function verifyLeading312Native(I,B,G,H,derive,parse) {
 const out=[],add=(name,ok,detail={})=>out.push({name,pass:!!ok,detail}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),text=id=>{if(typeof B[id]!=="string")throw Error("Missing ordinary body "+id);return B[id];},json=id=>JSON.parse(text(id)),samePin=(s,p)=>eq(G.textPin(s),{git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes});
 const c=json(I.configuration.git_blob),inv=json(I.inverse.git_blob),api=json(I.api.git_blob),checkout=json(I.checkout.git_blob),meta=json(I.metadata.git_blob),current=I.current;
 for(const p of I.ordinary_inputs)add("ordinary-full-body:"+p.role,samePin(text(p.git_blob),p),{git_blob:p.git_blob,bytes:p.bytes});
 const d=derive(c,B,G),old=json(c.baseline.outer),p=d.outer;
 for(const role of Object.keys(current))add("reproduce-current:"+role,text(current[role].git_blob)===d.texts[role]&&samePin(d.texts[role],current[role]));
 for(const [role,x]of Object.entries(inv.controls)){
   if(role==="outer")continue;let s=text(x.before.git_blob);
   for(const [j,g]of x.groups.entries()){
     add("forward-stage-pin:"+role+":"+j,samePin(s,g.before_stage_pin));const ps=[];let at=0;while((at=s.indexOf(g.before,at))>=0){ps.push(at);at+=g.before.length;}
     add("forward-literal-occurrences:"+role+":"+j,ps.length===g.count&&eq(ps,g.before_positions_utf16));s=s.split(g.before).join(g.after);add("forward-result-pin:"+role+":"+j,samePin(s,g.after_stage_pin));
   }
   add("complete-forward:"+role,s===text(x.after.git_blob));
   for(let j=x.groups.length-1;j>=0;j--){const g=x.groups[j],positions=g.before_positions_utf16.map((p,i)=>p+i*(g.after.length-g.before.length));add("reverse-fixed-regions:"+role+":"+j,positions.length===g.count&&positions.every(p=>s.slice(p,p+g.after.length)===g.after));for(const pos of [...positions].reverse())s=s.slice(0,pos)+g.before+s.slice(pos+g.after.length);add("reverse-stage:"+role+":"+j,samePin(s,g.before_stage_pin));}
   add("complete-reverse:"+role,s===text(x.before.git_blob));
 }
 let jo=json(inv.controls.outer.before.git_blob);
 for(const g of inv.controls.outer.root_groups){add("JSON-before:"+g.key,eq(jo[g.key],g.before));jo[g.key]=g.after;}
 add("JSON-complete-forward",JSON.stringify(jo,null,2)+"\n"===text(current.outer.git_blob));
 for(const g of [...inv.controls.outer.root_groups].reverse()){add("JSON-after:"+g.key,eq(jo[g.key],g.after));jo[g.key]=g.before;}
 add("JSON-complete-reverse",JSON.stringify(jo,null,2)+"\n"===text(inv.controls.outer.before.git_blob));
 let count=0,unchanged=0;const changed=[];
 for(const group of api.groups){
   const bt=text(group.before_source.git_blob),at=text(group.after_source.git_blob),before=parse(bt,G),after=parse(at,G);
   add("API-prefix:"+group.role,before.prefix===group.before_prefix&&after.prefix===group.after_prefix&&samePin(after.prefix,group.after_prefix_pin));
   add("API-footer:"+group.role,before.footer===group.before_footer&&after.footer===group.after_footer&&group.footer_unchanged===(before.footer===after.footer));
   add("API-declaration-order:"+group.role,eq(before.declarations.map(x=>x.name),after.declarations.map(x=>x.name))&&eq(group.declarations.map(x=>x.name),after.declarations.map(x=>x.name)));
   for(const rec of group.declarations){count++;const bef=before.declarations.find(x=>x.name===rec.name),aft=after.declarations.find(x=>x.name===rec.name);
     for(const [tag,actual,stored,src]of [["before",bef,rec.before,bt],["after",aft,rec.after,at]]){
       add("API-exact-span:"+group.role+"."+rec.name+":"+tag,eq(actual,stored));
       add("API-header-contained:"+group.role+"."+rec.name+":"+tag,stored.start_utf16<=stored.header_end_utf16&&stored.header_end_utf16<=stored.end_utf16&&src.slice(stored.start_utf16,stored.header_end_utf16)===stored.header);
       add("API-body-pin:"+group.role+"."+rec.name+":"+tag,samePin(stored.complete_definition,stored.definition_pin)&&samePin(stored.header,stored.header_pin));
     }
     add("API-header-preserved:"+group.role+"."+rec.name,bef.header===aft.header&&rec.header_unchanged);const exact=bef.complete_definition===aft.complete_definition;add("API-whole-status:"+group.role+"."+rec.name,exact===rec.whole_unchanged);if(exact)unchanged++;else changed.push(group.role+"."+rec.name);
   }
 }
 add("API-total",count===65&&api.function_count===65&&unchanged===59&&api.whole_unchanged===59&&api.headers_unchanged===true);
 add("API-changed-definitions",eq(changed,["wrapper.common","wrapper.restore","wrapper.gate","wrapper.package","assembler.main","diagnostic.main"]));
 for(const [j,block]of api.workflow_python_blocks.entries())for(const side of ["before","after"]){const x=block[side],s=side==="before"?text(c.baseline.workflow):text(current.workflow.git_blob);add("workflow-Python-complete:"+j+":"+side,s.slice(x.start_utf16,x.end_utf16)===x.text&&samePin(x.text,x.pin));}
 add("workflow-Python-count",api.workflow_python_blocks.length===3);
 for(const s of api.fixed_helper_supplier_spans){const body=text(s.source.git_blob);add("df79-full-supplier:"+s.name,body.slice(s.start_utf16,s.end_utf16)===s.complete_definition&&body.slice(s.start_utf16,s.header_end_utf16)===s.header&&samePin(s.complete_definition,s.definition_pin)&&samePin(s.header,s.header_pin));}
 const plan=json(c.source.plan.git_blob),freeze=json(c.source.freeze.git_blob),required=json(c.input.required.git_blob),map=json(c.input.map.git_blob),ip=json(c.input.plan.git_blob),source=text(c.source.text.git_blob),sa=json(c.source.api.git_blob),cf=json(c.source.changed_files.git_blob),root=json(c.source.admission.git_blob);
 add("source-admission",root.status==="PASS_SOURCE_ONLY_READY_FOR_FIRST_NATIVE_CONTROL_REVIEW"&&root.source_plan.git_blob===c.source.plan.git_blob);
 add("actual-input-admission",json(c.input.root.git_blob).status==="ACCEPTED_ACTUAL624_EXACT_CROP623_PLUS_PREVIOUSLY_ACCEPTED_PREFIX_CLOCK");
 add("single-target",eq(plan.target_order,[c.target.module])&&eq(Object.keys(plan.modules),[c.target.module])&&p.proof.target_count===1&&p.proof.endpoint_count===1&&eq(p.proof.endpoint_counts,[1]));
 add("exact-target-descriptor",eq(plan.modules[c.target.module],Object.fromEntries(Object.entries(c.target).filter(([k])=>!["git_blob","source_status"].includes(k)))));
 add("source-identity",samePin(source,c.source.text)&&eq(sa.source,c.source.text));
 for(const r of sa.declarations){add("source-header:"+r.name,source.slice(r.start_utf16,r.type_end_utf16)===r.header&&samePin(r.header,r.header_pin));add("source-definition:"+r.name,source.slice(r.start_utf16,r.end_utf16)===r.definition&&samePin(r.definition,r.definition_pin));}
 add("source-API-count",sa.declarations.length===18&&sa.public_types.length===1&&eq(sa.public_types,c.public_types));
 for(const t of c.public_types)add("complete-public-type:"+t.name,source.includes(t.header)&&samePin(t.header,t.pin)&&c.target.endpoints.includes(t.name));
 add("source-options",eq(source.split("\n").filter(x=>x.startsWith("set_option ")),c.target.options));
 add("source-raw-preflight",!/\b(?:sorry|admit|unsafe|axiom|native_decide|run_tac)\b/.test(source.replace(/#print axioms/g,"#print")));
 add("input-full-map-size",Object.keys(map).length===624&&required.count===102&&required.order.length===102&&Object.keys(required.records).length===102);add("target-not-accepted",!Object.prototype.hasOwnProperty.call(map,c.target.module));
 for(const name of required.order){add("exact-accepted-record:"+name,eq(required.records[name],map[name]));for(const imp of map[name].imports.filter(n=>n.startsWith("P196.")))add("dependency-before-consumer:"+name+":"+imp,required.order.includes(imp)&&required.order.indexOf(imp)<required.order.indexOf(name));}
 const visited=new Set(),order=[];function dfs(n){if(visited.has(n))return;const r=map[n];if(!r)throw Error("Missing project import "+n);visited.add(n);for(const x of r.imports)if(x.startsWith("P196."))dfs(x);order.push(n);}for(const x of c.target.imports)dfs(x);
 add("exact-DFS-order",eq(order,required.order)&&eq(order,c.required_names));
 add("accepted-foundations-input-only",p.scope.original_dependency_count===100&&p.scope.accepted_crop_dependency_count===1&&p.scope.accepted_prefix_dependency_count===1&&p.scope.accepted_dependency_count===102&&p.scope.logical_closure_including_targets===103&&eq(p.scope.same_cohort_edges,[])&&eq(p.scope.required_pending_predecessors,{[c.target.module]:[]}));
 add("input-contract",eq(plan.native_input,c.input.contract)&&eq(freeze.actual_input,c.input.contract)&&eq(p.accepted_input,c.input.contract)&&ip.status===c.input.plan_status&&ip.intake_sha256===c.input.validator.sha256);
 for(const key of ["intake_path","intake_sha256","utility_path","utility_sha256","legacy_intake_path","legacy_intake_sha256","runtime","limits"])add("restoration-same-plan:"+key,eq(plan[key],ip[key]));
 add("fixed-source-freeze",freeze.source_commit===c.source.local_commit&&freeze.source_tree===c.source.local_tree&&freeze.source_plan.sha256===c.source.plan.sha256&&freeze.bundle.sha256===c.source.bundle.sha256&&freeze.bundle.bytes===c.source.bundle.bytes&&freeze.proof_modules===1&&freeze.printed_endpoints===1&&freeze.required_project_dependencies===102&&freeze.all_new_targets_uncompiled===true&&freeze.compiler_invocations===0&&freeze.checker_invocations===0);
 add("outer-fixed-source",p.proof.source_commit===c.source.local_commit&&p.proof.source_tree===c.source.local_tree&&p.proof.plan_sha256===c.source.plan.sha256&&p.proof.source_bundle.sha256===c.source.bundle.sha256);
 for(const [role,pin,path]of [["df79",c.input.validator,"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_v1.py"],["c458",c.input.historical_validator,"research/ci/e8_prefix_certificate_recovery/intake_after_scalar_moving622_c458_history.py"]]){const rows=cf.files.filter(x=>x.path===path);add("exact-frozen-helper:"+role,rows.length===1&&rows[0].sha256===pin.sha256&&rows[0].bytes===pin.bytes);add("source-installation:"+role,plan.leading_three_twelve_prefix624_staging.source_control_installations.some(x=>x.path===path&&x.sha256===pin.sha256&&x.bytes===pin.bytes));}
 add("matching-transport",current.restore.git_blob===c.input.transport.git_blob&&text(current.restore.git_blob).includes(c.input.validator.sha256));
 add("all-evidence-support-unique",new Set(plan.evidence.map(x=>x.path)).size===483&&plan.evidence.length===483&&new Set(plan.support_files.map(x=>x.path)).size===29&&plan.support_files.length===29);
 for(const [kind,rows]of [["evidence",plan.evidence],["support",plan.support_files]])for(const x of rows)add("frozen-"+kind+":"+x.path,/^[0-9a-f]{64}$/.test(x.sha256)&&Number.isSafeInteger(x.bytes)&&x.bytes>=0&&!x.path.startsWith("/")&&!x.path.split("/").includes(".."));
 add("proof-limits-exact",eq(plan.limits,old.limits.original_proof_stage_limits)&&eq(p.limits,old.limits));add("runtime-identity-exact",eq(p.runtime_artifact,old.runtime_artifact)&&p.runtime_artifact.id===17787232837&&eq(plan.runtime,ip.runtime));
 const wrap=text(current.wrapper.git_blob),diag=text(current.diagnostic.git_blob),wf=text(current.workflow.git_blob);
 add("wrapper-packer-coupling",wrap.includes('assert helper["sha256"] == "'+current.packer.sha256+'"')&&p.helpers.packer.sha256===current.packer.sha256);
 add("result-prefix-consistent",wrap.split("e8-native-fixed-prefix624-").length-1===2&&diag.includes("e8-native-fixed-prefix624-")&&!wrap.includes("e8-native-fixed-carry624-")&&!diag.includes("e8-native-fixed-carry624-"));
 add("wrapper-fixed-input",wrap.includes(c.schema)&&wrap.includes(c.input.plan_status)&&wrap.includes(c.input.transport.sha256)&&wrap.includes(c.input.validator.sha256));
 for(const literal of ['p["proof"]["target_count"] == 1','p["proof"]["accepted_input_pairs"] == 624','os.environ["GITHUB_RUN_ATTEMPT"] == "1"','resource.setrlimit(resource.RLIMIT_CPU, (1200,1200))','resource.setrlimit(resource.RLIMIT_AS, (8*1024**3,8*1024**3))','master["status"] == "passed"','master["completed_targets"] == proof["target_order"]'])add("wrapper-guard:"+literal,wrap.includes(literal));
 const curPaths=wf.split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1)),basePaths=text(c.baseline.workflow).split("\n").filter(x=>/^            \//.test(x)).map(x=>x.trim().slice(1));
 add("exact-workflow-path-set",curPaths.length===97&&new Set(curPaths).size===97&&eq(curPaths,checkout.paths.map(x=>x.path)));
 const nodes={};for(const set of [meta.parent_runtime,meta.executed_baseline_runtime,meta.source_alias])for(const n of set.nodes){add("canonical-saved-node:"+n.sha,G.treeHash(n.entries)===n.sha);nodes[n.sha]=n.entries;}
 function resolve(tree,path){let id=tree;const seg=path.split("/");for(let j=0;j<seg.length;j++){const es=nodes[id];if(!es)throw Error("Missing canonical node "+id);const e=es.find(x=>x.path===seg[j]);if(!e)return null;if(j===seg.length-1)return e;if(e.type!=="tree")return null;id=e.sha;}return null;}
 add("fixed-parent-commit",meta.commits[c.parent.commit].tree.sha===c.parent.tree&&meta.commits[c.parent.commit].parents.length===1&&meta.commits[c.parent.commit].parents[0].sha==="56dfd482dec20793023f53be5616e91c595fec6a");
 add("executed-baseline-commit",meta.commits[c.baseline.head].tree.sha===c.baseline.tree&&c.baseline.run===52203175711&&c.baseline.job===161429470597&&c.baseline.conclusion==="failure");
 for(const path of basePaths){const e=resolve(c.baseline.tree,path);add("executed-baseline-runtime:"+path,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===meta.executed_baseline_runtime.resolved[path]?.sha);}
 const byPath=Object.fromEntries(checkout.paths.map(x=>[x.path,x]));
 for(const row of checkout.paths){const e=resolve(c.parent.tree,row.path);if(row.origin==="NEW_EXACT_CONTROL_OR_ALIAS")add("new-runtime-path-absent:"+row.path,e===null);else add("inherited-runtime-path:"+row.path,!!e&&e.sha===row.pin.git_blob&&e.mode==="100644"&&e.type==="blob"&&e.size===row.pin.bytes);
   add("runtime-pin-complete:"+row.path,/^[0-9a-f]{40}$/.test(row.pin.git_blob)&&/^[0-9a-f]{64}$/.test(row.pin.sha256)&&Number.isSafeInteger(row.pin.bytes));
   if(!row.opaque)add("runtime-complete-text:"+row.path,samePin(text(row.pin.git_blob),row.pin));else add("runtime-opaque-unread:"+row.path,row.body_read===false);
 }
 for(const binding of [p.wrapper,...Object.values(p.helpers)]){const row=byPath[binding.path];add("actual-helper-consumer:"+binding.path,!!row&&row.pin.sha256===binding.sha256&&row.pin.bytes===binding.bytes);}
 add("source-alias-bundle",resolve(c.source.subtree.tree,"original_output/freeze/leading_three_twelve_prefix624_source.bundle")?.sha===c.source.bundle.git_blob);add("source-alias-receipt",resolve(c.source.subtree.tree,"original_output/freeze/FREEZE_RECEIPT.json")?.sha===c.source.freeze.git_blob);add("source-graft-additive",resolve(c.parent.tree,c.source.subtree.path)===null);
 const parts=json(c.input.parts.git_blob);let offset=0;for(const [i,x]of parts.parts.entries()){const row=byPath[x.path];add("Prefix-part:"+i,!!row&&row.pin.git_blob===x.git_blob_sha&&row.pin.sha256===x.sha256&&row.pin.bytes===x.bytes&&x.offset===offset&&x.bytes>0&&x.bytes<=4194304);offset+=x.bytes;}
 add("Prefix-whole-transport",parts.parts.length===67&&offset===277299310&&p.intake_transport.delta_archive.bytes===offset&&p.intake_transport.delta_archive.sha256===c.input.archive_sha256);
 const base=json(I.base_parts.git_blob);for(const x of base.parts){const row=byPath["research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/"+x.path];add("base-part:"+x.index,!!row&&row.pin.sha256===x.sha256&&row.pin.bytes===x.bytes);}
 for(const token of [current.outer.sha256,current.wrapper.sha256,current.packer.sha256,current.diagnostic.sha256,c.input.parts.sha256])add("workflow-deployed-digest:"+token,wf.includes(token));
 add("workflow-subject",wf.includes(c.branch)&&wf.includes(c.ci));
 add("workflow-attempt-and-job-budget",wf.includes("GITHUB_RUN_ATTEMPT")&&wf.includes("timeout-minutes: 360")&&wf.includes("==359"));
 add("audit-qualification",api.strict_sequence.includes("imported #print axioms audit")&&api.type_audit_qualification.includes("No imported full-type printing"));
 add("no-new-native-credit",api.new_source_compiled===false&&api.actual_native_result===null&&inv.source_changes===0&&inv.proof_algorithm_changes===0&&inv.limit_changes===0);
 const failed=out.filter(x=>!x.pass);return{schema:"p196.leading312-native01-author-static-verification.v1",status:failed.length?"FAIL":"PASS",checks:out,counts:{pass:out.length-failed.length,fail:failed.length,total:out.length,functions:count,unchanged_functions:unchanged,required_records:102,runtime_paths:97,base_runtime_paths:98,source_evidence:483,source_support:29},failed,scope:"Pure deterministic source/metadata verification only; no compiler, checker, runtime, originals, opaque bodies, LOCAL objects, or refs."};
}