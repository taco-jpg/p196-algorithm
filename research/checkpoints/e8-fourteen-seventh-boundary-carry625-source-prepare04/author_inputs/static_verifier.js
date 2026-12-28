(function VerifyFourteenPreparation04(T,I,H,G){
 const checks=[],check=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});};
 const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),json=x=>JSON.stringify(x,null,2)+"\n";
 const text=role=>{const p=I.roles[role];if(!p||typeof T[p.git_blob]!=="string")throw Error("complete input "+role);return T[p.git_blob];},obj=role=>JSON.parse(text(role));
 const py=x=>JSON.parse(x.replace(/"(?:\\.|[^"\\])*"|\b(?:True|False|None)\b/g,m=>m[0]==='"'?m:({True:"true",False:"false",None:"null"})[m]));
 const P=eval(text("derive_helpers")),F=eval("("+text("function_parser")+")"),W=eval(text("workflow_parser"));
 const d=text("driver"),bd=text("baseline_driver"),wf=text("workflow"),bw=text("baseline_workflow"),c=obj("config"),o=obj("outer"),bouter=obj("baseline_outer"),plan=obj("proof_plan"),bplan=obj("baseline_plan"),stat=obj("static"),desc=obj("descriptor"),rt=obj("runtime"),api=obj("API"),inv=obj("inverse"),meta=obj("metadata_inverse"),order=obj("metadata_serialization");
 const constant=(s,n)=>py(P.assignment(s,n).text);
 for(const [sha,p] of Object.entries(I.ordinary)){
  const s=T[sha];check("full UTF8 body "+sha,typeof s==="string");if(typeof s!=="string")continue;
  const q=G.textPin(s);for(const field of ["git_blob","sha256","bytes"])check("identity "+sha+" "+field,q[field]===p[field]);
 }
 const B={};for(const role of ["driver","workflow","outer","proof_plan","static","descriptor","required105","input_bindings"]){const r="baseline_"+(role==="proof_plan"?"plan":role);B[role]=["driver","workflow"].includes(role)?text(r):obj(r);}
 const out=eval(text("generator"))(B,c,H,G,P);
 for(const role of ["driver","workflow","outer","proof_plan","static","descriptor","required105","input_bindings"])check("exact generator output "+role,(typeof out[role]==="string"?out[role]:json(out[role]))===text(role));
 const M=eval(text("metadata_generator"))({...B,runtime:obj("baseline_runtime"),API:obj("baseline_API"),contract:obj("baseline_contract")},out,c,obj("metadata_inputs"),H,G,F,W,P);
 for(const role of ["runtime","API","contract","metadata_inverse"])check("exact metadata output "+role,json(M[role])===text(role));
 for(const [role,before,after] of [["driver",bd,d],["workflow",bw,wf]]){
  check(role+" whole positioned forward",P.apply(before,inv[role].groups)===after);
  check(role+" whole positioned reverse",P.apply(after,inv[role].groups,true)===before);
  for(const [i,g] of inv[role].groups.entries())check(role+" complete exact group "+i,g.count===g.before_offsets.length&&g.count===g.after_offsets.length&&g.count>0);
 }
 function applyJSON(value,groups,reverse=false){let v=JSON.parse(JSON.stringify(value));for(const g of reverse?[...groups].reverse():groups){const from=reverse?"after":"before",to=reverse?"before":"after";if(!g.path.length){if(!eq(v,g[from]))throw Error("root inverse");v=JSON.parse(JSON.stringify(g[to]));continue;}let parent=v;for(const k of g.path.slice(0,-1))parent=parent[k];const key=g.path.at(-1);if(Object.hasOwn(parent,key)!==g[from+"_present"]||(g[from+"_present"]&&!eq(parent[key],g[from])))throw Error("JSON inverse "+g.path.join("."));if(g[to+"_present"])parent[key]=JSON.parse(JSON.stringify(g[to]));else delete parent[key];}return v;}
 function ordered(v,rows){const lookup=new Map(rows.map(r=>[JSON.stringify(r.path),r.keys]));function visit(x,path){if(!x||typeof x!=="object")return x;if(Array.isArray(x))return x.map((y,i)=>visit(y,[...path,i]));const keys=lookup.get(JSON.stringify(path));if(!keys||!eq([...keys].sort(),Object.keys(x).sort()))throw Error("serialization order "+JSON.stringify(path));return Object.fromEntries(keys.map(k=>[k,visit(x[k],[...path,k])]));}return visit(v,[]);}
 for(const [role,x] of Object.entries(inv.json)){
  const baseline="baseline_"+(role==="proof_plan"?"plan":role),f=applyJSON(obj(baseline),x.groups),r=applyJSON(obj(role),x.groups,true);
  check("control JSON exact forward "+role,json(f)===text(role));check("control JSON exact reverse "+role,json(r)===text(baseline));
 }
 for(const [role,x] of Object.entries(meta.groups)){
  const orders=order.roles[role],f=applyJSON(obj("baseline_"+role),x.changes),r=applyJSON(obj(role),x.changes,true);
  check("metadata structural forward "+role,eq(f,obj(role)));check("metadata structural reverse "+role,eq(r,obj("baseline_"+role)));
  check("metadata byte forward with full key order "+role,json(ordered(f,orders.after_object_key_order))===text(role));
  check("metadata byte reverse with full key order "+role,json(ordered(r,orders.before_object_key_order))===text("baseline_"+role));
 }
 const fs=F(d,I.roles.driver),bs=F(bd,I.roles.baseline_driver);check("all 42 functions",fs.length===42&&bs.length===42&&api.functions.length===42);
 for(let i=0;i<fs.length;i++){
  const a=api.functions[i];check("function complete before "+a.name,eq(a.before,bs[i]));check("function complete after "+a.name,eq(a.after,fs[i]));
  check("header unchanged "+a.name,a.header_unchanged===true&&bs[i].header===fs[i].header);
  const allowed=["common","validate_primitive_plan"].includes(a.name);check("full unchanged function or exact declared exception "+a.name,allowed||bs[i].text===fs[i].text);
 }
 check("exact changed functions",eq(api.changed_function_names,["common","validate_primitive_plan"])&&api.unchanged_complete_body_count===40);
 for(const n of api.nested_functions){check("nested before "+n.name,bd.slice(n.before.start_utf16,n.before.end_utf16)===n.before.text);check("nested after "+n.name,d.slice(n.after.start_utf16,n.after.end_utf16)===n.after.text);check("nested body exact "+n.name,n.before.text===n.after.text);}
 const val=fs.find(x=>x.name==="validate_primitive_plan"),oldval=bs.find(x=>x.name==="validate_primitive_plan");check("sole validation edit sequence",oldval.text.replace('specification["preparation_sequence"] == 3','specification["preparation_sequence"] == 4')===val.text);
 const common=fs.find(x=>x.name==="common"),oldcommon=bs.find(x=>x.name==="common");check("sole common edit checkout namespace",oldcommon.text.replace("e8-fourteen-seventh-boundary-carry62503-checkout","e8-fourteen-seventh-boundary-carry62504-checkout")===common.text);
 for(const name of ["checked_staging","prepare","freeze","restore","original_recovered","first_attempt","resource_limits","limited_source_command"])check("unchanged complete sensitive function "+name,fs.find(x=>x.name===name).text===bs.find(x=>x.name===name).text);
 for(const name of ["LIMITS","ARTIFACTS","SOURCE_BINDING","ORIGINAL_INTAKE","ACCEPTED","TARGET_ORDER","TARGET_BINDINGS","EXPECTED_COUNTS","EXPECTED_SCOPE","INPUT_PLAN_VALUE","INPUT_PROFILE","ORIGINAL_RUNTIME","ORIGINAL_NATIVE_LIMITS","NATIVE_RESULT_INTAKE"])check("unchanged exact constant "+name,eq(constant(d,name),constant(bd,name)));
 check("exact old prefix diagnosis",constant(bd,"SOURCE_PREFIX")===c.repair.old_source_prefix);
 check("exact new source04 prefix",constant(d,"SOURCE_PREFIX")===c.repair.new_source_prefix);
 check("unchanged target source record",eq(plan.modules,bplan.modules)&&Object.values(plan.modules).length===1);
 check("descriptor only metadata sequence",desc.preparation_sequence===4&&desc.first_for_this_source===false&&desc.source_revision==="SOURCE04");
 check("descriptor public target fixed",eq(desc.targets,obj("baseline_descriptor").targets));
 const source=text("baseline_source"),required=obj("required105"),map=obj("actual_map"),receipt=obj("actual_receipt"),sourceAPI=obj("source_API"),root=obj("source_root");
 check("source remains exact adopted bytes",eq(G.textPin(source),c.source.source)&&eq(root.source,c.source.source));
 check("complete map625 and receipt",Object.keys(map).length===625&&receipt.pairs===625&&receipt.modules_sha256===I.roles.actual_map.sha256);
 check("required105 exact inherited document",text("required105")===text("baseline_required105")&&required.count===105&&Object.keys(required.records).length===105);
 for(const [name,record] of Object.entries(required.records))check("complete accepted required record "+name,eq(record,map[name]));
 check("no source reproof or pending suppliers",c.source.pending_source_dependencies.length===0&&sourceAPI.pending_mathematical_providers.length===0);
 for(const ep of c.source.source_public_types){check("exact public type "+ep.name,source.includes(ep.header));check("public type digest "+ep.name,eq(G.textPin(ep.header),ep.header_pin));}
 check("root source status uncompiled",root.kernel_verified===false&&root.actual_freeze===null&&root.actual_native===null);
 for(let i=0;i<465;i++)check("original evidence "+i,eq(plan.evidence[i],bplan.evidence[i]));
 for(let i=0;i<21;i++)check("original support "+i,eq(plan.support_files[i],bplan.support_files[i]));
 const s=o.staging,stage=plan.fourteen_seventh_boundary_carry625_staging,sc=constant(d,"SOURCE_CONTROL_BINDINGS");
 check("all stage installation records",eq(sc,s.source_control_bindings)&&eq(sc,stage.source_control_installations));
 check("exact stage metadata",eq(stage.actual_metadata,s.actual_metadata));
 check("native input unchanged625",eq(plan.native_input,bplan.native_input)&&eq(o.accepted_input,bouter.accepted_input));
 check("result controller remains279f",eq(plan.required_result_intake,bplan.required_result_intake)&&o.original_intake.controller_sha256==="20b2ac87db311b14b9aa2adf61ae70f1767794caa77ec8e04f1a63d49fce2ab8");
 const expectedEvidence=[...s.evidence_copies,...s.actual_metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}));
 check("full suffix19 evidence order",eq(plan.evidence.slice(465),expectedEvidence));
 check("full suffix9 support order",eq(plan.support_files.slice(21),sc.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))));
 for(const [name,value] of Object.entries({HELPERS:o.helpers,STATIC_INPUTS:s.static_inputs,STAGING:s,BUNDLE_BINDINGS:stat.bundle_files,TARGET_ORDER:plan.target_order,TARGET_BINDINGS:plan.modules,SOURCE_CONTROL_BINDINGS:s.source_control_bindings}))check("all complete stage constant "+name,eq(constant(d,name),value));
 const writes=[...sc.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes})),...plan.target_order.map(n=>({path:plan.modules[n].path,sha256:plan.modules[n].sha256,bytes:plan.modules[n].bytes})),{path:constant(d,"NEW_PLAN"),sha256:I.roles.proof_plan.sha256,bytes:I.roles.proof_plan.bytes},...expectedEvidence];
 check("30 unique writes",writes.length===30&&new Set(writes.map(x=>x.path)).size===30);
 const ci=constant(d,"CI"),sp=constant(d,"SOURCE_PREFIX")+"/",ep=constant(d,"EVIDENCE_PREFIX")+"/";
 const allows=(path,prefix=sp)=>path.startsWith(ci)||path.startsWith(prefix)||path.startsWith(ep);
 for(const item of writes)check("exact allowed current write "+item.path,allows(item.path));
 const target=Object.values(plan.modules)[0];
 check("old prefix rejects exact source04 target",!allows(target.path,c.repair.old_source_prefix+"/"));
 check("new prefix admits only selected source path set",eq(writes.filter(x=>x.path.startsWith(sp)).map(x=>x.path),[target.path]));
 check("negative unrelated source prefix",!allows("research/checkpoints/e8-fourteen-seventh-boundary-source05/sources/unselected.lean"));
 check("negative sibling-prefix collision",!allows(c.repair.new_source_prefix+"_extra/target.lean"));
 check("negative old source03 rejected",!allows(c.repair.old_source_prefix+"/P196/NeutralNineCap/EightBulkFourteenSeventhBoundary.lean"));
 check("exact unchanged guard source",d.includes(c.repair.unchanged_allowlist_expression)&&d.includes(c.repair.unchanged_selected_source_set));
 for(const item of stat.bundle_files){const path=c.names.checkpoint+"/"+item.path,r=rt.paths.find(r=>r.path===path);check("complete bundle binding "+item.path,!!r&&r.sha256===item.sha256&&r.bytes===item.bytes);}
 check("18 bundle files and total bytes",stat.bundle_files.length===18&&stat.bundle_file_count===18&&stat.bundle_bytes===stat.bundle_files.reduce((n,x)=>n+x.bytes,0));
 check("outer proof-plan bytes",s.proof_plan.sha256===I.roles.proof_plan.sha256&&s.proof_plan.bytes===I.roles.proof_plan.bytes);
 check("outer static bytes",s.static_inputs.sha256===I.roles.static.sha256&&s.static_inputs.bytes===I.roles.static.bytes);
 check("outer runner bytes",o.runner.sha256===I.roles.driver.sha256&&o.runner.bytes===I.roles.driver.bytes&&o.runner.path===c.names.ci+"/hosted_primitive_two_prepare.py");
 check("workflow literal outer digest",wf.includes("FOUNDATION_PLAN_SHA256: '"+I.roles.outer.sha256+"'"));
 check("workflow dynamic runner SHA and size guards exact",wf.includes("assert source.stat().st_size==runner['bytes']")&&wf.includes("assert hashlib.sha256(source.read_bytes()).hexdigest()==runner['sha256']"));
 check("workflow current identities",wf.includes(c.names.branch)&&wf.includes(c.names.workflow)&&wf.includes(c.names.ci)&&!wf.includes("source-prepare03")&&!wf.includes("source_prepare03_v1"));
 const at=wf.indexOf("          sparse-checkout: |\n"),tail=wf.slice(at+"          sparse-checkout: |\n".length),selected=[];for(const line of tail.split("\n")){if(!line.startsWith("            "))break;const path=line.trim().replace(/^\//,"");if(path)selected.push(path);}
 check("all exact workflow selectors",eq(selected,rt.selectors));
 check("137 distinct physical selectors",rt.paths.length===137&&new Set(rt.paths.map(x=>x.path)).size===137&&new Set(selected).size===137);
 for(const r of rt.paths){check("runtime path selected "+r.path,selected.includes(r.path));check("runtime file mode "+r.path,r.mode==="100644");if(!r.opaque){const body=T[r.git_blob];check("complete ordinary runtime "+r.path,typeof body==="string"&&G.textPin(body).sha256===r.sha256&&G.textPin(body).bytes===r.bytes);}else check("opaque not in input body set "+r.path,!Object.hasOwn(T,r.git_blob));}
 check("29 new and108 inherited",rt.paths.filter(x=>!x.inherited).length===29&&rt.paths.filter(x=>x.inherited).length===108);
 const blocks=W(wf,G.textPin),oldBlocks=W(bw,G.textPin);for(let i=0;i<blocks.length;i++){check("complete workflow block before "+i,eq(api.workflow_inline_blocks[i].before,{...oldBlocks[i],source:I.roles.baseline_workflow}));check("complete workflow block after "+i,eq(api.workflow_inline_blocks[i].after,{...blocks[i],source:I.roles.workflow}));}
 check("no resource changes",eq(o.limits,bouter.limits)&&eq(o.limits,{address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260}));
 check("all new actual slots null",["actual_source_freeze","actual_LOCAL_commit","actual_LOCAL_tree","actual_source_plan","actual_bundle","actual_native"].every(k=>c[k]===null));
 const failures=checks.filter(x=>!x.pass);return{schema:"p196.q14-source04-preparation04-author-static-checks.v1",status:failures.length?"FAIL":"PASS",checks,passed:checks.length-failures.length,failed:failures.length,failures,source_changes:0,driver_executed:false,compiler_calls:0,runtime_actions:0,original_requests:0};
})
