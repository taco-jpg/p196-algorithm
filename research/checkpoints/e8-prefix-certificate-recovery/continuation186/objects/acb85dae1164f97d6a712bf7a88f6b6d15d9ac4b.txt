(function VerifyLateTerminalThreePreparation(index,texts){
 const pinById=Object.fromEntries(index.inputs.map(x=>[x.id,x.pin])),get=id=>texts[pinById[id].git_blob],obj=id=>JSON.parse(get(id));
 const H=eval(get("hash_utility")),G=H,T=eval(get("derivation_helpers")),F=eval("("+get("function_parser")+")"),W=eval(get("workflow_parser"));
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),identical=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
 const pin=(id,s,p)=>{const q=H.textPin(s);for(const k of ["git_blob","sha256","bytes"])check(id+":"+k,q[k]===p[k]);return q;};
 const json=x=>JSON.stringify(x,null,2)+"\n",count=(s,t)=>s.split(t).length-1;
 const readGlobal=(s,name)=>JSON.parse(T.assignment(s,name).text.replace(/"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|\b(?:True|False|None)\b/g,m=>m[0]==='"'||m[0]==="'"?m:({True:"true",False:"false",None:"null"})[m]));
 for(const row of index.inputs){check("input:"+row.id+":present",typeof texts[row.pin.git_blob]==="string");if(typeof texts[row.pin.git_blob]==="string")pin("input:"+row.id,texts[row.pin.git_blob],row.pin);}
 check("inputs:unique_ids",new Set(index.inputs.map(x=>x.id)).size===index.inputs.length);
 const cfg=obj("config"),api=obj("API"),runtime=obj("runtime"),contract=obj("contract"),inv=obj("inverse"),vi=obj("view_inverse"),sourceAPI=obj("source_API"),dep=obj("source_dependencies"),root=obj("source_root_adoption"),req=obj("required104"),hist=obj("historical105"),actual=obj("actual625"),sourcePacket=obj("source_packet");
 const reproduced=eval(get("derivation_assembler"))(obj("derivation_inputs"),texts),M=reproduced.metadata,C=reproduced.controls,g=M.globals,N=cfg.names;
 for(const [name,id] of Object.entries({inputBindings:"input_bindings",descriptor:"descriptor",proofPlan:"proof_plan",staticFiles:"static_files"}))check("derivation:full_text:"+name,M.outputs[name]===get(id));
 for(const name of ["driver","workflow","outer"])check("derivation:full_text:"+name,C[name]===get(name));
 const driver=get("driver"),workflow=get("workflow"),plan=obj("proof_plan"),staticFiles=obj("static_files"),descriptor=obj("descriptor"),bindings=obj("input_bindings"),baseDriver=get("baseline_driver"),baseWorkflow=get("baseline_workflow");
 const oldFunctions=F(baseDriver,H.textPin(baseDriver)),newFunctions=F(driver,H.textPin(driver)),byName=Object.fromEntries(newFunctions.map(x=>[x.name,x]));
 const oldByName=Object.fromEntries(oldFunctions.map(x=>[x.name,x]));
 check("inverse:27_driver_groups",inv.driver_groups.length===27);
 check("inverse:13_workflow_groups",inv.workflow_groups.length===13);
 for(const [id,before,after,groups] of [["driver",baseDriver,driver,inv.driver_groups],["workflow",baseWorkflow,workflow,inv.workflow_groups]]){
  check("inverse:"+id+":forward",T.apply(before,groups)===after);
  check("inverse:"+id+":reverse",T.apply(after,groups,true)===before);
  let current=before;
  for(const [i,d] of groups.entries()){
   check("inverse:"+id+":"+i+":before_count",count(current,d.before)===d.count);
   check("inverse:"+id+":"+i+":before_offsets",identical([...current.matchAll(new RegExp(d.before.replace(/[.*+?^${}()|[\]\\]/g,"\\$&"),"g"))].map(m=>m.index),d.before_offsets));
   current=T.apply(current,[d]);
   check("inverse:"+id+":"+i+":after_offsets",d.after_offsets.every(p=>current.slice(p,p+d.after.length)===d.after));
  }
 }
 function applyDelta(value,changes,reverse){
  let out=JSON.parse(JSON.stringify(value));
  for(const d of reverse?[...changes].reverse():changes){
   const has=reverse?d.after_present:d.before_present,want=reverse?d.before_present:d.after_present,from=reverse?d.after:d.before,to=reverse?d.before:d.after;
   if(!d.path.length){if(!has||!eq(out,from))throw Error("root JSON inverse");out=JSON.parse(JSON.stringify(to));continue;}
   let parent=out;for(const key of d.path.slice(0,-1))parent=parent[key];
   const key=d.path.at(-1);if(Object.hasOwn(parent,key)!==has||(has&&!eq(parent[key],from)))throw Error("JSON inverse at "+d.path.join("."));
   if(want)parent[key]=JSON.parse(JSON.stringify(to));else delete parent[key];
  }return out;
 }
 const jsonPairs=[["outer","baseline_outer","outer",inv.outer],...Object.entries({input_bindings:"baseline_input_bindings",descriptor:"baseline_descriptor",proof_plan:"baseline_proof_plan",static_files:"baseline_static"}).map(([name,old])=>[name,old,name,inv.source_metadata.groups[name]]),...Object.entries({runtime:"baseline_runtime",API:"baseline_API",contract:"baseline_contract"}).map(([name,old])=>["view:"+name,old,name,vi.groups[name]])];
 for(const [id,oldid,newid,d] of jsonPairs){
  pin("JSON:"+id+":before",get(oldid),d.before);pin("JSON:"+id+":after",get(newid),d.after);
  const a=obj(oldid),b=obj(newid);
  check("JSON:"+id+":complete_delta",identical(T.jsonDelta(a,b),d.changes));
  check("JSON:"+id+":forward",eq(applyDelta(a,d.changes,false),b));
  check("JSON:"+id+":reverse",eq(applyDelta(b,d.changes,true),a));
 }
 check("functions:42",oldFunctions.length===42&&newFunctions.length===42&&api.functions.length===42);
 const changed=[];
 for(let i=0;i<newFunctions.length;i++){
  const a=oldFunctions[i],b=newFunctions[i],row=api.functions[i];
  check("function:"+b.name+":full_before",eq(row.before,a));check("function:"+b.name+":full_after",eq(row.after,b));
  check("function:"+b.name+":header",a.header===b.header&&row.header_unchanged===true);
  check("function:"+b.name+":whole_claim",row.whole_unchanged===(a.text===b.text));if(a.text!==b.text)changed.push(b.name);
 }
 check("functions:exact_seven_changes",eq(changed,["common","validate_static","build_actual_specification","validate_primitive_plan","prepare","checked_staging","freeze"]));
 check("functions:35_unchanged",api.unchanged_complete_body_count===35&&api.changed_complete_body_count===7);
 check("functions:6_literal_edits",inv.function_literal_edits.length===6);
 for(const d of inv.function_literal_edits){
  check("literal_function:"+d.name+":forward",T.apply(oldByName[d.name].text,d.groups)===byName[d.name].text);
  check("literal_function:"+d.name+":reverse",T.apply(byName[d.name].text,d.groups,true)===oldByName[d.name].text);
 }
 for(const name of ["restore","original_recovered","accepted_metadata","resource_limits","exact_native_bundle","scoped_endpoints","source_maintenance"]){
  check("immutable_function:"+name,byName[name].text===oldByName[name].text);
 }
 check("source_validator:whole",byName.validate_primitive_plan.text===get("validation"));
 check("nested:seven",api.nested_functions.length===7);
 for(const row of api.nested_functions){
  check("nested:"+row.name+":before",baseDriver.slice(row.before.start_utf16,row.before.end_utf16)===row.before.text);
  check("nested:"+row.name+":after",driver.slice(row.after.start_utf16,row.after.end_utf16)===row.after.text);
  check("nested:"+row.name+":whole",row.before.text===row.after.text&&row.header_unchanged&&row.whole_unchanged);
 }
 const oldBlocks=W(baseWorkflow,H.textPin),newBlocks=W(workflow,H.textPin);
 check("workflow:3_blocks",oldBlocks.length===3&&newBlocks.length===3&&api.workflow_inline_blocks.length===3);
 for(let i=0;i<newBlocks.length;i++){check("workflow:block:"+i+":before",api.workflow_inline_blocks[i].before.text===oldBlocks[i].text);check("workflow:block:"+i+":after",api.workflow_inline_blocks[i].after.text===newBlocks[i].text);pin("workflow:block:"+i,newBlocks[i].text,api.workflow_inline_blocks[i].after.pin);}
 check("workflow:full_API",api.workflow_complete_source===workflow);
 for(const [name,value]of Object.entries(g))check("global:"+name,eq(readGlobal(driver,name),value));
 check("global:PLAN_KEYS_unchanged",T.assignment(driver,"PLAN_KEYS").text===T.assignment(baseDriver,"PLAN_KEYS").text);
 const expectedLimits={address_space_bytes:8589934592,cpu_affinity_count:1,cpu_seconds:1200,wall_seconds:1260};
 check("resources:exact",eq(g.LIMITS,expectedLimits)&&eq(readGlobal(baseDriver,"LIMITS"),expectedLimits)&&eq(api.limits,expectedLimits)&&eq(contract.limits,expectedLimits));
 check("workflow:timeout100",/^    timeout-minutes: 100$/m.test(workflow));
 check("workflow:permissions",/^permissions:\n  contents: read\n  actions: read$/m.test(workflow));
 check("workflow:single_thread",workflow.includes("LEAN_NUM_THREADS: '1'")&&workflow.includes("PYTHONOPTIMIZE: '0'"));
 check("workflow:actions_pins_unchanged",eq([...workflow.matchAll(/^\s+uses: (\S+)/gm)].map(m=>m[1]),[...baseWorkflow.matchAll(/^\s+uses: (\S+)/gm)].map(m=>m[1])));
 const controls=g.SOURCE_CONTROL_BINDINGS,evidence=g.STAGING.evidence_copies,metadata=g.STAGING.actual_metadata;
 check("scope:3_targets13_endpoints",g.TARGET_ORDER.length===3&&g.EXPECTED_COUNTS.printed_endpoints===13&&eq(g.STAGING.endpoint_counts,[10,2,1]));
 check("scope:full_modules",eq(plan.modules,g.TARGET_BINDINGS)&&eq(plan.target_order,g.TARGET_ORDER)&&eq(plan.target_counts,g.EXPECTED_COUNTS)&&eq(plan.scope,g.EXPECTED_SCOPE));
 check("scope:13_prints",Object.values(g.TARGET_BINDINGS).reduce((n,t)=>n+t.endpoints.length,0)===13);
 check("ledger:20_evidence",evidence.length===20);
 check("ledger:3_actual_metadata",metadata.length===3);
 check("ledger:9_controls",controls.length===9);
 check("ledger:24_bundle",g.BUNDLE_BINDINGS.length===24&&staticFiles.bundle_file_count===24&&eq(staticFiles.bundle_files,g.BUNDLE_BINDINGS));
 check("ledger:bundle_bytes",staticFiles.bundle_bytes===g.BUNDLE_BINDINGS.reduce((n,x)=>n+x.bytes,0));
 const ledger=[...controls,...g.TARGET_ORDER.map(n=>g.TARGET_BINDINGS[n]),{path:g.NEW_PLAN,sha256:g.STAGING.proof_plan.sha256,bytes:g.STAGING.proof_plan.bytes},...evidence,...metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes,replaced_original_sha256:null}));
 check("ledger:36_unique",ledger.length===36&&new Set(ledger.map(x=>x.path)).size===36&&g.STAGING.fresh_write_count===36);
 for(const row of ledger)check("ledger:allowed:"+row.path,row.path.startsWith(g.CI)||row.path.startsWith(g.SOURCE_PREFIX+"/")||row.path.startsWith(g.EVIDENCE_PREFIX+"/"));
 check("ledger:exact_source_paths",eq(ledger.filter(x=>x.path.startsWith(g.SOURCE_PREFIX+"/")).map(x=>x.path).sort(),Object.values(g.TARGET_BINDINGS).map(x=>x.path).sort()));
 check("guard:complete_ledger_before_prefix",byName.checked_staging.text.indexOf('record["writes"] == expected_writes')<byName.checked_staging.text.indexOf('item["path"].startswith((CI, SOURCE_PREFIX + "/", EVIDENCE_PREFIX + "/"))'));
 check("guard:exact_selected_source_set",byName.checked_staging.text.includes('{name for name in writes if name.startswith(SOURCE_PREFIX + "/")} == {TARGET_BINDINGS[name]["path"] for name in TARGET_ORDER}'));
 const basePlan=obj("baseline_proof_plan");
 for(let i=0;i<465;i++)check("inherited_evidence:"+i,identical(plan.evidence[i],basePlan.evidence[i]));
 for(let i=0;i<21;i++)check("inherited_support:"+i,identical(plan.support_files[i],basePlan.support_files[i]));
 check("plan:evidence488",plan.evidence.length===488&&eq(plan.evidence.slice(465),[...evidence,...metadata].map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))));
 check("plan:support30",plan.support_files.length===30&&eq(plan.support_files.slice(21),controls.map(x=>({path:x.path,sha256:x.sha256,bytes:x.bytes}))));
 const sourcePool={};
 for(const s of sourceAPI.source_modules)sourcePool[s.module]=get(s.key);
 for(const s of sourceAPI.accepted_provider_files)sourcePool[s.module]=get("supplier:"+s.key);
 const fullPins=Object.fromEntries(index.inputs.map(x=>[x.pin.sha256,x.pin]));
 for(const x of g.BUNDLE_BINDINGS){const p=fullPins[x.sha256];check("bundle:full_body:"+x.path,!!p&&p.bytes===x.bytes);}
 for(const x of evidence){const p=fullPins[x.sha256];check("evidence:full_body:"+x.path,!!p&&p.bytes===x.bytes);check("evidence:bundle_alias:"+x.path,g.BUNDLE_BINDINGS.some(y=>y.path===x.bundle_path&&y.sha256===x.sha256&&y.bytes===x.bytes));}
 check("Root:exact_snapshot",eq(g.STAGING.source_root_adoption_snapshot,root));
 check("Root:1080_source_only",root.root_review.check_count===1080&&root.proof_credit===0&&root.actual_source_freeze===null&&root.actual_native_candidate===null);
 check("Root:source_order",eq(root.source_order,g.TARGET_ORDER));
 check("Root:packet",root.packet.git_blob_sha===pinById.source_packet.git_blob&&root.API.git_blob_sha===pinById.source_API.git_blob&&root.dependencies.git_blob_sha===pinById.source_dependencies.git_blob);
 check("Root:adoption_evidence",g.STAGING.source_root_adoption.git_blob===pinById.source_root_adoption.git_blob&&descriptor.root_source_adoption.git_blob===pinById.source_root_adoption.git_blob);
 check("AB:1124_full_pass",obj("base_checks").check_count===1124&&obj("base_checks").failed.length===0&&obj("base_checks").checks.every(x=>x.pass));
 check("C12:378_full_pass",obj("c12_checks").check_count===378&&obj("c12_checks").failed===0&&obj("c12_checks").checks.every(x=>x.pass));
 check("C12:full_source_lineage",obj("c12_inverse").current.full_text===get("C12")&&obj("c12_inverse").stages.length===2&&obj("c12_inverse").mathematical_declarations_unchanged===true&&obj("c12_inverse").options_unchanged===true);
 const imports=s=>[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),options=s=>[...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]);
 let declarations=0,endpointCount=0;
 function region(id,r,s){
  check(id+":complete_body",s.slice(r.start_utf16,r.end_utf16)===r.text);
  check(id+":complete_header",s.slice(r.header_start_utf16,r.header_end_utf16).trimEnd()===r.header.trimEnd());
  pin(id+":body_pin",r.text,r.complete_body_computed_pin);pin(id+":header_pin",r.header,r.complete_header_computed_pin);
  check(id+":unique_body",count(s,r.text)===1);check(id+":unique_header",count(s,r.header)===1);
 }
 for(const [i,s]of sourceAPI.source_modules.entries()){
  const body=get(s.key),target=g.TARGET_BINDINGS[s.module],d=descriptor.targets[i];
  pin("source:"+s.key,body,s.source);check("source:"+s.key+":imports",eq(imports(body),s.imports)&&eq(s.imports,target.imports));
  check("source:"+s.key+":options",eq(options(body),s.options)&&eq(s.options,target.options));
  check("source:"+s.key+":namespace",eq([...body.matchAll(/^namespace (\S+)$/gm)].map(m=>m[1]),[d.namespace]));
  check("source:"+s.key+":no_forbidden_tokens",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(body));
  check("source:"+s.key+":no_Q13_Q18",!s.imports.some(m=>/ThirteenLate|EighteenSeventh/.test(m)));
  for(const r of s.declarations)region("source:"+s.key+":"+r.name,r,body);
  declarations+=s.declarations.length;endpointCount+=s.endpoints.length;
  check("source:"+s.key+":target_header_list",eq(s.endpoints.map(x=>x.full_header),d.intended_types.map(x=>x.statement)));
  const prints=[...body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>({value:m[1],offset:m.index}));
  const endMatches=[...body.matchAll(/^end (\S+)$/gm)],end=endMatches[0];
  check("source:"+s.key+":one_end",endMatches.length===1&&end[1]===d.namespace);
  check("source:"+s.key+":all_prints_inside",prints.every(x=>x.offset<end.index));
  check("source:"+s.key+":scoped_print_order",eq(prints.map(x=>x.value.includes(".")?x.value:d.namespace+"."+x.value),target.endpoints));
  check("source:"+s.key+":no_extra_print",body.match(/^#print\b/gm)?.length===prints.length);
  check("source:"+s.key+":target_exact",target.sha256===s.source.sha256&&target.bytes===s.source.bytes&&eq(target.endpoints,s.endpoints.map(e=>e.name)));
  for(const e of s.endpoints){const r=s.declarations.find(x=>x.qualified_name===e.name);check("endpoint:"+e.name+":public",!!r&&!r.private&&r.kind==="theorem");check("endpoint:"+e.name+":exact_header",!!r&&r.header===e.full_header);check("endpoint:"+e.name+":header_pin",eq(e.header_pin,r?.complete_header_computed_pin));}
 }
 check("source:59_declarations",declarations===59);check("source:13_endpoints",endpointCount===13);
 check("C12:options_preserved_empty",sourceAPI.source_modules[2].options.length===0);
 check("sources:3_exact_root_bindings",root.sources.every((s,i)=>s.module===sourceAPI.source_modules[i].module&&s.source.git_blob_sha===sourceAPI.source_modules[i].source.git_blob&&eq(s.endpoints,sourceAPI.source_modules[i].endpoints.map(x=>x.name))));
 check("accepted:625",Object.keys(actual).length===625);
 check("required:104",Object.keys(req.records).length===104&&req.count===104);
 check("historical:105",Object.keys(hist.records).length===105&&hist.count===105);
 for(const [name,record]of Object.entries(hist.records))check("historical_record:"+name,eq(actual[name],record));
 for(const [name,record]of Object.entries(req.records))check("logical_record:"+name,eq(actual[name],record)&&eq(dep.accepted_logical.records[name],record));
 const sixth="P196.NeutralNineCap.EightBulkPhaseNineSixthProfile";
 check("logical_plus_context:exact105",eq({...req.records,[sixth]:actual[sixth]},hist.records));
 check("logical:Sixth_context_only",!Object.hasOwn(req.records,sixth)&&bindings.accepted_Sixth.module===sixth);
 for(const [label,r]of [["logical104",req],["historical105",hist]]){
  const order=r.ordered_required_modules,pos=Object.fromEntries(order.map((x,i)=>[x,i]));
  check(label+":unique_order",order.length===Object.keys(r.records).length&&new Set(order).size===order.length);
  for(const name of order)for(const child of r.records[name].imports.filter(x=>x.startsWith("P196.")))check(label+":edge:"+child+"->"+name,Object.hasOwn(pos,child)&&pos[child]<pos[name]);
 }
 for(const s of sourceAPI.accepted_provider_files){pin("provider:"+s.key,sourcePool[s.module],s.source);check("provider:"+s.key+":accepted_source",actual[s.module].source_sha256===s.source.sha256);check("provider:"+s.key+":imports",eq(imports(sourcePool[s.module]),s.imports));}
 for(const r of sourceAPI.direct_supplier_regions)region("supplier:"+r.module+"."+r.name,r,sourcePool[r.module]);
 for(let i=0;i<sourceAPI.inherited_macro_bindings.length;i++){
  const b=sourceAPI.inherited_macro_bindings[i],r=b.region||b,t=sourceAPI.macro_targets[i],target=t.target_region;
  region("macro:"+b.alias,r,sourcePool[r.module]);region("macro_target:"+b.alias,target,sourcePool[target.module]);
  check("macro:"+b.alias+":target",b.alias===t.alias&&target.private&&target.module===t.target_module&&target.qualified_name===t.target_name);
  check("macro:"+b.alias+":literal_target",eq([...r.text.matchAll(/`([A-Za-z0-9_.]+)/g)].map(m=>m[1]),[t.target_module,t.target_name]));
 }
 const targetPositions=Object.fromEntries(g.TARGET_ORDER.map((x,i)=>[x,i])),observedEdges=[];
 for(const name of g.TARGET_ORDER){
  const seen=new Set(),pending=new Set();
  function visit(child){
   if(Object.hasOwn(g.TARGET_BINDINGS,child)){if(!(targetPositions[child]<targetPositions[name]))throw Error("internal source cycle");if(pending.has(child))return;pending.add(child);for(const dep of g.TARGET_BINDINGS[child].imports)visit(dep);return;}
   if(seen.has(child))return;if(!actual[child])throw Error("missing accepted "+child);seen.add(child);for(const dep of actual[child].imports)if(dep.startsWith("P196."))visit(dep);
  }
  for(const child of g.TARGET_BINDINGS[name].imports)visit(child);
  const d=descriptor.targets.find(x=>x.module===name),internal=g.TARGET_BINDINGS[name].imports.filter(x=>Object.hasOwn(targetPositions,x));
  check("DAG:"+name+":complete104",seen.size===104&&eq([...seen].sort(),Object.keys(req.records).sort()));
  check("DAG:"+name+":descriptor",eq([...seen].sort(),d.required_project_dependency_names)&&eq([...pending].sort(),[...d.pending_same_cohort].sort()));
  if(internal.length)observedEdges.push({module:name,imports:internal});
 }
 check("DAG:2_internal_edges",eq(observedEdges,dep.same_cohort_edges)&&eq(observedEdges,g.STAGING.same_cohort_imports)&&observedEdges.length===2);
 check("runtime:143_unique",runtime.paths.length===143&&new Set(runtime.paths.map(x=>x.path)).size===143);
 check("runtime:selectors",eq(runtime.selectors,C.selectors)&&eq([...runtime.selectors].sort(),runtime.paths.map(x=>x.path).sort()));
 check("runtime:workflow_selectors",runtime.selectors.every(path=>workflow.includes(path)));
 const baseRows=obj("baseline_runtime").paths,baseMap=Object.fromEntries(baseRows.map(x=>[x.path,x]));
 let inherited=0,current=0,ordinary=0,opaque=0;
 for(const row of runtime.paths){
  check("runtime:"+row.path+":mode",row.mode==="100644");
  if(row.inherited){inherited++;const old=baseMap[row.path];check("runtime:"+row.path+":inherited_identity",!!old&&old.git_blob===row.git_blob&&old.bytes===row.bytes&&old.opaque===row.opaque);}
  else current++;
  if(row.opaque){opaque++;check("runtime:"+row.path+":opaque_not_fetched",!Object.hasOwn(texts,row.git_blob));}
  else {ordinary++;const s=texts[row.git_blob];check("runtime:"+row.path+":ordinary_present",typeof s==="string");if(typeof s==="string")pin("runtime:"+row.path,s,{git_blob:row.git_blob,sha256:row.sha256,bytes:row.bytes});}
 }
 check("runtime:counts",eq({total:143,current,inherited,opaque_metadata:opaque,ordinary_bodies:ordinary},{total:143,current:35,inherited:108,opaque_metadata:91,ordinary_bodies:52}));
 for(const c of controls){const r=runtime.paths.find(x=>x.path===c.control_path);check("install:"+c.role+":physical_alias",!!r&&r.sha256===c.sha256&&r.bytes===c.bytes);}
 check("install:ordered9",eq(controls,api.ordered_source_control_bindings)&&eq(controls,runtime.source_control_bindings));
 for(const [key,value]of Object.entries(contract).filter(([k])=>k.startsWith("actual_")))check("contract:"+key+":null",value===null);
 check("contract:fixed_parent",eq(contract.fixed_parent,cfg.fixed_parent)&&cfg.fixed_parent.commit==="4ff6021ec98c59a0db15620f02784de97136b50d"&&cfg.fixed_parent.tree==="8dfb721c6f5a5ce779ce0cf6c71e868109aba7de");
 check("contract:no_pending_external",contract.no_pending_external_imports===true&&contract.no_Q13_Q18_dependency===true);
 check("contract:root_exclusive",contract.root_exclusive.includes("runtime")&&contract.root_exclusive.includes("ref"));
 check("future:all_null",api.actual_source_freeze===null&&api.actual_native===null&&runtime.actual_source_freeze===null&&runtime.actual_native===null);
 return {schema:"p196.late-terminal-three-preparation01.complete-static-checks.v1",status:checks.every(x=>x.pass)?"PASS_COMPLETE_STATIC_CONTROL_AND_SOURCE_BINDING_UNEXECUTED":"FAIL_STATIC_CONTROL_BINDING",subject:{driver:pinById.driver,workflow:pinById.workflow,outer:pinById.outer,API:pinById.API,contract:pinById.contract,runtime:pinById.runtime},check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,counts:{full_inputs:index.inputs.length,full_input_bytes:index.inputs.reduce((n,x)=>n+x.pin.bytes,0),functions:42,unchanged_whole_functions:35,nested_bodies:7,targets:3,endpoints:13,accepted_records:625,logical_records:104,historical_records:105,runtime_paths:143},execution:"Deterministic V8 metadata/text checks only; no Python, Lean, original recovery or hosted execution.",repeated_finite_census:false,accepted_proof_replay:false,actual_native:null};
})