function reviewRecoveryAdapter(source,api,mapping,boundary,assessment,index,publication,targets,renderer,H,utf8,sha256){
 const checks=[];const ok=(name,c,detail=null)=>{checks.push({name,pass:!!c,detail});if(!c)throw Error("CHECK_FAILED "+name);};
 const eq=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const sp=H.pin(source);ok("whole_adapter_identity",eq(sp,boundary.source));
 const start=source.indexOf("const EXPECTED_RECOVERY_BINDINGS = ")+33,end=source.indexOf(";\n\nfunction recoverFree65SourceBatch");
 const raw=source.slice(source.indexOf("{",source.indexOf("const EXPECTED_RECOVERY_BINDINGS")),end);
 const bindings=JSON.parse(raw);ok("exact_boundary_bindings",JSON.stringify(bindings)===JSON.stringify(boundary.bindings));
 const fixed=[bindings.renderer,bindings.sourceIndex,bindings.publication,...Object.values(bindings.trees)];
 ok("twelve_fixed_inputs",fixed.length===12);ok("fixed_input_bytes",fixed.reduce((n,p)=>n+p.bytes,0)===4575811);
 for(const row of assessment.required_inputs)ok("assessment_input:"+row.pin.git_blob,fixed.some(p=>eq(p,row.pin)));
 ok("fixed_descriptor",eq(bindings.targetIndex,assessment.fixed_outputs));
 ok("whole_renderer_identity",eq(H.pin(renderer),bindings.renderer));
 const b=utf8(source);
 ok("complete_own_count",api.own_complete.length===23);
 const fnNames=[...source.matchAll(/^\s*function (\w+)\(/gm)].map(m=>m[1]);
 const methods=["Module.constructor","Module.decl","Module.finish"];
 ok("all_declared_functions_and_methods",JSON.stringify([...fnNames,...methods].sort())===JSON.stringify(api.own_complete.map(x=>x.name).sort()));
 for(const r of api.own_complete){
   const full=utf8(r.full),slice=b.slice(r.start_byte,r.end_byte);
   ok("complete_source_span:"+r.name,full.length===slice.length&&full.every((x,i)=>x===slice[i]));
   ok("type_separator_body:"+r.name,r.full===r.type+r.separator+r.body);
   for(const f of ["full","type","body"])ok("complete_"+f+"_identity:"+r.name,eq(H.pin(r[f]),r[f+"_pin"]));
   ok("declaration_start:"+r.name,r.name.startsWith("Module.")?r.full.trimStart().startsWith(r.name.split(".")[1]+"("):r.full.trimStart().startsWith("function "+r.name+"("));
 }
 const rb=utf8(renderer);ok("eight_original_components",mapping.full_original_components.length===8);
 for(const r of mapping.full_original_components){const full=utf8(r.full),slice=rb.slice(r.start_byte,r.end_byte);ok("renderer_component_span:"+r.name,full.length===slice.length&&full.every((x,i)=>x===slice[i]));ok("renderer_component_identity:"+r.name,eq(H.pin(r.full),r.pin));}
 ok("original_source_count",index.files.length===1067&&index.modules===1067);
 ok("prior_count",publication.source_readbacks.length===758&&publication.source_files_full_readback===758);
 const all=new Map(index.files.map(r=>[r.path,r])),prior=new Map(publication.source_readbacks.map(r=>[r.path,r]));
 ok("unique1067",all.size===1067);ok("unique758",prior.size===758);
 for(const [path,r] of prior)ok("prior_immutable:"+path,all.has(path)&&eq(r,all.get(path)));
 const missing=index.files.filter(r=>!prior.has(r.path));
 ok("exact309_complement_order",JSON.stringify(missing.map(r=>r.path))===JSON.stringify(targets.targets.map(r=>r.path)));
 ok("exact309_total",missing.length===309&&missing.reduce((n,r)=>n+r.bytes,0)===2445129);
 const categories={groups:0,steps:0,finite:0};
 for(const r of targets.targets){
   const original=all.get(r.path);ok("target_original_identity:"+r.path,!!original&&eq(r.pin,original)&&!prior.has(r.path));
   ok("target_all_original_metadata:"+r.path,r.module===original.module&&r.phase===original.phase&&r.category===original.category&&r.declarations===original.declarations&&r.prints===original.axiom_commands.length);
   const name=r.module.split(".").at(-1);
   if(/^Terminal22Selected16Free65Group(5[6-9]|6[0-4])_\d{3}$/.test(name)){categories.groups++;ok("late_missing_group_scope:"+name,r.phase>56||name.endsWith("56_092"));}
   else if(/^Terminal22Selected16Free65Step(5[6-9]|6[0-4])$/.test(name))categories.steps++;
   else {ok("single_finite_aggregate_name",name==="Terminal22Selected16Free65Finite");categories.finite++;}
 }
 ok("exact_output_categories",categories.groups===299&&categories.steps===9&&categories.finite===1);
 const required=[
   'const MAX_BATCH = 16;','const MAX_BATCH_BYTES = 262144;','const MAX_INPUT_BYTES = 8388608;',
   'const MAX_SINGLE_INPUT_BYTES = 1048576;','const MAX_SOURCE_BYTES = 4194304;','const MAX_BATCH_MS = 15000;',
   'row.status === "REMOTE_FULL_READBACK" && exactPin(row.pin, target.get(row.path).pin)',
   'target.has(path) && !prior.has(path) && !already.has(path)',
   'assert(exactPin(actual,wanted), "exact recovered source bytes " + wanted.path);',
   'assert(m.declarations === wanted.declarations, "retained declaration count " + wanted.path);',
   'JSON.stringify(m.imports) === JSON.stringify(wanted.imports)',
   'JSON.stringify(m.prints) === JSON.stringify(wanted.axiom_commands)',
   'source_status:"NOT_INVOKED"', 'old_generator_main_calls:0', 'Lean_or_kernel_calls:0',
   'network_or_filesystem_calls:0', 'assert(depth <= 32, "bounded literal tree depth");',
   'assert(p === literal.length && rows.length === counts[s], "complete retained literal tree");',
   'assert(rows.every((q,i) => i === 0 || lexLess(rows[i-1],q)), "original strict literal order");'
 ];
 required.forEach((t,i)=>ok("concrete_source_control:"+i,source.includes(t)));
 ok("no_external_execution_calls",!/(?:^|[^.\w])(?:fetch|require|eval|Function|exec|spawn|subprocess)\s*\(/.test(source)&&!/\b(?:tools|process|fs|window|globalThis)\s*[.[]/.test(source));
 ok("renderer_authenticated_not_evaluated",(source.match(/inputs\.renderer/g)||[]).length===1);
 ok("no_generator_main_call",!/\bmain\s*\(/.test(source));
 ok("gate_before_output_return",source.indexOf('assert(exactPin(actual,wanted)')<source.indexOf('outputs.push('));
 ok("only_top_level_binding_then_function",source.slice(0,source.indexOf("function recoverFree65SourceBatch")).startsWith('"use strict";\nconst EXPECTED_RECOVERY_BINDINGS = ')&&source.trimEnd().endsWith("}"));
 ok("source_qualification_not_native",boundary.qualifications.source_status==="NOT_INVOKED");
 ok("helper_full_identity",eq(H.pin(api.external.integrity_helper.full),boundary.hash_helper));
 ok("helper_sha256_crosscheck",sha256(utf8(source))===sp.sha256);
 return {schema:"p196-free65-byte-recovery-root-comparison-v1",status:"SOURCE_CONTROL_AND_FIXED_TARGET_REVIEW_PASS_RECOVERY_NOT_INVOKED",checks,categories,source:sp,source_inputs:fixed,target_descriptor:bindings.targetIndex,target_summary:{count:309,bytes:2445129,excluded_old_sources:758,excluded_metadata_artifacts:59},actions:{adapter_invocations:0,renderer_invocations:0,classification:0,extraction:0,Lean:0,host_probes:0}};
}
