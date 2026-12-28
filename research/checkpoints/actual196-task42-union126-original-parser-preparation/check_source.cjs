"use strict";
function checkTask42ParserSource(files,texts,H) {
 const out=[],C=(name,pass)=>out.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pretty=x=>JSON.stringify(x,null,2)+"\n";
 const refs=JSON.parse(files["INPUT_REFERENCES.json"]),a=JSON.parse(files["PARSER_ADAPTATION.json"]),f=JSON.parse(files["STATIC_INPUTS.json"]),old=JSON.parse(texts.baseline_static),c=JSON.parse(files["PARSER_CONTRACT.json"]);
 for(const r of refs.references)C("complete reference "+r.id,typeof texts[r.id]==="string"&&eq(H(texts[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 C("eleven references",refs.references.length===11&&refs.complete_reference_count===11);
 C("complete reference bytes",refs.complete_reference_bytes===refs.references.reduce((n,r)=>n+r.bytes,0));
 const p=files["native_transcript_parser.cjs"],base=texts.baseline_parser;
 C("literal generic25151",p.slice(0,25151)===base.slice(0,25151)&&eq(H(p.slice(0,25151)),a.generic_prefix_pin)&&a.generic_prefix_pin.git_blob==="30c6a501955854458c77529902222c84b7fa877c");
 C("fourteen declared frames",a.parser_frames.length===14);
 let forward=base,inverse=p;
 for(const r of a.parser_frames){C("forward multiplicity "+r.id,forward.split(r.before).length-1===r.count);forward=forward.split(r.before).join(r.after);}
 for(const r of [...a.parser_frames].reverse()){C("inverse multiplicity "+r.id,inverse.split(r.after).length-1===r.count);inverse=inverse.split(r.after).join(r.before);}
 C("complete forward parser",forward===p);C("complete inverse parser",inverse===base);
 C("current static pin compiled",p.includes("const TASK42_STATIC_PIN = "+JSON.stringify(H(files["STATIC_INPUTS.json"]))+";"));
 C("current source compiled",p.includes('fixed.source_core === "d06c3647d214c0af59e5f964caf565d65fc5d440"'));
 C("exact static-field delta",eq(a.static_fields.map(x=>x.field),["schema","source_core","source_prefix","controller_pin","scope_template","fullTypes","provider_union_pin","expectedOldObjects","fixed_counts","expected_step_names","expected_workflow_name"]));
 const sf=JSON.parse(texts.baseline_static),si=JSON.parse(files["STATIC_INPUTS.json"]);
 for(const r of a.static_fields){C("static before "+r.field,eq(old[r.field],r.before));C("static after "+r.field,eq(f[r.field],r.after));sf[r.field]=r.after;si[r.field]=r.before;}
 C("complete forward static",pretty(sf)===files["STATIC_INPUTS.json"]);C("complete inverse static",pretty(si)===texts.baseline_static);
 C("fixed counts",eq(f.fixed_counts,{modules:1,endpoints:8,native_stages:3,retained_providers:126,prospective_modules:127}));
 C("actual source",f.source_core==="d06c3647d214c0af59e5f964caf565d65fc5d440"&&c.current_native_source===f.source_core);
 C("controller pin",eq(f.controller_pin,H(texts.runtime_controller)));
 C("complete scope",eq(f.scope_template,JSON.parse(texts.runtime_scope)));
 C("complete types",eq(f.fullTypes,JSON.parse(texts.runtime_types))&&f.fullTypes.new_module_count===1&&f.fullTypes.new_endpoint_count===8);
 C("same Task42 full type maps",eq(f.fullTypes.modules,[old.fullTypes.modules[2]]));
 C("complete126 union pin",eq(f.provider_union_pin,H(texts.runtime_union126)));
 const u=JSON.parse(texts.runtime_union126),objects=Object.fromEntries(u.providers.map(x=>[x.module,{bytes:x.object.bytes,sha256:x.object.sha256}]));
 C("exact126 object map",u.providers.length===126&&Object.keys(objects).length===126&&eq(objects,f.expectedOldObjects));
 C("literal old124 map",Object.keys(old.expectedOldObjects).length===124&&Object.entries(old.expectedOldObjects).every(([m,pin])=>eq(objects[m],pin)));
 const received=JSON.parse(texts.received_descriptor),names=received.module_order;
 C("two accepted additions",eq(Object.keys(objects).filter(m=>!(m in old.expectedOldObjects)),names)&&names.length===2);
 for(const m of names){const provider=received.providers[m];C("received object "+m,eq(objects[m],{bytes:provider.object.bytes,sha256:provider.object.sha256}));}
 const s=f.scope_template,t=s.targets[0],tm=f.fullTypes.modules[0];
 C("single Task42 target",s.targets.length===1&&t.module==="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier");
 C("scope exact1/8/3/126",s.new_module_count===1&&s.new_endpoint_count===8&&s.new_native_stages===3&&s.old_module_count===126);
 C("complete eight endpoints",eq(t.endpoints,tm.endpoints)&&t.endpoints.length===8&&t.explicit_imported_types===8);
 C("measured repaired source",t.source_origin_commit==="e239adf758721315335a28fc16ca5633f7fb4cae"&&t.source_bytes===52383&&t.source_sha256==="43448915e80069f1958a12a8eb48b88c81cd97b6d385e4da1e8e14e1f06a60b4"&&t.source_git_blob==="a8548e7c2505c481e821704c88ef6a101b43795b");
 C("original audit",t.audit_origin_commit==="8a73f6b359e2b9a9bafbb5b10a0da51932f4a37f"&&t.audit_bytes===8711&&t.audit_git_blob==="253288e7a594be4dd34fd1dcdebd87744ef1b3ca");
 C("current genuine source",t.original_source_review.commit==="9d0cb3fa4e2a7513a1a464c35cf81bd989248921"&&t.original_source_review.git_blob==="92c6bcef48c120a63fd86b7f7701e235e4685f25"&&t.source_review_final==="9835574983b96b07e804b12c3f5da31737bce111");
 C("all direct dependencies retained",t.imports.every(m=>m==="Std"||m in objects));
 C("accepted Task19 and Task26 not new",names.every(m=>s.targets.every(t=>t.module!==m)));
 C("separate Task33 unselected",s.task33_selected_or_imported===false&&!objects["P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"]);
 const src=texts.runtime_controller,start=src.indexOf("    def stage("),end=src.indexOf("    def execute(self):",start);
 C("literal strict5290 stage",start>=0&&end>start&&eq(H(src.slice(start,end)),f.native_stage_pin)&&f.native_stage_pin.bytes===5290);
 const wf=texts.runtime_workflow,steps=[...wf.matchAll(/^      - name: (.+)$/gm)].map(x=>x[1]);
 C("actual workflow and four steps",wf.split("\n")[0]==="name: "+f.expected_workflow_name&&eq(steps,Object.values(f.expected_step_names)));
 C("exact five freeze fields",eq(f.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 C("old checker runtime transport bounds literal",["expectedCheckerSha256","native_stage_pin","expected_workflow_path","expected_job_name","freeze_fields","transport_member","parser_limits"].every(k=>eq(f[k],old[k])));
 C("CLI entry name only",files["run_parser.mjs"]===texts.baseline_cli.replaceAll("verifyNextThreeNativeTranscript","verifyTask42NativeTranscript"));
 C("hash runtime literal",files["hash_runtime.cjs"]===texts.hash_runtime);
 const at=JSON.parse(files["ACTUAL_INPUT_TEMPLATE.json"]);
 C("actual input pending",at.log===null&&at.scope===null&&at.terminalPin===null&&Object.values(at.identity).every(v=>v===null)&&Object.values(at.originalMetadata).every(v=>v===null)&&Object.values(at.terminalOrigin).every(v=>v===null)&&at.terminalCommit.sha===null&&at.terminalCommit.tree.sha===null);
 C("current actual input schema",at.schema==="p196-task42-union126-original-input-v1");
 C("contract pins",eq(c.parser_pin,H(p))&&eq(c.static_packet_pin,H(files["STATIC_INPUTS.json"]))&&eq(c.hash_runtime_pin,H(files["hash_runtime.cjs"])));
 C("zero original and synthetic invocations",c.current_actual_original_invocations===0&&c.current_synthetic_parser_invocations===0&&!c.previous_original_logs_read_or_reparsed&&!c.old_synthetic_suites_replayed&&Object.values(c.operations).every(v=>v===0));
 C("source only",c.status==="SOURCE_ONLY_ACTUAL_INPUT_PENDING"&&c.one_shot_owner==="Root"&&!c.activation_ready&&!c.acceptance_claimed);
 return {schema:"p196-task42-parser-source-checks-v1",source_only:true,actual_original_invocations:0,synthetic_parser_invocations:0,checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out};
}
module.exports={checkTask42ParserSource};
