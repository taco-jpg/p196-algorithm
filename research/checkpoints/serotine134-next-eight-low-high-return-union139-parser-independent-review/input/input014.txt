"use strict";
function canon(v){return Array.isArray(v)?"["+v.map(canon).join(",")+"]":v&&typeof v==="object"?"{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canon(v[k])).join(",")+"}":JSON.stringify(v);}
function run(I,H){
 const checks=[],ck=(label,value)=>checks.push({label,pass:!!value}),eq=(a,b)=>canon(a)===canon(b),F=I.files,R=I.refs,C=I.cfg,j=p=>JSON.parse(F[p]),r=p=>R[p].text;
 const old=r("baseline/native_transcript_parser.cjs"),now=F["native_transcript_parser.cjs"],delta=j("PROGRAM_DELTA.json"),s=j("STATIC_INPUTS.json"),bs=JSON.parse(r("baseline/STATIC_INPUTS.json")),a=j("API_BINDINGS.json"),contract=j("PARSER_CONTRACT.json"),authority=j("SOURCE_AUTHORITY.json"),inventory=JSON.parse(r("runtime/FULL_TYPE_INVENTORY.json")),scope=JSON.parse(r("runtime/scope.json")),union=JSON.parse(r("runtime/PROVIDER_UNION139.json"));
 for(const [id,ref]of Object.entries(R))ck("whole reference "+id,eq(H(ref.text),ref.pin));
 ck("literal25151 generic bytes",now.slice(0,25151)===old.slice(0,25151)&&eq(H(now.slice(0,25151)),delta.generic_pin));
 ck("ten complete source frames",delta.source_frames.length===10);
 let forward=old;
 for(const f of delta.source_frames){const positions=[];for(let p=0;(p=forward.indexOf(f.before,p))>=0;p+=f.before.length)positions.push(p);ck("exact frame positions "+f.label,eq(positions,f.positions)&&positions.length===f.count);forward=forward.split(f.before).join(f.after);}
 ck("whole source forward",forward===now);
 let inverse=now;
 for(const f of [...delta.source_frames].reverse()){const positions=f.positions.map((p,i)=>p+i*(f.after.length-f.before.length));for(const p of [...positions].reverse()){ck("inverse after-window "+f.label+"@"+p,inverse.slice(p,p+f.after.length)===f.after);inverse=inverse.slice(0,p)+f.before+inverse.slice(p+f.after.length);}}
 ck("whole source inverse",inverse===old);
 ck("source pins",eq(H(old),{bytes:delta.baseline.bytes,sha256:delta.baseline.sha256,git_blob:delta.baseline.git_blob})&&eq(H(now),{bytes:delta.current.bytes,sha256:delta.current.sha256,git_blob:delta.current.git_blob}));
 ck("twenty source occurrences",delta.source_frames.reduce((n,f)=>n+f.count,0)===20);
 ck("eleven static properties",delta.static.properties.length===11);
 const sf=JSON.parse(r("baseline/STATIC_INPUTS.json")),si=JSON.parse(F["STATIC_INPUTS.json"]);
 for(const p of delta.static.properties){ck("complete before property "+p.property,eq(sf[p.property],p.before));sf[p.property]=p.after;ck("complete after property "+p.property,eq(si[p.property],p.after));si[p.property]=p.before;}
 ck("whole static forward",eq(sf,s));ck("whole static inverse",eq(si,bs));
 ck("raw static before pin",eq(H(r("baseline/STATIC_INPUTS.json")),{bytes:delta.static.before.bytes,sha256:delta.static.before.sha256,git_blob:delta.static.before.git_blob}));
 ck("raw static after pin",eq(H(F["STATIC_INPUTS.json"]),{bytes:delta.static.after.bytes,sha256:delta.static.after.sha256,git_blob:delta.static.after.git_blob}));
 ck("current exact scope",eq(s.fixed_counts,{modules:8,endpoints:19,native_stages:24,retained_providers:139,prospective_modules:147}));
 ck("current runtime identities",s.source_core===C.runtime_core&&s.source_prefix===C.runtime_prefix&&a.native_core===C.runtime_core&&a.native_binding===C.runtime_binding&&contract.runtime_core===C.runtime_core&&contract.runtime_binding===C.runtime_binding);
 ck("literal complete runtime scope",eq(s.scope_template,scope));
 ck("complete controller pin",eq(s.controller_pin,H(r("runtime/prepare_next_history_gate.py"))));
 ck("complete union pin",eq(s.provider_union_pin,H(r("runtime/PROVIDER_UNION139.json"))));
 const manifested=JSON.parse(r("runtime/CORE_MANIFEST.json")).files;
 ck("manifested current parser inputs",eq(manifested["prepare_next_history_gate.py"],s.controller_pin)&&eq(manifested["scope.json"],H(r("runtime/scope.json")))&&eq(manifested["FULL_TYPE_INVENTORY.json"],H(r("runtime/FULL_TYPE_INVENTORY.json")))&&eq(manifested["PROVIDER_UNION139.json"],s.provider_union_pin));
 ck("complete full inventory",F["FULL_TYPE_INVENTORY.json"]===r("runtime/FULL_TYPE_INVENTORY.json")&&eq(s.fullTypes,inventory)&&eq(a.full_type_inventory,inventory));
 ck("exact8 targets",scope.targets.length===8&&inventory.modules.length===8&&authority.targets.length===8);
 ck("exact19 endpoints",scope.targets.reduce((n,t)=>n+t.endpoints.length,0)===19&&inventory.modules.reduce((n,t)=>n+t.endpoints.length,0)===19);
 for(let i=0;i<scope.targets.length;i++){const t=scope.targets[i],v=inventory.modules[i];ck("topological target "+i,t.module===v.module&&authority.targets[i].module===t.module);ck("endpoint order "+t.module,eq(t.endpoints,v.endpoints));ck("source authority "+t.module,eq(t,authority.targets[i]));for(const e of t.endpoints){ck("full public/audit type "+e,typeof v.full_public_types[e]==="string"&&v.full_public_types[e]===v.full_expanded_types[e]);ck("raw source/audit type "+e,typeof v.raw_public_types[e]==="string"&&v.raw_public_types[e]===v.raw_expanded_types[e]);ck("raw/full trim "+e,v.raw_public_types[e].trim()===v.full_public_types[e]);ck("complete caller vector "+e,eq(v.argument_order[e],t.argument_order[e])&&v.argument_order[e].length===v.explicit_argument_counts[e]&&v.explicit_argument_counts[e]===t.explicit_argument_counts[e]);}}
 ck("139 retained object pins",Object.keys(s.expectedOldObjects).length===139&&union.providers.length===139);
 for(const p of union.providers)ck("complete retained object "+p.module,eq(s.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256}));
 for(const [module,pin]of Object.entries(bs.expectedOldObjects))ck("literal old138 object "+module,eq(s.expectedOldObjects[module],pin));
 const last=union.providers.at(-1);
 ck("Task33 exact extra provider",last.module==="P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"&&last.object.bytes===1840280&&last.object.sha256==="f58a871860e2836cb7a7666963fb1e87c2de64f8d743c1afbc63436b35f94909");
 ck("Task33 complete descriptor",eq(authority.task33_descriptor,{...R["task33/descriptor"].origin,...R["task33/descriptor"].pin}));
 ck("Task33 import-only context",authority.task33_original_context_pair_count===124&&authority.task33_selected_import_only===true&&last.accepted_proof_replay_allowed===false);
 ck("separate NEXT2 excluded",authority.separate_next2_modules.length===2&&authority.separate_next2_modules.every(p=>!p.selected_or_imported&&!p.proof_rebuild_allowed&&!s.expectedOldObjects[p.module]&&!scope.targets.some(t=>t.module===p.module)));
 const wf=r("runtime/research-serotine95-next-history.yml.txt");
 ck("workflow title",wf.startsWith("name: "+s.expected_workflow_name+"\n"));
 for(const [role,name]of Object.entries(s.expected_step_names))ck("workflow step "+role,wf.includes("- name: "+name+"\n"));
 for(const k of ["expectedCheckerSha256","native_stage_pin","expected_workflow_path","expected_job_name","freeze_fields","transport_member","parser_limits"])ck("literal invariant "+k,eq(s[k],bs[k]));
 ck("current wrapper fixed core",now.includes('fixed.source_core === "'+C.runtime_core+'"'));
 ck("current wrapper full counts",now.includes("{modules:8,endpoints:19,native_stages:24,retained_providers:139,prospective_modules:147}"));
 ck("current success24 stages",now.includes("base.verified_accepted_modules.length === 8 && base.native_stage_count === 24"));
 ck("current successful8 admissions",now.includes("all_selected_modules_admitted:valid && accepted.length === 8"));
 ck("current retained139",now.includes("retained_provider_count:139, provider_retention_performed:false"));
 ck("exact exported function",a.exported_function==="verifyNextEightLowHighReturnNativeTranscript"&&now.includes("function "+a.exported_function+"(input, staticText, U)")&&now.includes("module.exports = {\n  "+a.exported_function+","));
 ck("embedded complete static pin",now.includes("const NEXT_EIGHT_LOW_HIGH_RETURN_STATIC_PIN = "+JSON.stringify(H(F["STATIC_INPUTS.json"]))+";"));
 ck("complete API parser/static pins",eq(a.parser_pin,H(now))&&eq(a.complete_static_pin,H(F["STATIC_INPUTS.json"]))&&eq(a.generic_pin,H(now.slice(0,25151))));
 ck("contract API pins",eq(contract.current_parser_pin,a.parser_pin)&&eq(contract.current_static_pin,a.complete_static_pin));
 ck("contract current8 scope",eq(contract.scope,s.fixed_counts)&&eq(a.scope,s.fixed_counts));
 const template=j("ORIGINAL_INPUT_TEMPLATE.json");
 ck("future template exact field set",eq(Object.keys(template).sort(),["schema","log","terminalPin","terminalOrigin","terminalCommit","identity","originalMetadata","scope"].sort()));
 ck("future identity unbound",template.log===null&&template.terminalPin===null&&template.terminalOrigin===null&&template.terminalCommit===null&&template.originalMetadata===null&&template.scope===null&&Object.values(template.identity).every(v=>v===null)&&a.actual_future_identity===null&&contract.actual_future_identity===null);
 ck("input schema",template.schema===contract.input_schema&&now.includes('input.schema !== "'+template.schema+'"'));
 ck("terminalPin exact pair",eq(contract.input_fields.terminalPin.exact_keys,["bytes","sha256"])&&contract.input_fields.terminalPin.git_blob_permitted===false);
 ck("global fail closed",now.includes("const accepted = valid ?")&&now.includes("const verifiedNames = valid ?")&&contract.expected_guards.global_fail_closed===true);
 ck("ordered prefix and same-object guards",contract.expected_guards.ordered_prefix_partial_acceptance===true&&contract.expected_guards.same_module_source_object_across_compile_replay_audit===true&&contract.expected_guards.failed_sorryAx_diagnostic_only===true);
 ck("one-shot external authority",contract.one_shot_authority.includes("Root")&&now.includes("Root owns the external original-acquisition/parser latch"));
 ck("previous parser closed",contract.prior_original_closed.run_id===52415921890&&contract.prior_original_closed.job_id===162139352668&&contract.prior_original_closed.original===1&&contract.prior_original_closed.wrapper===1&&contract.prior_original_closed.generic===1&&contract.prior_original_closed.status==="CLOSED_SPENT");
 ck("actual author attribution",contract.parser_author==="Native117 /root/native117_retry"&&contract.runtime_author==="Native117 /root/native117_retry"&&contract.baseline.source_author==="Native117 /root/native117_retry");
 ck("literal ancestor attribution correction",F["PROVENANCE_CORRECTION.json"]===r("baseline/PROVENANCE_CORRECTION.json")&&contract.baseline.ancestor_attribution_correction.actual_author==="Serotine95 /root");
 const authored=j("AUTHOR_SCOPE.json");
 ck("distinct reviewer required",contract.required_distinct_current_parser_review===true&&contract.excluded_current_reviewer===contract.parser_author&&authored.independent_self_approval===false);
 for(const k of ["actual_parser_invocations","synthetic_parser_invocations","original_requests","archive_requests","opaque_body_reads","native_processes","ref_mutations"])ck("zero operation "+k,authored[k]===0);
 let syntax=true;try{new Function("module","exports",now);}catch(e){syntax=false;}ck("CJS syntax only; no candidate execution",syntax);
 const failures=checks.filter(x=>!x.pass);return{schema:"p196-fixed-eight-low-high-parser-source-checks-v1",checks_passed:checks.length-failures.length,checks_failed:failures.length,failures,checks,parser_invocations:0,synthetic_parser_invocations:0};
}
module.exports={run,canon};
