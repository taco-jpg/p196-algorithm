"use strict";
function verify(T,E,V,H) {
 const checks=[],ck=(name,ok)=>checks.push({name,pass:!!ok}),J=k=>JSON.parse(T[k]);
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 for(const e of E)ck("complete immutable reference:"+e.key,["bytes","sha256","git_blob"].every(k=>H(T[e.key])[k]===e[k]));
 const b=J("actual_binding"),c=J("bound_contract"),api=J("bound_api"),delta=J("PARSER_DELTA.json"),s=J("STATIC_INPUTS.json"),oldS=J("baseline_static"),genuine=J("baseline_genuine"),a=J("parser_author_receipt"),nativeB=J("native:bound:binding/ACTUAL_SOURCE_BINDING.json");
 ck("actual current source959f",V.source.sha===b.source_commit&&b.source_commit==="959f2e467c6938b31d05bf957f27d35f5bde15d4");
 ck("actual source tree and sole parent",V.source.tree.sha===b.source_tree&&eq(V.source.parents.map(x=>x.sha),[b.source_parent])&&b.source_parent==="5dfb1ce821730d17a3a64456fad3a21140a798e1");
 ck("actual current binding944b",V.binding.sha==="944bfbe9d70d52abce1d3e2683a0e9552df95189"&&eq(V.binding.parents.map(x=>x.sha),[b.source_commit]));
 ck("actual source subtree",V.source_path.leaf.sha===b.source_subtree&&V.source_tree.sha===b.source_subtree&&!V.source_tree.truncated);
 ck("exact nine source files",V.source_tree.tree.length===9&&Object.keys(b.files).length===9);
 for(const [name,pin] of Object.entries(b.files)) {
  const leaf=V.source_tree.tree.find(x=>x.path===name);
  ck("actual source file:"+name,leaf&&leaf.type==="blob"&&leaf.sha===pin.git_blob&&eq(H(T[name]),{bytes:pin.bytes,sha256:pin.sha256,git_blob:pin.git_blob}));
 }
 ck("actual author final",V.author_final.sha==="9e6e159b3e9c2997ff25790697f8fd0eb33d4153"&&eq(V.author_final.parents.map(x=>x.sha),["8c2b747b2b22e78016122767aea8a129044fdb92"]));
 for(const name of ["native_transcript_parser.cjs","STATIC_INPUTS.json","ACTUAL_INPUT_TEMPLATE.json","PARSER_DELTA.json","run_parser.mjs","hash_runtime.cjs"])ck("author preserved executable:"+name,V.author_tree.tree.find(x=>x.path===name)?.sha===b.files[name].git_blob);
 const oldParser=T.baseline_parser,p=T["native_transcript_parser.cjs"];
 let made=oldParser,total=0;
 ck("eight exact frames",delta.parser_frames.length===8);
 for(const f of delta.parser_frames){const count=made.split(f.old).length-1;ck("exact frame:"+f.label,count===f.occurrences&&f.old!==f.new&&f.occurrences>0);made=made.split(f.old).join(f.new);total+=count;}
 ck("complete forward executable equality",made===p&&total===18);
 let reverse=p;
 for(const f of [...delta.parser_frames].reverse()){ck("reverse frame:"+f.label,reverse.split(f.new).length-1===f.occurrences);reverse=reverse.split(f.new).join(f.old);}
 ck("complete reverse executable equality",reverse===oldParser);
 ck("literal generic25151",p.slice(0,25151)===oldParser.slice(0,25151)&&eq(H(p.slice(0,25151)),c.generic_prefix_pin));
 ck("literal complete prewrapper25153",p.slice(0,25153)===oldParser.slice(0,25153));
 ck("exact current parser pin",eq(H(p),c.parser_pin)&&eq(H(p),delta.current_parser_pin)&&eq(H(p),api.source_pin));
 ck("compiled static pin",p.includes("const NEXT_THREE_UPPER_FOURTH_STATIC_PIN = "+JSON.stringify(H(T["STATIC_INPUTS.json"]))+";"));
 ck("exact current static pin",eq(H(T["STATIC_INPUTS.json"]),c.static_packet_pin)&&eq(H(T["STATIC_INPUTS.json"]),api.static_pin)&&eq(H(T["STATIC_INPUTS.json"]),delta.new_static_pin));
 ck("baseline pinned by completed genuine",genuine.reviewed_commit===c.baseline_parser.commit&&eq(H(oldParser),{bytes:genuine.source.bytes,sha256:genuine.source.sha256,git_blob:genuine.source.git_blob})&&genuine.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&genuine.independent===true);
 ck("baseline static pin",eq(H(T.baseline_static),delta.old_static_pin)&&eq(H(T.baseline_static),{bytes:genuine.static_packet.bytes,sha256:genuine.static_packet.sha256,git_blob:genuine.static_packet.git_blob}));
 const rebuilt=JSON.parse(JSON.stringify(oldS)),keys=new Set();
 ck("eleven complete static property frames",delta.complete_static_property_frames.length===11);
 for(const f of delta.complete_static_property_frames){ck("complete static property:"+f.key,!keys.has(f.key)&&eq(oldS[f.key],f.old)&&eq(s[f.key],f.new));keys.add(f.key);rebuilt[f.key]=f.new;}
 ck("entire static packet accounted",eq(rebuilt,s)&&JSON.stringify(rebuilt,null,2)+"\n"===T["STATIC_INPUTS.json"]);
 let runner=T.baseline_runner;
 for(const f of delta.runner_frames){ck("application runner exact frame",runner.split(f.old).length-1===f.occurrences);runner=runner.split(f.old).join(f.new);}
 ck("complete application runner",runner===T["run_parser.mjs"]&&runner.includes('flag:"wx"'));
 ck("complete evidence hash runtime",eq(H(T["hash_runtime.cjs"]),c.hash_runtime_pin));
 const counts={modules:3,endpoints:9,native_stages:9,retained_providers:129,prospective_modules:132};
 for(const [name,v]of Object.entries({contract:c.fixed_counts,binding:b.fixed_counts,api:api.fixed_counts,static:s.fixed_counts,delta:delta.current_counts}))ck("fixed counts:"+name,eq(v,counts));
 ck("exact native runtime identity",s.source_core===V.native_source.sha&&s.source_core===nativeB.source_commit&&s.source_core===c.current_native_source&&s.source_core==="680ec6f12f32fdbf8a7ec686bd2576424bb1bc8f");
 ck("exact runtime source binding",b.runtime_source===s.source_core&&b.runtime_binding===c.current_native_binding&&b.runtime_binding==="5dfb1ce821730d17a3a64456fad3a21140a798e1");
 ck("actual controller pin",eq(H(T["native:prepare_next_history_gate.py"]),s.controller_pin)&&s.controller_pin.git_blob===nativeB.roles.controller.git_blob);
 ck("exact native scope template",eq(s.scope_template,J("native:scope.json")));
 ck("exact five freeze fields",eq(s.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(s.freeze_fields,c.current_approval?.freeze_fields||api.freeze_fields));
 ck("scope not activated",s.scope_template.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>s.scope_template[k]===null));
 const types=J("native:FULL_TYPE_INVENTORY.json");
 ck("entire native inventory literal",eq(s.fullTypes,types)&&eq(api.full_type_inventory,types)&&eq(b.complete_type_inventory,types));
 ck("nine endpoints and three targets",types.new_module_count===3&&types.new_endpoint_count===9&&types.modules.length===3&&s.scope_template.targets.length===3);
 for(let i=0;i<3;i++){
  const m=types.modules[i],t=s.scope_template.targets[i],n=[3,5,1][i];
  ck("module exact order:"+i,m.module===t.module&&m.endpoints.length===n&&t.endpoints.length===n);
  ck("endpoint inventory:"+m.module,eq(m.endpoints,t.endpoints));
  ck("complete caller order:"+m.module,eq(m.argument_order,t.argument_order)&&eq(m.explicit_argument_counts,t.explicit_argument_counts));
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"]){
   ck("complete map keys:"+m.module+":"+field,eq(Object.keys(m[field]).sort(),[...m.endpoints].sort()));
   for(const e of m.endpoints)ck("nonempty full type:"+field+":"+e,typeof m[field][e]==="string"&&m[field][e].length>0);
  }
  for(const e of m.endpoints)ck("explicit caller cardinality:"+e,m.argument_order[e].length===m.explicit_argument_counts[e]);
 }
 const union=J("native:PROVIDER_UNION129.json");
 ck("actual union pin",eq(H(T["native:PROVIDER_UNION129.json"]),s.provider_union_pin)&&s.provider_union_pin.git_blob===nativeB.roles.complete_provider_union.git_blob);
 ck("exact129 objects",union.providers.length===129&&Object.keys(s.expectedOldObjects).length===129&&eq(Object.keys(s.expectedOldObjects).sort(),union.providers.map(x=>x.module).sort()));
 for(const row of union.providers)ck("accepted object pin:"+row.module,eq(s.expectedOldObjects[row.module],{bytes:row.object.bytes,sha256:row.object.sha256}));
 ck("all126 inherited object pins literal",Object.keys(oldS.expectedOldObjects).length===126&&Object.entries(oldS.expectedOldObjects).every(([k,v])=>eq(s.expectedOldObjects[k],v)));
 ck("literal strict native stage",eq(H(T["native:strict_stage"]),s.native_stage_pin)&&eq(s.native_stage_pin,oldS.native_stage_pin)&&s.native_stage_pin.bytes===5290);
 ck("official checker unchanged",s.expectedCheckerSha256===oldS.expectedCheckerSha256&&s.expectedCheckerSha256===genuine.official_checker_sha256);
 const workflow=T["native:research-serotine95-next-history.yml.txt"];
 ck("current exact workflow name",workflow.startsWith("name: "+s.expected_workflow_name+"\n"));
 ck("current workflow path and job",s.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml"&&s.expected_job_name==="standalone"&&workflow.includes("\n  standalone:\n"));
 for(const [key,name]of Object.entries(s.expected_step_names))ck("exact current step:"+key,workflow.split("      - name: "+name+"\n").length-1===1);
 ck("complete parser limits retained",eq(s.parser_limits,oldS.parser_limits)&&s.parser_limits.max_log_bytes===33554432&&s.parser_limits.max_marker_bytes===1048576);
 const template=J("ACTUAL_INPUT_TEMPLATE.json");const nulls=x=>x===null||x&&typeof x==="object"&&Object.values(x).every(nulls);
 ck("all future actual identities null",Object.entries(template).filter(([k])=>k!=="schema").every(([,v])=>nulls(v))&&eq(template,api.complete_input_template));
 ck("terminal pin has only two fields",eq(Object.keys(template.terminalPin).sort(),["bytes","sha256"]));
 ck("terminal origin complete",eq(Object.keys(template.terminalOrigin).sort(),["bytes","commit","git_blob","path","sha256","tree"]));
 ck("fresh input result static schemas",template.schema===api.input_schema&&s.schema===api.static_schema&&p.includes(api.input_schema)&&p.includes(api.result_schema));
 ck("fresh export and caller",eq(api.exports,["verifyNextThreeUpperFourthNativeTranscript","NEXT_THREE_UPPER_FOURTH_STATIC_PIN","NEXT_THREE_UPPER_FOURTH_BASELINE_PIN"])&&p.includes("function verifyNextThreeUpperFourthNativeTranscript(input, staticText, U)")&&T["run_parser.mjs"].includes("verifyNextThreeUpperFourthNativeTranscript(input,decode"));
 for(const [name,old,bound]of [["contract",J("PARSER_CONTRACT.json"),c],["api",J("API_BINDINGS.json"),api]]){
  const copy=JSON.parse(JSON.stringify(old));
  if(name==="contract"){copy.current_parser_source_commit=b.source_commit;copy.current_parser_binding_pending=false;}else{copy.source_commit=b.source_commit;copy.source_binding_pending=false;}
  ck("only actual identity bound:"+name,eq(copy,bound));
 }
 ck("distinct current source author",c.author_agent==="/root/v1_minimal_review"&&c.author_agent!=="/root");
 ck("current Root runtime control source only",J("root_runtime_control").reviewed_commit===s.source_core&&J("root_runtime_control").status==="CONTROL_SOURCE_PASS_NATIVE_PENDING"&&J("root_runtime_control").native_acceptance===false);
 ck("author separately source qualified",a.source_commit===b.source_commit&&a.runtime_source===s.source_core&&a.returned_source_check.failed===0&&a.current_parser_invocations===0&&a.current_synthetic_parser_invocations===0&&a.independent_approval===false);
 ck("one-shot remains external Root",c.one_shot_owner==="Root"&&c.current_actual_original_invocations===0&&c.current_synthetic_parser_invocations===0&&c.acceptance_claimed===false&&c.activation_ready===false&&b.original_owner==="Root");
 return {schema:"p196-root95-upper-fourth-parser-current-source-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,reference_count:E.length,reference_bytes:E.reduce((n,e)=>n+e.bytes,0),parser_evaluations:0,old_suites_reexecuted:0,author_checks_reexecuted:0,original_requests:0,native_acceptance:false};
}
module.exports={verify};
