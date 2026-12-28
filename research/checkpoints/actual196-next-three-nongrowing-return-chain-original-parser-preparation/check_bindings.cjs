"use strict";
function checkParserBindings(files,referenceTexts,H){
  const checks=[];const check=(name,pass,detail)=>{const row={name,pass:pass===true};if(!row.pass&&detail!==undefined)row.detail=detail;checks.push(row);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),json=name=>JSON.parse(files[name]),pretty=v=>JSON.stringify(v,null,2)+"\n";
  const manifest=json("INPUT_REFERENCES.json"),adapt=json("PARSER_ADAPTATION.json"),fixed=json("STATIC_INPUTS.json"),contract=json("PARSER_CONTRACT.json"),template=json("ACTUAL_INPUT_TEMPLATE.json");
  check("exact ordinary reference count",manifest.references.length===13&&manifest.complete_reference_count===13);
  check("unique ordinary ids",new Set(manifest.references.map(r=>r.id)).size===13);
  check("complete reference byte total",manifest.complete_reference_bytes===manifest.references.reduce((n,r)=>n+r.bytes,0));
  for(const r of manifest.references)check("whole ordinary reference "+r.id,typeof referenceTexts[r.id]==="string"&&eq(H(referenceTexts[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
  const parser=files["native_transcript_parser.cjs"],baseline=referenceTexts.baseline_parser;
  check("generic parser complete literal prefix",parser.slice(0,25151)===baseline.slice(0,25151)&&eq(H(parser.slice(0,25151)),adapt.generic_prefix_pin));
  check("exact generic pin",adapt.generic_prefix_pin.bytes===25151&&adapt.generic_prefix_pin.git_blob==="30c6a501955854458c77529902222c84b7fa877c");
  function applyFrames(before,frames,inverse,label){
    let text=before;for(const [i,f]of (inverse?[...frames].reverse():frames).entries()){
      const a=inverse?f.after:f.before,b=inverse?f.before:f.after;
      check(label+" frame "+i+" multiplicity",text.split(a).length-1===f.count);
      text=text.split(a).join(b);
    }return text;
  }
  check("ten exact parser frames",adapt.parser_frames.length===10);
  check("complete forward parser",applyFrames(baseline,adapt.parser_frames,false,"parser forward")===parser);
  check("complete inverse parser",applyFrames(parser,adapt.parser_frames,true,"parser inverse")===baseline);
  check("complete fixture forward",applyFrames(referenceTexts.baseline_fixtures,adapt.fixture_frames,false,"fixture forward")===files["synthetic_fixtures.cjs"]);
  check("complete fixture inverse",applyFrames(files["synthetic_fixtures.cjs"],adapt.fixture_frames,true,"fixture inverse")===referenceTexts.baseline_fixtures);
  check("whole CLI frame",applyFrames(referenceTexts.baseline_cli,adapt.cli_frames,false,"CLI")===files["run_parser.mjs"]);
  check("whole synthetic MJS frames",applyFrames(referenceTexts.baseline_reproducer,adapt.reproducer_frames,false,"MJS")===files["reproduce.mjs"]);
  check("hash runtime literal",files["hash_runtime.cjs"]===referenceTexts.baseline_hash);
  check("returned adapter literal",files["run_returned_runner.cjs"]===referenceTexts.baseline_returned_adapter);
  const originalStatic=JSON.parse(referenceTexts.baseline_static),reconstructed=JSON.parse(referenceTexts.baseline_static),inverse=JSON.parse(files["STATIC_INPUTS.json"]);
  check("exact nine static field changes",adapt.static_fields.length===9);
  for(const f of adapt.static_fields){check("static before "+f.field,eq(originalStatic[f.field],f.before));check("static after "+f.field,eq(fixed[f.field],f.after));reconstructed[f.field]=f.after;inverse[f.field]=f.before;}
  check("whole static forward",pretty(reconstructed)===files["STATIC_INPUTS.json"]);
  check("whole static inverse",pretty(inverse)===referenceTexts.baseline_static);
  check("compiled current static pin",parser.includes("const NEXT_THREE_STATIC_PIN = "+JSON.stringify(H(files["STATIC_INPUTS.json"]))+";"));
  check("compiled current source",parser.includes('fixed.source_core === "56a172c37f1c928fb11deefd0ac57b25ae086bcb"'));
  check("exact current source identity",fixed.source_core==="56a172c37f1c928fb11deefd0ac57b25ae086bcb"&&contract.current_native_source===fixed.source_core);
  check("complete controller binding",eq(fixed.controller_pin,H(referenceTexts.runtime_controller)));
  check("complete scope binding",eq(fixed.scope_template,JSON.parse(referenceTexts.runtime_scope)));
  check("complete full type binding",eq(fixed.fullTypes,JSON.parse(referenceTexts.runtime_types)));
  check("complete union124 binding",eq(fixed.provider_union_pin,H(referenceTexts.runtime_union124)));
  const union=JSON.parse(referenceTexts.runtime_union124),old=Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
  check("exact124 old object records",union.provider_count===124&&union.providers.length===124&&Object.keys(old).length===124&&eq(old,fixed.expectedOldObjects));
  check("old object map literal baseline",eq(fixed.expectedOldObjects,originalStatic.expectedOldObjects));
  check("official checker literal",fixed.expectedCheckerSha256===originalStatic.expectedCheckerSha256);
  const src=referenceTexts.runtime_controller,start=src.indexOf("    def stage("),end=src.indexOf("    def execute(self):",start);
  check("actual strict stage complete5290",start>=0&&end>start&&eq(H(src.slice(start,end)),fixed.native_stage_pin)&&fixed.native_stage_pin.bytes===5290);
  check("strict stage original pin literal",eq(fixed.native_stage_pin,originalStatic.native_stage_pin));
  check("exact selected counts",eq(fixed.fixed_counts,{modules:3,endpoints:14,native_stages:9,retained_providers:124,prospective_modules:127}));
  check("source scope counts",fixed.scope_template.new_module_count===3&&fixed.scope_template.new_endpoint_count===14&&fixed.scope_template.new_native_stages===9&&fixed.scope_template.old_module_count===124);
  check("exact type inventory counts",fixed.fullTypes.new_module_count===3&&fixed.fullTypes.new_endpoint_count===14&&fixed.fullTypes.modules.length===3);
  const wf=referenceTexts.runtime_workflow,stepNames=[...wf.matchAll(/^      - name: (.+)$/gm)].map(m=>m[1]);
  check("exact workflow display name",wf.split("\n")[0]==="name: "+fixed.expected_workflow_name);
  check("exact four workflow steps",eq(Object.values(fixed.expected_step_names),stepNames)&&stepNames.length===4);
  check("exact workflow packet path",wf.includes(fixed.source_prefix+"/prepare_next_history_gate.py preflight")&&wf.includes(fixed.source_prefix+"/prepare_next_history_gate.py execute"));
  check("literal workflow/job/path/freeze fields",fixed.expected_workflow_path===originalStatic.expected_workflow_path&&fixed.expected_job_name===originalStatic.expected_job_name&&eq(fixed.freeze_fields,originalStatic.freeze_fields)&&fixed.freeze_fields.length===5);
  check("literal bounded parser limits",eq(fixed.parser_limits,originalStatic.parser_limits));
  check("literal transport member",fixed.transport_member===originalStatic.transport_member);
  const targets=fixed.scope_template.targets,available=new Set(Object.keys(old));
  check("exact heterogeneous target endpoint counts",eq(targets.map(t=>t.endpoints.length),[5,1,8]));
  check("no accepted Task33 in selected cohort",!targets.some(t=>t.module.endsWith(".OneSixFourteenEightReturnObstruction"))&&!available.has("P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"));
  for(let i=0;i<targets.length;i++){
    const t=targets[i],m=fixed.fullTypes.modules[i];
    check("target "+i+" full module/order",m.module===t.module&&eq(m.endpoints,t.endpoints));
    check("target "+i+" exact imported endpoint count",t.explicit_imported_types===t.endpoints.length);
    check("target "+i+" source/audit print order",eq(t.source_axiom_resolved_endpoints,t.endpoints)&&eq(t.audit_axiom_commands,t.endpoints));
    check("target "+i+" dependency availability",t.imports.every(d=>d==="Std"||available.has(d)));
    for(const role of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
      check("target "+i+" "+role+" complete keys",eq(Object.keys(m[role]).sort(),[...t.endpoints].sort()));
    for(const e of t.endpoints){
      check(e+" exact full public",m.raw_public_types[e].trim()===m.full_public_types[e]&&m.full_public_types[e].length>0);
      check(e+" exact full expanded",m.raw_expanded_types[e].trim()===m.full_expanded_types[e]&&m.full_expanded_types[e]===m.full_public_types[e]);
    }
    available.add(t.module);
  }
  check("selected prospective127",available.size===127);
  check("fresh schema family",fixed.schema==="p196-next-three-return-chain-union124-parser-static-v1"&&template.schema==="p196-next-three-return-chain-union124-original-input-v1");
  check("actual template all pending",template.log===null&&template.scope===null&&Object.values(template.identity).every(v=>v===null)&&Object.values(template.originalMetadata).every(v=>v===null)&&Object.values(template.terminalPin).every(v=>v===null)&&Object.values(template.terminalOrigin).every(v=>v===null)&&template.terminalCommit.sha===null&&template.terminalCommit.tree.sha===null);
  check("source-only current contract",contract.status==="SOURCE_ONLY_SYNTHETIC_CHECKED_ACTUAL_INPUT_PENDING"&&contract.current_runtime_author_final==="8fac5274bda9ca8c179b6f93a6a4f3a79d426990");
  check("contract parser/static pins",eq(contract.parser_pin,H(parser))&&eq(contract.static_packet_pin,H(files["STATIC_INPUTS.json"])));
  check("contract exact cohort",eq(contract.fixed_counts,fixed.fixed_counts)&&contract.selected_subset_qualification.includes("124"));
  check("contract no external actions",contract.future_original_read===false&&contract.future_original_parsed===false&&contract.previous_original_logs_read_or_reparsed===false&&contract.original_endpoint_requests===0&&contract.artifact_requests===0&&contract.opaque_body_reads===0&&contract.native_processes===0&&contract.ref_mutations===0);
  check("only Root can supply actual original",contract.one_shot_owner==="Root"&&contract.current_actual_original_invocations===0);
  return {schema:"p196-next-three-return-chain-parser-binding-checks-v1",source_only:true,original_calls:0,
    checks_passed:checks.filter(c=>c.pass).length,checks_failed:checks.filter(c=>!c.pass).length,checks};
}
module.exports={checkParserBindings};
