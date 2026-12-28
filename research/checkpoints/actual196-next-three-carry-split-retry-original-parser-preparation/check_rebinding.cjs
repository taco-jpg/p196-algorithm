"use strict";
function checkParserRebinding(files,referenceTexts,H){
 const checks=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pretty=x=>JSON.stringify(x,null,2)+"\n",
  check=(name,pass,detail)=>{const r={name,pass:pass===true};if(!r.pass&&detail!==undefined)r.detail=detail;checks.push(r);};
 const refs=JSON.parse(files["INPUT_REFERENCES.json"]),a=JSON.parse(files["PARSER_ADAPTATION.json"]),
  fixed=JSON.parse(files["STATIC_INPUTS.json"]),old=JSON.parse(referenceTexts.baseline_static),contract=JSON.parse(files["PARSER_CONTRACT.json"]),
  binding=JSON.parse(referenceTexts.current_binding),api=JSON.parse(referenceTexts.current_source_api),template=JSON.parse(files["ACTUAL_INPUT_TEMPLATE.json"]);
 for(const r of refs.references)check("whole ordinary reference "+r.id,typeof referenceTexts[r.id]==="string"&&eq(H(referenceTexts[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 check("complete12 reference count",refs.references.length===12&&refs.complete_reference_count===12);
 check("complete ordinary byte count",refs.references.reduce((n,r)=>n+r.bytes,0)===refs.complete_reference_bytes);
 const parser=files["native_transcript_parser.cjs"],base=referenceTexts.baseline_parser;
 check("complete25151 generic literal",parser.slice(0,25151)===base.slice(0,25151)&&eq(H(parser.slice(0,25151)),a.generic_prefix_pin));
 check("known generic pin",a.generic_prefix_pin.git_blob==="30c6a501955854458c77529902222c84b7fa877c"&&a.generic_prefix_pin.bytes===25151);
 check("exact two identity frames",a.parser_frames.length===2&&eq(a.parser_frames.map(f=>f.id),["current_static_pin","current_runtime_source"]));
 let forward=base,inverse=parser;
 for(const f of a.parser_frames){check("forward multiplicity "+f.id,forward.split(f.before).length-1===f.count);forward=forward.split(f.before).join(f.after);}
 for(const f of [...a.parser_frames].reverse()){check("inverse multiplicity "+f.id,inverse.split(f.after).length-1===f.count);inverse=inverse.split(f.after).join(f.before);}
 check("whole parser forward",forward===parser);check("whole parser inverse",inverse===base);
 check("current compiled static pin",parser.includes("const NEXT_THREE_STATIC_PIN = "+JSON.stringify(H(files["STATIC_INPUTS.json"]))+";"));
 check("current compiled runtime source",parser.includes('fixed.source_core === "d228a14fbc07cd71a9f4c1fc372935c48759ceb6"'));
 check("only three static fields changed",eq(a.static_fields.map(f=>f.field),["source_core","controller_pin","scope_template"]));
 const sf=JSON.parse(referenceTexts.baseline_static),si=JSON.parse(files["STATIC_INPUTS.json"]);
 for(const f of a.static_fields){check("static original "+f.field,eq(old[f.field],f.before));check("static current "+f.field,eq(fixed[f.field],f.after));sf[f.field]=f.after;si[f.field]=f.before;}
 check("whole static forward",pretty(sf)===files["STATIC_INPUTS.json"]);check("whole static inverse",pretty(si)===referenceTexts.baseline_static);
 check("unchanged static schema/counts",fixed.schema===old.schema&&eq(fixed.fixed_counts,old.fixed_counts)&&eq(fixed.fixed_counts,{modules:3,endpoints:14,native_stages:9,retained_providers:124,prospective_modules:127}));
 for(const k of Object.keys(old).filter(k=>!["source_core","controller_pin","scope_template"].includes(k)))check("literal static field "+k,eq(fixed[k],old[k]));
 check("complete current controller identity",eq(fixed.controller_pin,H(referenceTexts.runtime_controller)));
 check("complete current scope identity",eq(fixed.scope_template,JSON.parse(referenceTexts.runtime_scope)));
 check("current source bound identity",fixed.source_core===binding.source_commit&&binding.source_commit==="d228a14fbc07cd71a9f4c1fc372935c48759ceb6");
 check("current author binding pin",binding.roles.controller.bytes===fixed.controller_pin.bytes&&binding.roles.controller.sha256===fixed.controller_pin.sha256&&binding.roles.controller.git_blob===fixed.controller_pin.git_blob);
 check("complete current14 type inventory",eq(fixed.fullTypes,JSON.parse(referenceTexts.runtime_types))&&fixed.fullTypes.new_endpoint_count===14&&fixed.fullTypes.modules.length===3);
 check("complete current124 union pin",eq(fixed.provider_union_pin,H(referenceTexts.runtime_union124)));
 const union=JSON.parse(referenceTexts.runtime_union124),objects=Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
 check("124 exact retained objects literal",Object.keys(objects).length===124&&eq(objects,fixed.expectedOldObjects)&&eq(objects,old.expectedOldObjects));
 const scope=fixed.scope_template,strip=s=>Object.fromEntries(Object.entries(s).filter(([k])=>k!=="targets"));
 check("all non-target scope fields literal",eq(strip(scope),strip(old.scope_template)));
 const allowed=new Set(["source_origin_commit","source_origin_path","source_bytes","source_sha256","source_git_blob","original_source_review","review_snapshot_commit","source_review_final"]);
 for(let i=0;i<3;i++){
  const t=scope.targets[i],before=old.scope_template.targets[i],m=api.modules[i],tm=fixed.fullTypes.modules[i];
  check("module endpoint order "+i,t.module===m.module&&tm.module===t.module&&eq(t.endpoints,m.endpoints)&&eq(t.endpoints,before.endpoints));
  for(const k of Object.keys(before).filter(k=>!allowed.has(k)))check("target"+i+" literal "+k,eq(t[k],before[k]));
  check("current a4 source commit "+i,t.source_origin_commit===api.source_commit&&api.source_commit==="a4f09476a9f76f606b7750b5ff665245da360efa"&&t.review_snapshot_commit===api.source_commit);
  check("current a4 source full pin/path "+i,t.source_origin_path===m.source.path&&t.source_bytes===m.source.bytes&&t.source_sha256===m.source.sha256&&t.source_git_blob===m.source.git_blob);
  check("original audit full authority "+i,t.audit_origin_commit===m.audit.commit&&t.audit_origin_path===m.audit.path&&t.audit_bytes===m.audit.bytes&&t.audit_sha256===m.audit.sha256&&t.audit_git_blob===m.audit.git_blob);
  check("current2f genuine report "+i,t.original_source_review.commit==="2f06833592152daba555b64aef546c2b7177cf0f"&&t.original_source_review.path==="research/checkpoints/actual196-next-three-two-eleven-carry-split-independent-review/"+t.module.split(".").at(-1)+"/COMBINED_REVIEW.json");
  check("current genuine final "+i,t.source_review_final==="54a04a471ec82fda2c18b860c601d1c7900bb677");
  check("exact numeric endpoint count "+i,t.explicit_imported_types===m.explicit_imported_types&&t.explicit_imported_types===t.endpoints.length);
  for(const role of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])
    check("target"+i+" exact current "+role,eq(tm[role],m[role]));
 }
 const src=referenceTexts.runtime_controller,st=src.indexOf("    def stage("),en=src.indexOf("    def execute(self):",st);
 check("complete strict5290 stage",st>=0&&en>st&&eq(H(src.slice(st,en)),fixed.native_stage_pin)&&fixed.native_stage_pin.bytes===5290);
 const wf=referenceTexts.runtime_workflow,steps=[...wf.matchAll(/^      - name: (.+)$/gm)].map(m=>m[1]);
 check("current workflow identity",wf.split("\n")[0]==="name: "+fixed.expected_workflow_name&&eq(steps,Object.values(fixed.expected_step_names)));
 check("Root CLI literal",files["run_parser.mjs"]===referenceTexts.baseline_cli);
 check("hash utility literal",files["hash_runtime.cjs"]===referenceTexts.baseline_hash);
 check("new actual template pending",template.log===null&&template.scope===null&&Object.values(template.identity).every(v=>v===null)&&Object.values(template.originalMetadata).every(v=>v===null)&&Object.values(template.terminalOrigin).every(v=>v===null)&&template.terminalCommit.sha===null&&template.terminalCommit.tree.sha===null);
 check("preserved actual-input schema",template.schema==="p196-next-three-return-chain-union124-original-input-v1");
 check("source-only rebound contract",contract.status==="SOURCE_ONLY_REBINDING_CHECKED_ACTUAL_INPUT_PENDING"&&contract.current_native_source===binding.source_commit&&contract.current_runtime_binding==="fa53ef6e9eb3772250163db9de5b11c541de6548");
 check("exact contract parser/static pins",eq(contract.parser_pin,H(parser))&&eq(contract.static_packet_pin,H(files["STATIC_INPUTS.json"])));
 check("prior generic/synthetic evidence historical",contract.prior_validation.generic_parser_literal===true&&contract.prior_validation.previous_synthetic_checks===412&&contract.prior_validation.replayed_here===false);
 check("zero actual or synthetic parser invocations",contract.current_actual_original_invocations===0&&contract.current_synthetic_parser_invocations===0&&contract.old412_synthetic_suite_replayed===false);
 check("no original inputs",contract.future_original_read===false&&contract.future_original_parsed===false&&contract.previous_original_logs_read_or_reparsed===false);
 check("only Root intake owner",contract.one_shot_owner==="Root"&&Object.values(contract.operations).every(v=>v===0));
 check("selected124 excludes separate Task33",contract.selected_subset_qualification.includes("Task33")&&!scope.targets.some(t=>t.module.endsWith(".OneSixFourteenEightReturnObstruction"))&&!objects["P196.Actual196NongrowthAdjacency.OneSixFourteenEightReturnObstruction"]);
 check("scope historical provenance preserved",eq(contract.retained_scope_provenance,binding.retained_scope_provenance));
 return {schema:"p196-next-three-carry-retry-parser-rebinding-checks-v1",source_only:true,actual_original_calls:0,synthetic_parser_calls:0,old412_suite_replayed:false,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
}
module.exports={checkParserRebinding};
