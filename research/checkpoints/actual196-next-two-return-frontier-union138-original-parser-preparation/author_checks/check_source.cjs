"use strict";
function verify(I,H){
 const checks=[],sort=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(sort):Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])]))):x,eq=(a,b)=>JSON.stringify(sort(a))===JSON.stringify(sort(b)),ck=(name,pass)=>checks.push({name,pass:pass===true}),R=I.refs,F=I.files,J=x=>JSON.parse(x),r=id=>R[id].text;
 for(const[id,x]of Object.entries(R))ck("whole-reference:"+id,eq(H(x.text),x.pin)&&/^[a-f0-9]{40}$/.test(x.origin.commit));
 const p=F["native_transcript_parser.cjs"],bs=r("baseline/native_transcript_parser.cjs"),s=J(F["STATIC_INPUTS.json"]),old=J(r("baseline/STATIC_INPUTS.json")),d=J(F["PROGRAM_DELTA.json"]),a=J(I.binding_files["binding/API_BINDINGS.json"]),c=J(I.binding_files["binding/PARSER_CONTRACT.json"]),pb=J(I.binding_files["ACTUAL_PARSER_BINDING.json"]);
 ck("baseline-exact",H(bs).git_blob==="8ccbfff44a019cbcf4c0f3eb6ae76c8238195aba");
 ck("generic-literal25151",p.slice(0,25151)===bs.slice(0,25151)&&eq(H(p.slice(0,25151)),d.generic)&&d.generic.bytes===25151);
 ck("exact10frames20occurrences",d.frames.length===10&&d.frame_count===10&&d.total_occurrences===20);
 let x=bs;
 for(let i=0;i<d.frames.length;i++){const f=d.frames[i],ps=[];let at=0;while((at=x.indexOf(f.before,at))>=0){ps.push(at);at+=f.before.length;}
 ck("frame-before:"+i,eq(H(x),f.before_pin));ck("frame-position:"+i,eq(ps,f.positions)&&ps.length===f.count);x=x.split(f.before).join(f.after);ck("frame-after:"+i,eq(H(x),f.after_pin));}
 ck("source-forward",x===p&&eq(H(p),d.after));
 for(let i=d.frames.length-1;i>=0;i--){const f=d.frames[i],ps=f.positions.map((n,k)=>n+k*(f.after.length-f.before.length));for(let k=ps.length-1;k>=0;k--){const z=ps[k];ck("inverse-window:"+i+":"+k,x.slice(z,z+f.after.length)===f.after);x=x.slice(0,z)+f.before+x.slice(z+f.after.length);}ck("inverse-pin:"+i,eq(H(x),f.before_pin));}
 ck("source-inverse",x===bs);
 let q=J(r("baseline/STATIC_INPUTS.json"));ck("static11properties",d.static_delta.property_frames.length===11);
 for(const f of d.static_delta.property_frames){ck("static-before:"+f.property,eq(q[f.property],f.before));q[f.property]=f.after;ck("static-after:"+f.property,eq(s[f.property],f.after));}
 ck("static-forward",JSON.stringify(q,null,2)+"\n"===F["STATIC_INPUTS.json"]);for(const f of d.static_delta.property_frames.slice().reverse())q[f.property]=f.before;ck("static-inverse",JSON.stringify(q,null,2)+"\n"===r("baseline/STATIC_INPUTS.json"));
 ck("static-pin",eq(H(F["STATIC_INPUTS.json"]),d.static_delta.after)&&p.includes("const NEXT_TWO_RETURN_FRONTIER_STATIC_PIN = "+JSON.stringify(H(F["STATIC_INPUTS.json"]))+";"));
 const sc=J(r("runtime/scope.json")),inv=J(r("runtime/FULL_TYPE_INVENTORY.json")),u=J(r("runtime/PROVIDER_UNION138.json")),rb=J(r("runtime/binding/ACTUAL_SOURCE_BINDING.json")),wf=r("runtime/research-serotine95-next-history.yml.txt"),sa=J(F["SOURCE_AUTHORITY.json"]);
 ck("actual-core",s.source_core===I.cfg.core&&rb.source_commit===I.cfg.core&&p.includes('fixed.source_core === "'+I.cfg.core+'"'));
 ck("actual-binding",c.runtime_binding===I.cfg.binding&&a.native_binding===I.cfg.binding&&pb.runtime_binding===I.cfg.binding);
 ck("parser-identity",c.parser_core===I.parser_core&&a.source_core===I.parser_core&&pb.source_commit===I.parser_core&&pb.source_tree===I.parser_tree);
 ck("scope2_3_6_138",eq(s.fixed_counts,{modules:2,endpoints:3,native_stages:6,retained_providers:138,prospective_modules:140})&&eq(c.scope,s.fixed_counts)&&eq(a.scope,s.fixed_counts));
 ck("scope-complete",eq(s.scope_template,sc));
 ck("scope-unarmed",sc.status==="PREPARED_CURRENT_CONTROLS_PENDING"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>sc[k]===null));
 ck("scope-counts",sc.new_module_count===2&&sc.new_endpoint_count===3&&sc.new_native_stages===6&&sc.old_module_count===138&&sc.targets.length===2);
 ck("controller-whole-pin",eq(H(r("runtime/prepare_next_history_gate.py")),s.controller_pin));
 ck("controller-binding-pin",eq(s.controller_pin,{bytes:rb.controller.bytes,sha256:rb.controller.sha256,git_blob:rb.controller.git_blob}));
 ck("scope-binding-pin",eq(H(r("runtime/scope.json")),{bytes:rb.frozen_scope.bytes,sha256:rb.frozen_scope.sha256,git_blob:rb.frozen_scope.git_blob}));
 ck("target-descriptor",rb.target_descriptor_sha256==="c0b57629ea3502834ee949ded07cc12ca73181284c6676d372060f0a027c2427");
 ck("full-inventory",eq(inv,s.fullTypes)&&eq(inv,a.full_type_inventory)&&F["FULL_TYPE_INVENTORY.json"]===r("runtime/FULL_TYPE_INVENTORY.json"));
 ck("three-full-endpoints",inv.new_module_count===2&&inv.new_endpoint_count===3&&inv.modules.reduce((n,m)=>n+m.endpoints.length,0)===3);
 const selected=J(r("conditional/SELECTED_SOURCE_AUTHORITY.json")),wanted=["P196.Actual196NongrowthAdjacency.TenFourSixteenNineReturnFrontier","P196.Actual196NongrowthAdjacency.TenFourSixteenNineFiveExitSelection"];
 ck("target-order",eq(inv.modules.map(m=>m.module),wanted)&&eq(sc.targets.map(t=>t.module),wanted));
 ck("target-authorities-literal",eq(sc.targets,selected.targets)&&eq(sa.targets,sc.targets)&&eq(a.source_authorities,sc.targets));
 const sizes=[];
 for(const m of inv.modules){const om=old.fullTypes.modules.find(z=>z.module===m.module),t=sc.targets.find(z=>z.module===m.module);
 ck("complete-four-maps:"+m.module,eq(m,om));
 for(const ep of m.endpoints){for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])ck("full-type:"+key+":"+ep,m[key][ep]===om[key][ep]&&m[key][ep].length>0);
 ck("raw-trim-equivalence:"+ep,m.raw_public_types[ep].trim()===m.full_public_types[ep]&&m.raw_expanded_types[ep].trim()===m.full_expanded_types[ep]);
 ck("exact-nine-callers:"+ep,m.explicit_argument_counts[ep]===9&&m.argument_order[ep].length===9&&eq(t.argument_order[ep],m.argument_order[ep]));sizes.push(H(m.raw_public_types[ep]).bytes);}
 ck("source-reviews-pending-native:"+m.module,t.native_status==="SOURCE_REVIEWED_NATIVE_PENDING"&&t.source_or_audit_edited===false);}
 ck("raw1168_3326_3338",eq(sizes,[1168,3326,3338]));
 ck("current-first-source-and-review",sc.targets[0].source_origin_commit==="51b318898955a6b7dc3fa2120e7524733304c152"&&sc.targets[0].original_source_review.commit==="9bf6766a1ffa5482ae0b260b58b3d370bd892ebc");
 ck("current-selector-source-and-review",sc.targets[1].source_origin_commit==="a3244313477ae5c1d2e09c22031979ffada11348"&&sc.targets[1].original_source_review.commit==="714fba11d6fb7b4ad57551b7dd97e692f8f0ab25");
 const map=Object.fromEntries(u.providers.map(z=>[z.module,{bytes:z.object.bytes,sha256:z.object.sha256}]));
 ck("union138",u.provider_count===138&&u.ready_provider_count===138&&u.providers.length===138&&Object.keys(map).length===138);
 ck("complete138-object-map",eq(map,s.expectedOldObjects)&&eq(H(r("runtime/PROVIDER_UNION138.json")),s.provider_union_pin));
 ck("targets-not-old-objects",wanted.every(z=>!Object.hasOwn(map,z)));
 const ad=J(r("custody/ADMISSION.json")),pd=J(r("custody/ADMITTED_PROVIDERS.json")),ds=J(r("custody/VERIFIED_ORIGINALS.json")),ba=J(r("custody/VERIFIED_BATCH.json"));
 ck("admitted-context138",ad.status==="ROOT_ADMITTED_RECEIVED_PROVIDER138"&&ad.previous_provider_count===133&&ad.retained_provider_count===138&&ad.new_provider_count===5);
 ck("old133-literal",eq(ds.expected_old_objects,old.expectedOldObjects));
 ck("old133-plus-admitted5",eq({...ds.expected_old_objects,...Object.fromEntries(pd.providers.map(z=>[z.module,z.object]))},map));
 ck("new5-order",eq(pd.providers.map(z=>z.module),ad.admitted_modules)&&eq(ds.module_order,ad.admitted_modules)&&eq(ba.module_order,ad.admitted_modules));
 ck("custody-descriptor-batch",ds.status==="VERIFIED"&&ba.status==="VERIFIED"&&ds.historical_context_provider_count===133&&ds.selected_member_count===38&&ba.selected_module_count===5&&ba.full_endpoint_count===13&&ba.original_stage_receipts===15);
 ck("custody-actual-carrier",ad.data_core.commit===ds.carrier.commit&&ba.groups[0].data_core_commit===ds.carrier.commit);
 for(const v of pd.providers){const z=u.providers.find(t=>t.module===v.module),dv=ds.providers[v.module];ck("received-object:"+v.module,eq(v.object,map[v.module])&&eq(dv.object,v.object));ck("received-source:"+v.module,eq(dv.source,v.source)&&z.source.bytes===v.source.bytes&&z.source.sha256===v.source.sha256);ck("actual-source-origin:"+v.module,z.source.received_commit===ds.carrier.commit&&z.source.received_git_blob===v.source_origin.git_blob);ck("actual-object-origin:"+v.module,z.object.commit===ds.carrier.commit&&z.object.git_blob===v.object_origin.git_blob);ck("no-replay:"+v.module,z.accepted_proof_replay_allowed===false&&v.accepted_proof_replay_allowed===false);}
 ck("admission-latches-closed",ad.archive_requests===1&&ad.receiver_original_requests===1&&ad.old_native_original_and_parser==="CLOSED_SPENT1_UNCHANGED"&&ad.receiver_workflow_retired===true);
 ck("contract-actual-admission",c.current_custody_admission.commit===I.cfg.admission&&c.current_custody_admission_final===I.cfg.admission_final&&c.current_custody_descriptor.commit===I.cfg.descriptor&&c.current_received_batch.commit===I.cfg.batch);
 ck("workflow-name",wf.match(/^name: (.+)$/m)[1]===s.expected_workflow_name);
 ck("workflow-steps",eq([...wf.matchAll(/^\s+- name: (.+)$/gm)].map(x=>x[1]),["preflight","prepare","native","collect"].map(k=>s.expected_step_names[k])));
 ck("workflow-path-job",s.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml"&&s.expected_job_name==="standalone");
 ck("five-freeze-fields",eq(s.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"])&&eq(c.freeze_fields,s.freeze_fields));
 ck("stage-checker-literal",eq(s.native_stage_pin,old.native_stage_pin)&&s.native_stage_pin.bytes===5290&&s.expectedCheckerSha256===old.expectedCheckerSha256);
 ck("limits-literal",eq(s.parser_limits,old.parser_limits)&&eq(c.limits,s.parser_limits));
 ck("two-key-terminalPin",eq(c.input_fields.terminalPin.exact_keys,["bytes","sha256"])&&c.input_fields.terminalPin.git_blob_permitted===false);
 const it=J(F["ORIGINAL_INPUT_TEMPLATE.json"]);ck("future-original-unbound",it.log===null&&it.terminalPin===null&&it.terminalOrigin===null&&it.terminalCommit===null&&it.originalMetadata===null&&it.scope===null&&Object.values(it.identity).every(z=>z===null));
 ck("input-schema",it.schema===c.input_schema&&c.input_schema==="p196-next-two-return-frontier-union138-original-input-v1");
 ck("wrapper-schemas",["input_schema","result_schema","wrapper_schema","static_schema"].every(k=>p.includes(c[k])));
 ck("export",p.includes("function verifyNextTwoReturnFrontierNativeTranscript(input, staticText, U)")&&p.includes("module.exports = {\n  verifyNextTwoReturnFrontierNativeTranscript,"));
 ck("generic-future-call-not-invoked",c.boundary.actual_parser_invocations===0&&c.boundary.synthetic_parser_invocations===0&&a.parser_function_evaluations===0);
 ck("distinct-current-review-required",c.required_distinct_current_parser_review===true&&c.boundary.independent_parser_review===false&&c.boundary.native_acceptance===false);
 ck("d84b-author-correction",F["PROVENANCE_CORRECTION.json"]===r("baseline/PROVENANCE_CORRECTION.json")&&J(F["PROVENANCE_CORRECTION.json"]).actual_author==="Serotine95 /root");
 ck("prior-run-closed",c.prior_original_closed.run_id===52400079200&&c.prior_original_closed.original===1&&c.prior_original_closed.wrapper===1&&c.prior_original_closed.generic===1&&c.prior_original_closed.status==="CLOSED");
 for(const row of pb.files){ck("actual-core-file:"+row.name,eq(H(F[row.name]),{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob})&&row.actual_git_blob===row.git_blob&&row.actual_bytes===row.bytes);}
 ck("no-placeholder-source",!p.includes("__ACTUAL_"));
 return{schema:"p196-next-two-parser-current-author-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,parser_invocations:0,old_suite_invocations:0};
}
module.exports={verify};