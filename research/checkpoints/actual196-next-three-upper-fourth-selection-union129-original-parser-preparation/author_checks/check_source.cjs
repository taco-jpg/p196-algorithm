"use strict";
function canon(v){return Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;}
function same(a,b){return JSON.stringify(canon(a))===JSON.stringify(canon(b));}
function pinEq(a,b){return ["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);}
function declarations(s){
 const d=[...s.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 return d.map((m,i)=>{let text=s.slice(m.index,i+1<d.length?d[i+1].index:s.length);
  text=text.split(/^#print axioms/m)[0].split(/^end /m)[0].replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  return {name:m[3],private:!!m[1],kind:m[2],text,index:m.index,line:s.slice(0,m.index).split("\n").length};});
}
function extract(source,audit,module){
 const ds=declarations(source),ps=ds.filter(d=>!d.private),ex=[...audit.matchAll(/^example\b/gm)];
 const r={endpoints:ps.map(d=>module+"."+d.name),full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{},declarations:ds};
 function args(t){let i=0,ns=[];while(i<t.length){while(/\s/.test(t[i]||"")&&i<t.length)i++;if(t[i]!=="(")break;let st=++i,dep=1,col=-1;
   for(;i<t.length&&dep;i++){if(t[i]==="(")dep++;if(t[i]===")")dep--;if(t[i]===":"&&dep===1&&col<0)col=i;}
   if(dep||col<0)throw Error("Malformed binder");ns.push(...t.slice(st,col).trim().split(/\s+/));}
  if(t[i]!==":")throw Error("Missing result colon");return ns;}
 if(ex.length!==ps.length)throw Error("Imported example count");
 for(let i=0;i<ps.length;i++){const d=ps[i],name=r.endpoints[i],at=d.text.indexOf(d.name)+d.name.length,end=d.text.indexOf(":=",at);
  const es=ex[i].index+ex[i][0].length,ee=audit.indexOf(":=",es),next=i+1<ex.length?ex[i+1].index:audit.length;
  r.raw_public_types[name]=d.text.slice(at,end);r.raw_expanded_types[name]=audit.slice(es,ee);
  r.full_public_types[name]=r.raw_public_types[name].trim();r.full_expanded_types[name]=r.raw_expanded_types[name].trim();
  r.argument_order[name]=args(r.raw_public_types[name]);r.explicit_argument_counts[name]=r.argument_order[name].length;
  const body=audit.slice(ee,next).split(/^#print axioms/m)[0].split(/^end /m)[0].trim();
  const c=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]+)$/.exec(body);
  if(!c)throw Error("Missing exact full imported caller");r.calls[name]={name:c[1],args:c[2].trim().split(/\s+/)};
 }
 return r;
}






function run(input,H){
 const checks=[];const ck=(id,ok)=>checks.push({id,pass:!!ok});
 const R=Object.fromEntries(input.records.map(r=>[r.name,r])),C=n=>R[n].content,J=n=>JSON.parse(C(n));
 for(const r of input.records)ck("input:"+r.name,pinEq(H(r.content),r.pin)&&r.complete===true);
 const parser=C("core:native_transcript_parser.cjs"),old=C("base:native_transcript_parser.cjs"),st=J("core:STATIC_INPUTS.json"),base=J("base:STATIC_INPUTS.json"),delta=J("core:PARSER_DELTA.json"),ct=J("binding:PARSER_CONTRACT.json"),api=J("binding:API_BINDINGS.json"),bound=J("binding:ACTUAL_PARSER_BINDING.json");
 const scope=J("runtime:scope.json"),types=J("runtime:FULL_TYPE_INVENTORY.json"),union=J("runtime:PROVIDER_UNION129.json"),runtimeBinding=J("runtime:binding/ACTUAL_SOURCE_BINDING.json"),gen=J("baseline_genuine");
 ck("syntax.new_parser",!!new Function("module",parser));
 ck("generic.25151_literal",parser.slice(0,25151)===old.slice(0,25151)&&pinEq(H(parser.slice(0,25151)),ct.generic_prefix_pin));
 ck("generic.prewrapper25153_literal",parser.slice(0,25153)===old.slice(0,25153));
 ck("generic.historical_genuine",gen.status==="SOURCE_REVIEW_PASS_ACTUAL_INPUT_PENDING"&&gen.source_commit==="412f2a1a7c89d3c4130359b64e23a2b5505ba25c"&&pinEq(H(old),gen.source));
 let forward=old;for(const f of delta.parser_frames){ck("frame.count:"+f.label,forward.split(f.old).length-1===f.occurrences);forward=forward.split(f.old).join(f.new);}
 ck("parser.forward_whole",forward===parser);
 let inverse=parser;for(const f of delta.parser_frames.slice().reverse())inverse=inverse.split(f.new).join(f.old);
 ck("parser.inverse_whole",inverse===old);
 ck("parser.exact_frame_count",delta.parser_frames.length===8&&delta.parser_frames.reduce((a,f)=>a+f.occurrences,0)===18);
 const reconstructed={...base};for(const f of delta.complete_static_property_frames){ck("static.old_frame:"+f.key,same(reconstructed[f.key],f.old));reconstructed[f.key]=f.new;}
 ck("static.whole_forward",same(reconstructed,st));
 for(const f of delta.complete_static_property_frames.slice().reverse())reconstructed[f.key]=f.old;
 ck("static.whole_inverse",same(reconstructed,base));
 ck("parser.pin",pinEq(H(parser),ct.parser_pin)&&pinEq(H(parser),api.source_pin));
 ck("static.pin",pinEq(H(C("core:STATIC_INPUTS.json")),ct.static_packet_pin)&&pinEq(ct.static_packet_pin,api.static_pin));
 ck("static.compiled_pin",parser.includes("const NEXT_THREE_UPPER_FOURTH_STATIC_PIN = "+JSON.stringify(H(C("core:STATIC_INPUTS.json")))+";"));
 ck("parser.fresh_source",st.source_core===input.runtime_source&&parser.includes('fixed.source_core === "'+input.runtime_source+'"'));
 ck("parser.current_bound_identity",ct.current_parser_source_commit===input.source_commit&&!ct.current_parser_binding_pending&&api.source_commit===input.source_commit&&!api.source_binding_pending);
 ck("parser.actual_binding",bound.source_commit===input.source_commit&&bound.runtime_source===input.runtime_source&&bound.runtime_binding===input.runtime_binding);
 ck("runtime.actual_tree",bound.runtime_metadata.source.sha===input.runtime_source&&bound.runtime_metadata.source.tree.sha===runtimeBinding.source_tree);
 ck("runtime.actual_binding_parent",bound.runtime_metadata.parent.sha===input.runtime_binding&&bound.runtime_metadata.parent.parents[0].sha===input.runtime_source);
 const counts={modules:3,endpoints:9,native_stages:9,retained_providers:129,prospective_modules:132};
 ck("counts.all_documents",same(st.fixed_counts,counts)&&same(ct.fixed_counts,counts)&&same(api.fixed_counts,counts)&&same(delta.current_counts,counts));
 ck("counts.compiled",parser.includes("{modules:3,endpoints:9,native_stages:9,retained_providers:129,prospective_modules:132}")&&parser.includes("retained_provider_count:129"));
 ck("scope.complete_current",same(st.scope_template,scope)&&same(st.fullTypes,types)&&same(api.full_type_inventory,types)&&same(bound.complete_type_inventory,types));
 ck("scope.counts",scope.new_module_count===3&&scope.new_endpoint_count===9&&scope.new_native_stages===9&&scope.old_module_count===129);
 ck("freeze.exact_five",same(st.freeze_fields,["status","source_commit","activation_base","root_control_review","independent_control_review"]));
 ck("controller.full_pin",pinEq(st.controller_pin,H(C("runtime:prepare_next_history_gate.py"))));
 ck("strict5290.pin",pinEq(st.native_stage_pin,runtimeBinding.strict_stage_pin)&&pinEq(st.native_stage_pin,base.native_stage_pin)&&st.native_stage_pin.bytes===5290);
 ck("checker.literal",st.expectedCheckerSha256===base.expectedCheckerSha256&&st.expectedCheckerSha256===J("expected").accepted_record.checker.sha256);
 ck("provider_union.pin",pinEq(st.provider_union_pin,H(C("runtime:PROVIDER_UNION129.json"))));
 ck("provider_union.count_ready",union.provider_count===129&&union.ready_provider_count===129&&union.providers.length===129&&Object.keys(st.expectedOldObjects).length===129);
 const objects=Object.fromEntries(union.providers.map(p=>[p.module,{bytes:p.object.bytes,sha256:p.object.sha256}]));
 ck("provider_union.whole_object_map",same(objects,st.expectedOldObjects));
 for(const p of union.providers)ck("retained.object:"+p.module,same(st.expectedOldObjects[p.module],{bytes:p.object.bytes,sha256:p.object.sha256})&&Number.isSafeInteger(p.object.bytes)&&p.object.bytes>0&&/^[a-f0-9]{64}$/.test(p.object.sha256));
 ck("retained.old126_literal",Object.entries(base.expectedOldObjects).every(([m,o])=>same(objects[m],o))&&Object.keys(base.expectedOldObjects).length===126);
 ck("new_target_counts",same(scope.targets.map(t=>t.explicit_imported_types),[3,5,1])&&scope.targets.reduce((a,t)=>a+t.endpoints.length,0)===9);
 for(let i=0;i<3;i++){
  const t=scope.targets[i],source=C("target"+i+":source"),audit=C("target"+i+":audit"),review=J("target"+i+":review"),ex=extract(source,audit,t.module),ty=types.modules.find(m=>m.module===t.module);
  ck("target.source:"+i,H(source).bytes===t.source_bytes&&H(source).sha256===t.source_sha256&&H(source).git_blob===t.source_git_blob);
  ck("target.audit:"+i,H(audit).bytes===t.audit_bytes&&H(audit).sha256===t.audit_sha256&&H(audit).git_blob===t.audit_git_blob);
  ck("target.review_pin:"+i,pinEq(H(C("target"+i+":review")),t.original_source_review));
  ck("target.review_status:"+i,review.status==="SOURCE_API_PASS_NATIVE_PENDING"&&review.explicit_imported_types===t.explicit_imported_types);
  for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("target.full_map:"+i+":"+k,same(ex[k],ty[k])&&same(review[k],ty[k]));
  ck("target.exact_endpoints:"+i,same(ex.endpoints,t.endpoints)&&same(ty.endpoints,t.endpoints));
  for(const n of ex.endpoints){ck("target.imported_type:"+n,ex.raw_public_types[n]===ex.raw_expanded_types[n]);ck("target.caller:"+n,ex.calls[n].name===n&&same(ex.calls[n].args,ex.argument_order[n]));}
 }
 const wf=C("workflow"),steps=[...wf.matchAll(/^\s+- name: (.+)$/gm)].map(m=>m[1]);
 ck("workflow.full_name",st.expected_workflow_name===wf.split("\n")[0].slice(6));
 ck("workflow.step_names",same(Object.values(st.expected_step_names),steps));
 ck("workflow.path_job",st.expected_workflow_path===".github/workflows/research-serotine95-next-history.yml"&&st.expected_job_name==="standalone"&&wf.includes("  standalone:"));
 ck("workflow.current_packet",wf.includes(st.source_prefix+"/prepare_next_history_gate.py"));
 ck("limits.unchanged",same(st.parser_limits,base.parser_limits)&&same(st.parser_limits,{max_log_bytes:33554432,max_marker_bytes:1048576}));
 ck("transport.member_literal",st.transport_member===base.transport_member);
 ck("template.complete_null",same(J("core:ACTUAL_INPUT_TEMPLATE.json"),{...J("base:ACTUAL_INPUT_TEMPLATE.json"),schema:api.input_schema}));
 const template=J("core:ACTUAL_INPUT_TEMPLATE.json");
 ck("template.two_field_terminal_pin",same(Object.keys(template.terminalPin).sort(),["bytes","sha256"])&&Object.values(template.terminalPin).every(v=>v===null));
 ck("template.future_run_null",Object.values(template.identity).every(v=>v===null)&&template.originalMetadata.run===null&&template.originalMetadata.job===null&&template.scope===null&&template.log===null);
 ck("template.future_origin_null",Object.values(template.terminalOrigin).every(v=>v===null)&&template.terminalCommit.sha===null&&template.terminalCommit.tree.sha===null);
 ck("bound.future_identity_null",["future_run","future_job","future_activation","future_frozen_scope","future_saved_original"].every(k=>bound[k]===null));
 ck("invalid_input_zero_authority",parser.includes('const verifiedNames = valid ? base.verified_accepted_modules : [];')&&parser.includes('const accepted = valid ? base.accepted.filter(row => verifiedNames.includes(row.module)) : [];'));
 ck("pre_generic_binding_guard",parser.indexOf('if (checks.some(row => !row.pass)) throw Error("Current static/original binding checks failed");')<parser.indexOf("base = verifyNativeTranscript({"));
 ck("terminal.pin_exact_shape",parser.includes("check(\"actual_terminal_pin\", H.eq(input.terminalPin,\n      {bytes:terminal.bytes,sha256:terminal.sha256}));"));
 ck("terminal.git_origin_preserved",parser.includes("suppliedOrigin.git_blob === terminal.git_blob")&&parser.includes("suppliedCommit.tree.sha === suppliedOrigin?.tree"));
 ck("old_scope_not_accepted",!parser.includes("p196-next-three-two-ten-fifteen-four-union126")&&!parser.includes("2dc1e3ec7c55a3762ea6aab81410166caedf3325"));
 ck("native_success_all3",parser.includes("base.verified_accepted_modules.length === 3 && base.native_stage_count === 9"));
 ck("failed_stage_metadata_preserved",parser.includes('["failure","cancelled","timed_out"].includes(native.conclusion)'));
 ck("same_object_generic_literal",parser.slice(0,25151)===old.slice(0,25151));
 ck("runner.whole_two_name_inverse",C("core:run_parser.mjs").replaceAll("verifyNextThreeUpperFourthNativeTranscript","verifyNextThreeFifteenFourNativeTranscript")===C("base:run_parser.mjs"));
 ck("runner.exclusive_output",C("core:run_parser.mjs").includes('flag:"wx"')&&C("core:run_parser.mjs").includes("Use the separately saved original file, not an embedded log"));
 ck("utilities.literal",C("core:hash_runtime.cjs")===C("base:hash_runtime.cjs"));
 ck("no_acceptance_or_readiness",ct.acceptance_claimed===false&&ct.activation_ready===false&&ct.peer_review_required===true);
 ck("no_parser_or_native_invocation",ct.current_actual_original_invocations===0&&ct.current_synthetic_parser_invocations===0&&bound.actual_transcript_invocations===0&&bound.synthetic_transcript_invocations===0&&bound.native_processes===0&&bound.original_requests===0);
 for(const [p,v]of Object.entries(bound.files)){ck("actual.core_leaf:"+p,!!R["core:"+p]&&pinEq(H(C("core:"+p)),v)&&bound.source_metadata.tree.tree.some(e=>e.path===p&&e.sha===v.git_blob&&e.size===v.bytes));}
 const failures=checks.filter(c=>!c.pass);
 return {schema:"p196-parser-source-author-checks-v1",status:failures.length?"FAIL":"AUTHOR_SOURCE_PASS_ACTUAL_INPUT_PENDING",passed:checks.length-failures.length,failed:failures.length,input_checks:input.records.length,source_checks:checks.length-input.records.length,checks,failures,actual_parser_invocations:0,synthetic_parser_invocations:0,native_processes:0,independent_review:false};
}
if(typeof module!=="undefined")module.exports={run};
