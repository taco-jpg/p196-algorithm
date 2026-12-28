function checkRemaining16Semantics(i) {
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ok(name,pass){checks.push({name,pass:!!pass});}
 function fn(s,n,indent=""){const marker=indent+"def "+n+"(",a=s.indexOf(marker);if(a<0)throw Error("missing function "+n);const tail=s.slice(a+marker.length),re=indent===""?/^(?:def |if __name__)/gm:/^    def /gm,m=re.exec(tail);return s.slice(a,m?a+marker.length+m.index:s.length);}
 function literal(s,name,open){const a=s.indexOf(name+" = ");if(a<0)throw Error("missing constant "+name);let j=s.indexOf(open,a),depth=0,q=false,esc=false;const close=open==="{"?"}":"]";for(let k=j;k<s.length;k++){const x=s[k];if(q){if(esc)esc=false;else if(x==="\\")esc=true;else if(x==='"')q=false;continue;}if(x==='"'){q=true;continue;}if(x===open)depth++;if(x===close&&--depth===0)return JSON.parse(s.slice(j,k+1));}throw Error("constant extent "+name);}
 function shaConstant(s,n){const re=new RegExp("^"+n+"\\s*=\\s*(['\"])([a-f0-9]{64})\\1","m");return s.match(re)?.[2];}
 const P=i.programs, W=P.wrapper.current.text,G=P.gate.current.text,H=P.publication_helper.current.text,F=P.publication_preflight.current.text,R=P.report.current.text;
 const order=i.source_records.body.source_order, targets=i.target_spec.body.targets, group=i.new_original_group.body, counts=i.import_closure.body.counts;
 ok("exact8_programs",Object.keys(P).length===8);
 ok("exact72_delta_regions",Object.values(P).reduce((n,p)=>n+p.delta.body.region_count,0)===72);
 for(const [role,p]of Object.entries(P)){ok(role+":adopted_complete_forward_inverse",p.delta.body.whole_forward_exact&&p.delta.body.whole_inverse_exact);ok(role+":delta_pins",eq(p.delta.body.baseline,p.baseline.pin)&&eq(p.delta.body.current,p.current.pin));}
 ok("source_order16",order.length===16&&new Set(order).size===16);
 ok("audit21",order.reduce((n,m)=>n+targets[m].endpoints.length,0)===21);
 ok("gate_source_hash_map",eq(literal(G,"TARGET_SOURCE_PINS","{"),Object.fromEntries(order.map(m=>[m,targets[m].source_sha256]))));
 ok("gate_endpoint_map",eq(literal(G,"TARGET_ENDPOINTS","{"),Object.fromEntries(order.map(m=>[m,targets[m].endpoints]))));
 ok("gate_namespace_map",eq(literal(G,"TARGET_AUDIT_NAMESPACES","{"),Object.fromEntries(order.map(m=>[m,targets[m].audit_namespace]))));
 ok("gate_chain_order",eq(literal(G,"LANE_TARGETS","{"),{chain:order}));
 ok("wrapper_new_order",eq(literal(W,"NEW","["),order));
 const oldAdded=literal(P.wrapper.baseline.text,"ADDED","["),newAdded=literal(W,"ADDED","[");
 ok("accepted100_plus11",oldAdded.length===100&&newAdded.length===111&&eq(newAdded,[...oldAdded,...group.modules]));
 ok("exact_original27_prefix11",eq(literal(W,"REMAINING27_PREFIX11","["),group.modules)&&group.modules.length===11);
 for(const role of ["wrapper","gate"])ok(role+":current_context_sha",shaConstant(P[role].current.text,"CONTEXT_SHA")===i.contexts.selected.sha256);
 ok("wrapper_dual_hash",shaConstant(W,"DUAL_HELPER_SHA")===P.selected_hosted_helper.current.pin.sha256);
 ok("wrapper_adjacent_hash",shaConstant(W,"ADJACENT_HELPER_SHA")===P.selected_adjacent_helper.current.pin.sha256);
 ok("wrapper_publication_hash",shaConstant(W,"PUBLISHER_SHA")===P.publication_helper.current.pin.sha256);
 ok("gate_publication_hash",shaConstant(G,"PUBLICATION_HELPER_SHA")===P.publication_helper.current.pin.sha256);
 ok("report_publication_hash",R.includes(P.publication_helper.current.pin.sha256));
 ok("preflight_helper_dynamic_identity",F.includes('all(helper[k] == envelope["publication_helper"][k] for k in ("blob", "sha256", "bytes"))')&&F.includes('helper_path.stat().st_size == helper["bytes"] and digest(helper_path) == helper["sha256"]'));
 ok("publication_inventory_blob",H.includes(i.inventory.pin.blob));
 ok("preflight_inventory_blob",F.includes('envelope["inventory_blob"] == "'+i.inventory.pin.blob+'"'));
 ok("publication_emitted_count16",(H.match(/selected_count/g)||[]).length===1&&H.includes('"selected_count": 16'));
 ok("publication_operative_cap16",H.includes("len(order) == 16")&&H.includes("len(set(order)) == 16"));
 ok("publication_operative_audits21",H.includes('for n in selections) == 21'));
 ok("preflight_cap16",F.includes("len(order) == len(set(order)) == 16"));
 ok("preflight_audits21",F.includes('envelope["endpoint_audit_count"] == 21'));
 ok("wrapper438_modules",W.includes("ctx['modules'] == c['modules'] and len(ctx['modules']) == 438"));
 ok("wrapper1056_accepted_files",W.includes("len(ctx['files']) == 1056"));
 ok("wrapper1072_exact_flat_map",W.includes("expected_files == c['files'] and len(expected_files) == 1072"));
 ok("wrapper41_historical_groups",(W.match(/len\(c\['accepted_after322_groups'\]\) == 41/g)||[]).length===2);
 ok("metadata1072_enclosing_map",i.staged_files.body.accepted_files===1056&&i.staged_files.body.new_source_files===16&&i.staged_files.body.total_files===1072&&Object.keys(i.staged_files.body.files).length===1072);
 ok("import_projection_counts",counts.accepted_modules===438&&counts.accepted_files===1056&&counts.staged_files===1072&&counts.reachable_accepted===247&&counts.total_edges===439&&counts.toolchain_roots===11);
 ok("limits16_21",i.limits.exact_current_publication_targets===16&&i.limits.exact_current_endpoint_audits===21);
 ok("limits_unchanged",i.limits.cpu_seconds===1200&&i.limits.wall_seconds===1210&&i.limits.address_space_bytes===8589934592&&i.limits.threads===1&&i.limits.object_limit_bytes===33554432);
 ok("historical27_helper_hash",shaConstant(W,"REMAINING27_INPUTS_SHA")===group.original_publication_helper.sha256);
 ok("historical27_caller_hash",shaConstant(W,"REMAINING27_CALLER_SHA")===group.records["source_pins.json"].sha256);
 ok("historical27_envelope_hash",shaConstant(W,"REMAINING27_ENVELOPE_SHA")===group.original_caller_envelope.sha256);
 ok("historical27_output",W.includes("REMAINING27_OUTPUT = '"+group.original_output+"'"));
 ok("historical27_contract",group.inputs_requirement.exact_original_target_count===27&&group.inputs_requirement.exact_original_endpoint_audits===39&&group.original_dependency_count===427);
 for(const [j,p]of group.evidence.entries())ok("new_group_evidence_public_pin:"+j,typeof p.path==="string"&&p.blob.length===40&&p.sha256.length===64&&Number.isInteger(p.bytes));
 for(const n of ["sha","utc","atomic","query","imports","run","audit_axioms","download_pinned_artifact","verify_input_files","run_targets"])ok("gate_literal_function:"+n,fn(P.gate.baseline.text,n)===fn(G,n));
 for(const n of ["need","sha","hash_file","guarded","write_json","valid_inventory","files","new_target","recovered_target","encode_object","copy_checked"])ok("publication_literal_function:"+n,fn(P.publication_helper.baseline.text,n)===fn(H,n));
 for(const role of ["selected_hosted_helper","selected_adjacent_helper"])for(const n of ["digest","safe","checked_file","pair_tuple","write_new_json","validate_and_copy_original"])ok(role+":literal_function:"+n,fn(P[role].baseline.text,n)===fn(P[role].current.text,n));
 for(const n of ["digest","safe"])ok("wrapper_literal_function:"+n,fn(P.wrapper.baseline.text,n)===fn(W,n));
 ok("wrapper_strict_public_literal",fn(P.wrapper.baseline.text,"public","    ")===fn(W,"public","    "));
 for(const m of P.wrapper.baseline.text.matchAll(/^(BASE\d+_SHA)\s*=\s*(['"])([a-f0-9]{64})\2/gm))ok("historical_constant_literal:"+m[1],shaConstant(W,m[1])===m[3]);
 ok("base427_exact_native_context",shaConstant(W,"BASE427_SHA")===i.baseline.native_selected427.sha256);
 return {schema:"p196.remaining16.program-semantic-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,passed:checks.filter(x=>x.pass).length,checks,program_body_invocations:0,proof_calls:0,original_requests:0};
}
