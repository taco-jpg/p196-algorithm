function deriveFourCutPrograms(state,donor,derive,H) {
 const s=JSON.parse(JSON.stringify(state)),c=s.config,f=s.files,old=JSON.parse(donor["metadata/current_construction_config.json"].raw),oldPlan=JSON.parse(donor["plan.json"].raw);
 s.derivations=[];
 function generic(path){let t=donor[path].raw;const edits=[];for(const m of c.text_mappings){const n=t.split(m.from).length-1;if(n){edits.push({...m,count:n});t=t.split(m.from).join(m.to);}}
  const from=String(old.source.bytes),plain=t.split(from).length-1,word=(t.match(new RegExp("\\b"+from+"\\b","g"))||[]).length;
  if(plain!==word)throw Error("Ambiguous source byte token "+path);if(word)edits.push({from,to:String(c.source.bytes),count:word});return edits;}
 function mapped(path){let t=donor[path].raw;for(const e of generic(path))t=t.split(e.from).join(e.to);return t;}
 function go(path,more=[],unchanged=false){const out=derive(donor[path].raw,path,unchanged?[]:[...generic(path),...more],H);out.derivation.donor_commit=c.donor.commit;out.derivation.subject_executed=false;f[path]={raw:out.raw,pin:out.pin,existing_blob:unchanged};s.derivations.push(out.derivation);return out;}
 const sha=p=>f[p].pin.sha256;
 go("compile_source/harness/compile_new_module.py",[
 {from:oldPlan.accepted_import_receipt_sha256,to:sha("accepted_imports.json"),count:1},
 {from:oldPlan.execution_inputs_sha256,to:sha("compile_source/harness/execution_inputs.json"),count:1}]);
 go("restore_inputs.py",[
 {from:oldPlan.requirements_sha256,to:sha("requirements.json"),count:2},
 {from:oldPlan.checkout_payload_index_sha256,to:sha("checkout_payload_index.json"),count:1},
 {from:oldPlan.checkout_payload_tree,to:c.checkout.tree,count:1},
 {from:"CHECKOUT_INDEX_BYTES = "+donor["checkout_payload_index.json"].pin.bytes,to:"CHECKOUT_INDEX_BYTES = "+f["checkout_payload_index.json"].pin.bytes,count:1},
 {from:"index['total_payload_bytes'] == "+oldPlan.checkout_payload_bytes,to:"index['total_payload_bytes'] == "+c.checkout.bytes,count:1}]);
 go("official/replay_owned_module.py",[],true);
 go("official/run_same_object.py",[
 {from:"audit two endpoints",to:"audit five endpoints",count:1},
 {from:"endpoint['endpoint_count'] == 2",to:"endpoint['endpoint_count'] == 5",count:1},
 {from:JSON.stringify(old.short_endpoints).replaceAll('","','", "'),to:JSON.stringify(c.short_endpoints).replaceAll('","','", "'),count:2},
 {from:"accepted two endpoint statements",to:"accepted five endpoint statements",count:1},
 {from:"review['endpoint_count'] == 2",to:"review['endpoint_count'] == 5",count:1},
 {from:"fresh_endpoint_audits=2",to:"fresh_endpoint_audits=5",count:1},
 {from:"'fresh_endpoint_audits': 2",to:"'fresh_endpoint_audits': 5",count:1}]);
 go("print_retained_diagnostics.py");
 go("owned_decoder/decode_owned_original.js");
 go("workflow.yml.draft",[{from:c.name+" elaboration repair1 compile and same-object verification",to:c.name+" first compile and same-object verification",count:1}]);
 const guard=mapped("require_actual_dependencies.py"),start="    need(contracts['source_API_roles_alias_one_exact_Root_record'] is False and",end="         'Root current repair adoption binds the exact independent peer; genuine FULL imports remain separately pinned')";
 const a=guard.indexOf(start),b=guard.indexOf(end,a);if(a<0||b<0||typeof c.current_api_guard_block!=="string")throw Error("Missing exact current API guard block");
 go("require_actual_dependencies.py",[{from:guard.slice(a,b+end.length),to:c.current_api_guard_block,count:1}]);
 s.generic_edits_by_path=Object.fromEntries(["install_new_source.py","run_first_compile.py"].map(p=>[p,generic(p)]));
 s.source_program_evaluations=0;return s;
}
return deriveFourCutPrograms;