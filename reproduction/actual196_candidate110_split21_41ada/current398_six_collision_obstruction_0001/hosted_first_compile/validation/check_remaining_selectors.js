return (function checkRemainingBindings(s,H,oldDecoder,prior){
 const checks=[],eq=(id,a,b,resolves)=>checks.push({id,status:JSON.stringify(a)===JSON.stringify(b)?"PASS":"FAIL",observed:a,expected:b,...(resolves?{resolves}: {})});
 const source=s.files["compile_source/"+s.config.name+".lean.txt"].raw;
 const prints=[...source.matchAll(/^#print axioms (.+)\s*$/gm)].map(m=>m[1].trim());
 const namespace=source.match(/^namespace (.+)$/m)?.[1].trim();
 eq("target.namespace",namespace,s.config.namespace);
 eq("target.print_order_qualified",prints.map(n=>n.includes(".")?n:namespace+"."+n),s.config.endpoints,"target.existing_print_order");
 const nd=s.objects["metadata/named_dispatch_fields.json"];
 eq("dispatch.current_binding_count",[nd.field_count,nd.bindings.length],[27,27],"parent_and_plan.selector_exception");
 for(const r of nd.bindings){
   if(r.path==="source_manifest.json"){
     eq("dispatch.manifest_identity_runtime_bound",r.identity,null);
     eq("dispatch.manifest_explicit_self_exclusion",/RUNTIME|SELF|EXCLUDED/.test(r.binding),true);
   }else eq("dispatch.current_pin."+r.field,r.identity,s.files[r.path].pin);
 }
 const header=t=>t.split("\n").find(x=>/^  function header\(v\) \{.*\}$/.test(x));
 eq("decoder.header_helper_single_line_exact",header(s.files["owned_decoder/decode_owned_original.js"].raw),header(oldDecoder),"decoder.unchanged_byte_helper.  function header(");
 eq("decoder.header_helper_exact_known_body",header(oldDecoder),"  function header(v) {const result={...v};delete result.kind;delete result.chunks;return result;}");
 eq("retained_current_successes",prior.passed,1345);
 eq("retained_failed_selectors",prior.checks.filter(r=>r.status==="FAIL").map(r=>r.id),["target.existing_print_order","parent_and_plan.selector_exception","decoder.unchanged_byte_helper.  function header("]);
 return {schema:"p196.current398.six_collision.static_selector_resolution.v1",status:checks.every(r=>r.status==="PASS")?"PASS":"FAIL",checks,passed:checks.filter(r=>r.status==="PASS").length,failed:checks.filter(r=>r.status==="FAIL").length,prior_checks_replayed:0,source_changes:0,program_evaluations:0,incidents:[{id:"namespace_local_prints",cause:"Source print commands occur inside the explicit module namespace; compare the qualified names."},{id:"named_dispatch_array",cause:"The current metadata property is bindings, not fields. Only the previously unvisited dispatch block is checked."},{id:"header_helper_boundary",cause:"The header helper is one line; the multiline extractor overran into changed protocol data. The exact helper line is unchanged."}]};
});
