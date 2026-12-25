function validateSourceOnly(x,H,U) {
 const checks=[];function need(v,n){checks.push({check:n,pass:!!v});if(!v)throw Error(n);}
 const {source,parent,derivation:d,context:c,knownRaw,originalBinding,joint,inheritedRaw,controlsResult:r,controlsPlan:p,integration}=x;
 need(H(source)===d.candidate_sha256,"candidate_hash");need(U(source).length===d.candidate_bytes,"candidate_size");
 let inverse=source;
 for(const e of [...d.edits].reverse()){need(H(inverse)===e.after_sha256,"inverse_after_"+e.label);need(inverse.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after,"inverse_span_"+e.label);inverse=inverse.slice(0,e.offset_utf16)+e.before+inverse.slice(e.offset_utf16+e.after.length);need(H(inverse)===e.before_sha256,"inverse_before_"+e.label);}
 need(inverse===parent,"exact_whole_parent");need(d.operations===11,"eleven_operations");
 for(const [role,raw]of Object.entries(knownRaw)){need(H(raw)===c.known[role].sha256,"known_sha_"+role);need(U(raw).length===c.known[role].bytes,"known_bytes_"+role);}
 need(Object.values(originalBinding.actual_image_evidence).every(v=>v===null),"original_sixteen_actual_roles_null");
 for(const k of ["object_sha256","object_bytes","compile_receipt_sha256","primary_sha256","official_receipt_sha256","invocation_receipt_sha256"])need(c.nullspec[k]===null,"actual_null_"+k);
 need(c.nullspec.endpoints.length===4&&new Set(c.nullspec.endpoints).size===4,"four_endpoints");
 need(c.nullspec.closure_modules===84,"closure84");need(Object.keys(joint.accepted_module_pins).length===82&&joint.modules.length===1,"accepted_Joint82_plus_target");
 need(joint.modules[0].object_sha256==="de56bd45618e070dd8b7eb8701bb2c460e870caab4b602e511eeb49f35c3a01e","Joint_object_exact");
 need(H(inheritedRaw)==="cf2a08644fef8fa275d2032b30cad348cb437c3458b7b3a6abf60a244d692377","inherited_full_binding");
 need(c.oldGates.length===7&&c.guards.length===8,"seven_old_gates_plus_union");
 need(r.completed_cases===49&&r.adapter_calls===59&&r.checks===3761561,"original_controls_counts");
 need(JSON.stringify(r.cases.map(v=>v.case))===JSON.stringify(p.ordered_cases),"original_controls_order");
 need(r.cases.filter(v=>v.status==="PASS_REFUSED_BEFORE_MUTATION").length===37,"refusals37");
 need(r.cases.filter(v=>v.status==="PASS_FAILURE_AND_REPEAT_REFUSAL").length===9,"interrupted9");
 need(JSON.stringify(r.cases.find(v=>v.case==="positive_N36"))===JSON.stringify(JSON.parse(knownRaw.controls_N36)),"original_N36_exact");
 for(const n of[20,36]){const row=r.cases.find(v=>v.case==="positive_N"+n);need(row.original_IDs_unchanged===true&&row.fresh_variables===19*n,"original_positive_"+n);}
 function defs(s){const a=[...s.matchAll(/^def (\w+)\(/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,a[i+1]?.index??s.length).replace(/\s+$/,"")+"\n"]));}
 const old=defs(parent),cur=defs(source);
 for(const e of d.unchanged_functions)need(cur[e.name]===old[e.name]&&H(cur[e.name])===e.sha256,"unchanged_"+e.name);
 need(d.unchanged_functions.length===18,"eighteen_functions");
 need(cur._audit.includes("does not depend on any axioms")&&cur._audit.includes("axioms = [] if values is None")&&cur._audit.includes("set(axioms) <= ALLOWED_AXIOMS"),"unchanged_empty_axiom_support");
 for(const [name,needle]of[["_check","Path(root)"],["copy_gate_receipts","Path(root)"],["check_run_gate","Path(run_dir)"],["_source_binding","Path(__file__)"]])need(cur[name].indexOf("_complete()")<cur[name].indexOf(needle),"early_null_refusal_"+name);
 for(const k of ["FROZEN_MANIFEST_SHA256","FROZEN_MANIFEST_BYTES","ACTUAL_ACCEPTANCE_SHA256","ACTUAL_ACCEPTANCE_STATUS","INTEGRATION_REVIEW_SHA256"])need(source.includes(k+" = None\n"),"literal_null_"+k);
 need(!/^import (?:subprocess|socket|urllib|requests|http|lean|.*adapter)/m.test(source)&&!/(?<![.\w])(?:eval|exec|compile)\(/.test(source),"no_execution_network_calls");
 for(const key of Object.keys(integration.required_when_actual))need(cur._integration.includes('"'+key+'"'),"integration_key_"+key);
 return {status:"PASS_SOURCE_TEXT_AND_METADATA_ONLY",checks:checks.length,check_results:checks};
}
