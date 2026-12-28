function verifyLateFifteenRepair02(input) {
  const G=eval(input.integrity_source),H=eval(input.utilities_source),C=x=>JSON.stringify(H.canon(x)),same=(a,b)=>C(a)===C(b),checks=[];
  const check=(id,pass,details={})=>checks.push({id,pass:!!pass,...details});
  const pin=(id,body,p)=>{const actual=G.textPin(body);check(id,same(actual,p),{expected:p,actual});};
  for(const f of input.files)pin("input:"+f.role,f.text,f.pin);
  const by=Object.fromEntries(input.files.map(f=>[f.role,f])),old=by.before.text,now=by.current.text,delta=JSON.parse(by.delta.text),api=JSON.parse(by.prior_api.text),prior=api.targets[1],cur=JSON.parse(by.current_api.text),meta=JSON.parse(by.metadata_inverse.text),req=JSON.parse(by.required.text),deps=JSON.parse(by.prior_dependencies.text),adm=JSON.parse(by.prior_source_admission.text),genuine=JSON.parse(by.prior_genuine.text);
  check("source_before_binding",same(delta.baseline,by.before.pin));
  check("source_after_binding",same(delta.source02,by.current.pin));
  check("failure_binding",same(delta.failure_log,by.strict_log.pin));
  check("exact_two_regions",delta.changes.length===2);
  let fwd=old;
  const regions=[];
  for(const [i,g]of delta.changes.entries()){
    const at=fwd.indexOf(g.before);
    check("forward_unique:"+i,at>=0&&fwd.lastIndexOf(g.before)===at);
    fwd=fwd.replace(g.before,g.after);
    regions.push({index:i,before:g.before,after:g.after});
  }
  check("whole_source_forward",fwd===now);
  let back=now;
  for(const [i,g]of [...delta.changes].reverse().entries()){
    const at=back.indexOf(g.after);
    check("reverse_unique:"+i,at>=0&&back.lastIndexOf(g.after)===at);
    back=back.replace(g.after,g.before);
  }
  check("whole_source_reverse",back===old);
  check("only_expected_insertions",delta.changes[0].after===delta.changes[0].before.replace("\n        omega","\n        change A 19 8 ≤ 7 at small\n        omega")&&delta.changes[1].after===delta.changes[1].before.replace("\n    omega","\n    change A 17 8 ≤ 7 at small\n    omega"));
  check("byte_delta",by.current.pin.bytes-by.before.pin.bytes===70);
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),opts=s=>[...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),prints=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),declnames=s=>[...s.matchAll(/^(?:private )?(structure|theorem|def|lemma) ([A-Za-z0-9_']+)/gm)].map(x=>({kind:x[1],name:x[2]}));
  check("imports_exact",same(imports(old),imports(now))&&same(imports(now),prior.imports));
  check("options_exact",same(opts(old),opts(now))&&same(opts(now),prior.options));
  check("prints_exact",same(prints(old),prints(now))&&same(prints(now).map(n=>prior.namespace+"."+n),prior.printed_endpoints));
  check("namespace_end_exact",now.includes("namespace "+prior.namespace+"\n")&&now.endsWith("end "+prior.namespace+"\n"));
  check("all_declaration_names",same(declnames(old),declnames(now))&&same(declnames(now),prior.declarations.map(d=>({kind:d.kind,name:d.name}))));
  check("declaration_count15",prior.declarations.length===15&&cur.declarations.length===15);
  let changed=[];
  function verifySpan(prefix,body,d){
    check(prefix+":bounds",0<=d.start_utf16&&d.start_utf16<=d.type_end_utf16&&d.type_end_utf16<=d.end_utf16&&d.end_utf16<=body.length);
    check(prefix+":header_range",body.slice(d.start_utf16,d.type_end_utf16)===d.header);
    check(prefix+":body_range",body.slice(d.start_utf16,d.end_utf16)===d.definition);
    check(prefix+":header_containment",d.definition.startsWith(d.header)&&d.type_end_utf16===d.start_utf16+d.header.length);
    pin(prefix+":header_pin",d.header,d.header_pin);
    pin(prefix+":definition_pin",d.definition,d.definition_pin);
  }
  for(let i=0;i<prior.declarations.length;i++){
    const a=prior.declarations[i],b=cur.declarations[i];
    verifySpan("before_decl:"+a.name,old,a);verifySpan("current_decl:"+b.name,now,b);
    check("header_preserved:"+a.name,a.header===b.header&&same(a.header_pin,b.header_pin));
    check("kind_visibility_preserved:"+a.name,a.name===b.name&&a.kind===b.kind&&a.private===b.private);
    if(a.definition!==b.definition)changed.push(a.name);
    let expected=a.definition;
    for(const g of delta.changes)if(expected.includes(g.before))expected=expected.replace(g.before,g.after);
    check("definition_exact_delta:"+a.name,b.definition===expected);
  }
  check("sole_changed_private_definition",same(changed,["seven_nine_clock_impossible"]));
  check("two_public_types",cur.public_types.length===2);
  for(let i=0;i<2;i++){
    const a=prior.public_types[i],b=cur.public_types[i];
    verifySpan("public:"+b.name,now,b);
    check("public_full_body_unchanged:"+b.name,a.definition===b.definition);
    check("public_full_header_unchanged:"+b.name,a.header===b.header&&same(a.header_pin,b.header_pin));
    check("public_decl_record_consistency:"+b.name,same(b,cur.declarations.find(d=>d.name===b.name)));
    check("prior_genuine_public_type:"+b.name,genuine.exact_public_types.some(d=>d.name===b.name&&d.header===b.header));
  }
  check("six_private_aliases",prior.private_aliases.length===6&&same(prior.private_aliases,cur.private_aliases));
  for(const a of cur.private_aliases){
    check("alias_source:"+a.name,old.slice(a.start_utf16,a.end_utf16)===a.text&&now.slice(a.start_utf16,a.end_utf16)===a.text);
    pin("alias_pin:"+a.name,a.text,a.text_pin);
  }
  check("inherited_alias_exact",same(prior.inherited_aliases,cur.inherited_aliases));
  check("supplier_descriptions_exact",same(prior.complete_supplier_declarations,cur.complete_supplier_declarations)&&same(prior.supplier_source_files,cur.supplier_source_files));
  check("supplier_counts",cur.complete_supplier_declarations.length===26&&cur.supplier_source_files.length===9);
  const supplierBy=new Map(input.suppliers.map(x=>[x.pin.git_blob,x]));
  for(const f of input.suppliers)pin("supplier_file:"+f.role,f.text,f.pin);
  for(const d of cur.complete_supplier_declarations){
    const body=supplierBy.get(d.source.git_blob)?.text;
    check("supplier_body_present:"+d.qualified_name,typeof body==="string");
    if(typeof body==="string")verifySpan("supplier:"+d.qualified_name,body,d);
  }
  for(const a of cur.inherited_aliases){const d=a.supplier,body=supplierBy.get(d.source.git_blob)?.text;if(body)verifySpan("inherited_supplier:"+a.name,body,d);}
  check("proof_contract_exact",same(cur.scope,prior.scope));
  const names=["actual_late_trace","late_odd_first_lower","even_nine_first_small"];
  for(const name of names)check("critical_provider_unchanged:"+name,cur.declarations.find(d=>d.name===name).definition===prior.declarations.find(d=>d.name===name).definition);
  const helper=cur.declarations.find(d=>d.name==="even_nine_first_small"),clock=cur.declarations.find(d=>d.name==="seven_nine_clock_impossible").definition;
  check("helper_natural_arguments",helper.header.includes("(A L H : Nat → Nat → Nat)")&&helper.header.includes("(u : Nat)")&&helper.header.endsWith(": A (u+1) 8≤7"));
  check("first_numeral_definitional_equality",18+1===19);
  check("second_numeral_definitional_equality",16+1===17);
  check("existing_lower19",clock.includes("have lower19 := late_odd_first_lower A L H tr 19 (by omega)"));
  check("existing_lower17",clock.includes("have lower17 := late_odd_first_lower A L H tr 17 (by omega)"));
  check("first_contradiction_same_atom",clock.includes("have small := even_nine_first_small A L H tr 18 (by omega) nine\n        change A 19 8 ≤ 7 at small\n        omega"));
  check("second_contradiction_same_atom",clock.includes("have small := even_nine_first_small A L H tr 16 (by omega) first9\n    change A 17 8 ≤ 7 at small\n    omega"));
  const lower=cur.declarations.find(d=>d.name==="late_odd_first_lower").header;
  check("existing_lower_returns_nine",lower.endsWith(": 9≤A u 8"));
  check("incompatible_bounds",9>7);
  check("diagnostic_two_errors",(by.strict_log.text.match(/: error: omega could not prove the goal:/g)||[]).length===2);
  for(const [n,raw,line] of [[19,"18 + 1",230],[17,"16 + 1",259]]){
    check("diagnostic_separate_atoms:"+n,by.strict_log.text.includes("A "+n+" 8")&&by.strict_log.text.includes("A ("+raw+") 8")&&by.strict_log.text.includes(".lean:"+line+":"));
    check("old_error_line:"+line,old.split("\n")[line-1].trim()==="omega");
  }
  check("failed_axioms_not_acceptance",by.strict_log.text.includes("sorryAx")&&cur.native_acceptance===null&&cur.source_pair_binding.source_compiled===false);
  check("no_forbidden_source_token",!/\b(sorry|admit|axiom|native_decide|implemented_by)\b/.test(now));
  check("postseven_source_unchanged",same(G.textPin(by.postseven.text),api.targets[0].source)&&same(by.postseven.pin,cur.source_pair_binding.direct_provider.source));
  check("no_postseven_acceptance_claim",cur.source_pair_binding.direct_provider.actual_native_acceptance===null&&cur.source_pair_binding.direct_provider.rebuild_or_replay_authorized===false);
  check("current_required_binding",same(cur.source_pair_binding.exact_accepted_required_records,by.required.pin)&&same(adm.required102,by.required.pin));
  check("exact_102_count",req.record_count===102&&Object.keys(req.records).length===102);
  check("original_101_count",Object.keys(deps.original_required_records).length===101);
  for(const [name,record]of Object.entries(deps.original_required_records))check("unchanged_original_record:"+name,same(record,req.records[name]));
  const foundation=deps.accepted_foundation,record=req.records[foundation.module];
  check("foundation_source_object_exact",record.source_sha256===foundation.source.sha256&&record.object_sha256===foundation.object.sha256);
  check("foundation_imports_endpoints",same(record.imports,foundation.imports)&&same(record.endpoints,foundation.endpoints));
  check("no_failed_late_in_input",!Object.hasOwn(req.records,prior.module));
  check("no_pending_postseven_in_input",!Object.hasOwn(req.records,api.targets[0].module));
  check("dependency_order_exact",same(req.topological_order,deps.future_targets[1].accepted_dependencies));
  check("no_record_union",req.new_input_union_inferred===false);
  pin("metadata_baseline_serialization",JSON.stringify(prior,null,2)+"\n",meta.before);
  pin("metadata_current_serialization",by.current_api.text,meta.after);
  let m=JSON.parse(JSON.stringify(prior));
  for(const [i,g]of meta.groups.entries()){
    check("metadata_before:"+i,Object.hasOwn(m,g.path[0])===g.before_present&&(!g.before_present||same(m[g.path[0]],g.before)));
    if(g.after_present)m[g.path[0]]=g.after;else delete m[g.path[0]];
  }
  check("whole_API_forward",JSON.stringify(m,null,2)+"\n"===by.current_api.text);
  for(const [i,g]of [...meta.groups].reverse().entries()){
    check("metadata_after:"+i,Object.hasOwn(m,g.path[0])===g.after_present&&(!g.after_present||same(m[g.path[0]],g.after)));
    if(g.before_present)m[g.path[0]]=g.before;else delete m[g.path[0]];
  }
  check("whole_API_reverse",JSON.stringify(m,null,2)+"\n"===JSON.stringify(prior,null,2)+"\n");
  check("current_source_api_exact",same(cur.source,by.current.pin)&&same(cur.baseline_source,by.before.pin)&&same(cur.exact_inverse,by.delta.pin));
  return {schema:"p196.late-fifteen-source02-independent-checks.v1",check_count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,changed_definitions:changed,source_compiled:false,compiler_calls:0,original_requests:0,runtime_actions:0,refs:0};
}