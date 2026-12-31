"use strict";
function run(D,H,S,G) {
  const out=[];
  const check=(name,value,evidence)=>out.push({name,pass:!!value,evidence});
  const id=s=>H.ident(s);
  const norm=s=>s.replace(/\s+/g," ").trim();
  const source=D.source, api=JSON.parse(D.api), inverse=JSON.parse(D.inverse);
  const ds=S.scan(source), pubs=ds.filter(d=>!d.private), partial=S.scan(D.partial);
  const dBy=n=>ds.find(d=>d.name===n);
  for(const [name,expected] of Object.entries(D.expected)) {
    const observed=id(D[name]);
    check("identity:"+name,JSON.stringify(observed)===JSON.stringify(expected),observed);
  }
  check("one_direct_import",JSON.stringify([...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(["P196.Direct196Nongrowth.TwoEntryTenEightSevenAncestorPorts"]));
  check("explicit_RetainedPostReturn_owner",source.includes("open Direct196Nongrowth.TwoEntryActualTenContinuation\n"));
  check("namespace",ds.every(d=>d.namespace==="Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor"));
  check("autoImplicit_false",source.includes("set_option autoImplicit false\n"));
  check("Elab_async_false",source.includes("set_option Elab.async false\n"));
  check("no_proof_placeholder",!/(?:\bsorry\b|\badmit\b|^axiom\s|\bnative_decide\b|^unsafe\s)/m.test(source));
  check("new_public_count",pubs.length===5,pubs.map(d=>[d.name,d.arity,d.kind]));
  check("new_argument_count",pubs.reduce((n,d)=>n+d.arity,0)===35);
  check("new_definition_count",pubs.filter(d=>d.kind==="def").length===4);
  check("all_declarations",ds.length===21);
  check("private_declarations",ds.filter(d=>d.private).length===16);
  check("partial_declarations",partial.length===19);
  for(const d of partial){
    const e=dBy(d.name);
    check("partial_header:"+d.name,!!e&&e.header===d.header);
    check("partial_body:"+d.name,!!e&&e.body===d.body);
    check("partial_whole:"+d.name,!!e&&e.declaration===d.declaration);
  }
  check("exact_new_declarations",JSON.stringify(ds.filter(d=>!partial.some(e=>e.name===d.name)).map(d=>d.name))===JSON.stringify(["EightSevenAcceptedData","eight_seven_accepted_predecessor"]));
  const apiAll=[...api.public,...api.private];
  for(const d of ds){
    const e=apiAll.find(e=>e.qualified===d.qualified);
    check("API_header:"+d.name,!!e&&e.header===d.header);
    check("API_type:"+d.name,!!e&&e.type===d.type);
    check("API_body:"+d.name,!!e&&e.body===d.body);
    check("API_arguments:"+d.name,!!e&&e.arity===d.arity&&JSON.stringify(e.args)===JSON.stringify(d.args));
  }
  let current=D.partial;
  for(const s of inverse.spans){
    check("inverse_before:"+s.label,current.slice(s.offset_in_current_utf16,s.offset_in_current_utf16+s.before.length)===s.before);
    check("inverse_before_identity:"+s.label,JSON.stringify(id(s.before))===JSON.stringify(s.before_identity));
    check("inverse_after_identity:"+s.label,JSON.stringify(id(s.after))===JSON.stringify(s.after_identity));
    current=current.slice(0,s.offset_in_current_utf16)+s.after+current.slice(s.offset_in_current_utf16+s.before.length);
  }
  check("whole_forward",current===source);
  for(const s of [...inverse.spans].reverse()){
    check("inverse_after:"+s.label,current.slice(s.offset_in_current_utf16,s.offset_in_current_utf16+s.after.length)===s.after);
    current=current.slice(0,s.offset_in_current_utf16)+s.before+current.slice(s.offset_in_current_utf16+s.after.length);
  }
  check("whole_reverse",current===D.partial);
  check("two_spans",inverse.spans.length===2);
  const section=G.section(pubs), module="P196.Direct196Nongrowth.TwoEntryTenEightSevenAcceptedPredecessor";
  check("public_audit_whole",D.public_audit===G.audit([module],pubs));
  check("full_audit_whole",D.full_audit==="import "+module+"\n"+D.parent_full_audit+"\n"+section);
  check("parent_audit_literal",D.full_audit.includes(D.parent_full_audit));
  const queries=[...D.full_audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
  check("full_query_count",queries.length===251);
  check("full_query_unique",new Set(queries).size===251);
  const parentApi=JSON.parse(D.parent_api);
  check("inherited_counts",JSON.stringify(parentApi.counts.full)===JSON.stringify({queries:246,arguments:1894,bodies:136}));
  check("new_counts",JSON.stringify(api.counts.new)===JSON.stringify({queries:5,arguments:35,bodies:4}));
  check("full_counts",JSON.stringify(api.counts.full)===JSON.stringify({queries:251,arguments:1929,bodies:140}));
  check("carry_declared_owner",!D.full_audit.includes("FoldedDecimal.carry")&&D.full_audit.includes("#print axioms DecimalDigits.carry"));
  for(const d of pubs){
    check("public_axiom:"+d.name,D.public_audit.split("#print axioms "+d.qualified+"\n").length===2);
    check("full_axiom:"+d.name,queries.filter(q=>q===d.qualified).length===1);
    check("public_complete_section:"+d.name,D.public_audit.includes(G.section([d])));
    check("full_complete_section:"+d.name,D.full_audit.includes(G.section([d])));
  }
  const donors=S.scan(D.primitive_raw);
  for(const n of ["Cell","actual_ng_cell"]){
    check("literal_helper:"+n,dBy(n).declaration===donors.find(d=>d.name===n).declaration);
    check("API_helper:"+n,api.copied_helpers.find(x=>x.name===n).selected_declaration===dBy(n).declaration);
  }
  const ownerSources=[D.parent_raw,D.accepted,D.source_system,D.primitive_raw,D.parent_actual];
  const ownerDecls=ownerSources.flatMap(s=>S.scan(s).map(d=>({...d,source:id(s)})));
  for(const u of api.used_public){
    const d=ownerDecls.find(d=>d.qualified===u.qualified&&d.source.git_blob===u.source.git_blob);
    check("used_owner_header:"+u.qualified,!!d&&d.header===u.header);
    check("used_owner_body:"+u.qualified,!!d&&d.body===u.body);
  }
  check("SameNongrowingFourStep_literal",D.nogrowth_owner.includes(api.same_B_supply.declaration));
  const supply=JSON.parse(D.supply);
  for(const x of supply.guarded_inputs)check("actual_supplier:"+x.selected,D.parent_actual.includes(x.literal_field));
  check("original_nine_binders",supply.original_nine.binders===parentApi.original_nine_binders);
  check("original_nine_args",JSON.stringify(supply.original_nine.args)===JSON.stringify(parentApi.original_nine_args));
  const main=dBy("eight_seven_accepted_predecessor");
  check("main_arguments",JSON.stringify(main.args)===JSON.stringify(["L","W","P","a","r","u","v","q","h","p","g","b","old"]));
  check("data_arguments",JSON.stringify(dBy("EightSevenAcceptedData").args)===JSON.stringify(["L","W","P","a","r","u","v","q","h","p","g","b"]));
  const oldStart=main.binders.indexOf("(old :")+6;
  const oldType=main.binders.slice(oldStart,-1).trim();
  let depth=0,cut=-1;
  for(let i=0;i<main.type.length;i++){
    if(main.type[i]==="(")depth++;
    if(main.type[i]===")")depth--;
    if(main.type[i]==="∧"&&depth===0){cut=i;break;}
  }
  const first=main.type.slice(0,cut).trim();
  check("entire_old_first",cut>=0&&norm(first.slice(1,-1))===norm(oldType));
  check("literal_old_constructor",main.body.includes("refine ⟨old, ?_⟩"));
  check("q7_guard",main.type.endsWith("(q 7 = 7 → EightSevenAcceptedData L W P a r u v q h p g b)"));
  check("existing_q5_zero",main.body.includes("simpa only [ql5] using old.2.1"));
  check("high_fifth_once",(main.body.match(/eight_entry_accepted_high_fifth/g)||[]).length===1);
  check("parent_data_same",main.body.includes("have data := old.1.2.2.2 q77"));
  check("retained_a5_same",main.body.includes("have a516 : a 5 = 16 := ports.2.2.1"));
  check("same_actual_B_supply",main.body.includes("have incoming := old.2.2"));
  for(const i of [4,5,6,7,8]){
    check("actual_B_cell:"+i,main.body.includes("actual_ng_cell L b "+i+" ab terminal"));
    check("same_B_map:"+i,main.body.includes("mapB "+i+" "));
  }
  check("exact_five_actual_B_cells",(main.body.match(/actual_ng_cell L b/g)||[]).length===5);
  check("no_column9_map",!main.body.includes("mapB 9")&&!main.body.includes("actual_ng_cell L b 9"));
  check("same_A_phase",main.body.includes("bprefix_from_cells L a b c4 c5 c6 c7 data.2.1"));
  check("public_B8_full_cell",norm(dBy("EightSevenBCell").body)===norm("b 8 ≤ 18 ∧ carry b 8 ≤ 1 ∧ carry b (L - 8) ≤ 1 ∧ carry b 9 ≤ 1 ∧ carry b (L - 9) ≤ 1 ∧ carry b 9 = (b 8 + carry b 8) / 10 ∧ carry b (L - 8) = (b 8 + carry b (L - 9)) / 10 ∧ a 8 + 10 * (carry b 9 + carry b (L - 8)) = 2 * b 8 + carry b 8 + carry b (L - 9)"));
  check("same_return",main.body.includes("have retained := data.2.2 returnIndex first"));
  check("whole_PostReturn",main.body.includes("refine ⟨retained.1, ?_⟩"));
  check("same_immediate_table_phase",main.body.includes("bphase c8 selected.1 selected.2.1"));
  check("reflection_endpoint",dBy("accepted_eighth_endpoint_room").body.includes("admissible.2.2.2.1 8 room"));
  check("same_head_endpoint",dBy("accepted_eighth_endpoint_room").body.includes("rw [index, head] at mirror"));
  check("high_forks_A6",dBy("EightSevenBImmediate").body.includes("a 6 = 3")&&dBy("EightSevenBImmediate").body.includes("a 6 = 12"));
  check("high_forks_all_cuts",["carry b 8 = 1","carry b (L - 8) = 1","carry b 9 = 1","carry b (L - 9) = 1","carry b 8 = 0","carry b (L - 8) = 0","carry b 9 = 0","carry b (L - 9) = 0"].every(t=>dBy("EightSevenBImmediate").body.includes(t)));
  check("new_source_uncompiled",api.status==="SOURCE_ONLY_UNCOMPILED");
  check("parent_raw_peer_scope",JSON.parse(D.parent_raw_peer).verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED");
  check("parent_actual_peer_scope",JSON.parse(D.parent_actual_peer).verdict==="PASS_SOURCE_API_ONLY_UNCOMPILED");
  check("no_native",Object.values(api.execution).every(x=>x===0));
  return {schema:"p196.q7-seven-accepted295.executed-checks.v1",status:out.every(x=>x.pass)?"PASS_TEXT_DATA_API_ONLY":"CHECK_FAILURE",total:out.length,passed:out.filter(x=>x.pass).length,checks:out,scope:"JS text/hash/API/inverse execution only. No Lean/parser/native/provider/fixture/ref activity."};
}
return {run};
