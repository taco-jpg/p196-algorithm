function checkEarlier000PhysicalThird(inputBody,U,D,A) {
  const input=JSON.parse(inputBody),reports=[],norm=s=>s.replace(/\s+/g," ").trim();
  const body=role=>{const v=input.bodies.find(x=>x.role===role);if(!v)throw Error("Missing whole body "+role);return v.body;};
  const assert=(b,m)=>{if(!b)throw Error(m);};
  const observe=(name,fn)=>{try{reports.push({name,pass:true,detail:fn()});}catch(e){reports.push({name,pass:false,error:String(e)});}};
  const source=body("source"),audit=body("audit"),p=D(source,"physical000_ten_nine_third_profiles"),map=JSON.parse(body("map")),manual=JSON.parse(body("manual"));
  observe("all_complete_bodies_and_first_selection",()=>{
    for(const b of input.bodies)U.assertIdentity(U.rawIdentity(U.utf8Encode(b.body,33554432)),b.record,b.role);
    const first=JSON.parse(body("first"));assert(first.source.body===source&&first.audit.body===audit,"FirstComplete selection");
    return {whole_bodies:input.bodies.length,first_pair_unchanged:true};
  });
  observe("original_full10_domain_and_whole_parent",()=>{
    assert(JSON.stringify(p.args)===JSON.stringify(["u","L","hu","hL","hu0","hcU","hcV","hcR","hG","hG1"]),"full10 arguments");
    assert(p.header.includes("(hL : 3 ≤ L)")&&p.header.includes("(hu0 : u 0 = 1)"),"domain");
    assert(!/\b(?:Canonical|orbit|Palindrome|hn2|hn3)\b/.test(p.header),"extra caller premise");
    let depth=0,end=-1;for(let i=0;i<p.result.length;i++){if(p.result[i]==="(")depth++;else if(p.result[i]===")"){depth--;if(depth===0){end=i;break;}}}
    assert(end>0,"first complete parent conjunction");
    const parent=D(body("parent_source"),"physical000_second_profiles");
    assert(norm(p.result.slice(1,end))===norm(parent.result),"whole raw9 result");
    assert(norm(p.header)===norm(map.public.header)&&norm(p.result)===norm(map.public.result),"complete selected type");
    return {caller:10,parent_fields:19,parent_scalar_rows:8,no_new_age_or_exclusion_premise:true};
  });
  observe("full10_and_returned_condition_audits",()=>{
    const rows=A(audit);assert(rows.length===3,"audit count");
    const prefix="physical000_ten_nine_third_profiles "+p.args.join(" ");
    assert(norm(rows[0].header)===norm(p.header)&&norm(rows[0].result)===norm(p.result),"whole full10 audit");
    assert(norm(rows[0].proof)===prefix,"full10 application");
    for(let k=1;k<=2;k++){
      const extra=k===1?"(hn2 : u 2 ≠ 2)":"(hn2 : u 2 ≠ 2) (hn3 : u 2 ≠ 3)";
      const result="let v := nextColumns u L let r := nextColumns v L let g := nextColumns r L "+(k===1?"u 2 ≠ 3 → ":"")+map.conditional_conclusion;
      assert(rows[k].args.length===10+k,"successive audit arity");
      assert(norm(rows[k].header)===norm(p.header+" "+extra),"successive header");
      assert(norm(rows[k].result)===norm(result),"whole conditional conclusion");
      assert(norm(rows[k].proof)==="("+prefix+").2.2.2 hn2"+(k===2?" hn3":""),"ordered conditional projection");
    }
    return {arities:[10,11,12],all_conditionals_audited:true};
  });
  observe("exact_parent_and_scalar_applications",()=>{
    const text=norm(p.proof);
    for(const call of map.calls)assert(text.includes(call.endpoint+" "+norm(call.arguments)),"complete call "+call.endpoint);
    for(const a of map.scalar_apis){const q=D(body("scalar_source"),a.name);assert(norm(q.type)===norm(a.type),"literal scalar type "+a.name);}
    const scalar=body("scalar_source"),start=scalar.indexOf("def ThirdProfiles"),end=scalar.indexOf("\nprivate theorem",start);
    assert(scalar.slice(start,end)===map.profile_definition,"complete scalar predicate");
    assert(p.proof.includes("⟨hu.2.2.1 2 h2, hx, hy, hz, hU, hV, hR, hUV, hVR, hRG⟩"),"all ten profile inlets");
    return {parent_arities:[9,10],scalar_arities:[8,10],same_seven_scalar_values:true,provider_proofs_replayed:0};
  });
  observe("physical_indices_carries_and_equations",()=>{
    for(const [token,n]of [["folded_carry_transition",3],["next_column_no_overflow",3],["carry_bounded",3],["admissible_next",2]])assert(p.proof.split(token).length-1===n,"physical call count "+token);
    for(const s of [
      "carry u 3 = u 2 / 10",
      "carry v 3 = (v 2 + 1) / 10",
      "carry r 3 = r 2 / 10",
      "v 2 + 10 * (u 2 / 10) = 2 * u 2 + carry u (L - 3)",
      "r 2 + 10 * ((v 2 + 1) / 10) = 2 * v 2 + 1 + carry v (L - 3)",
      "g 2 + 10 * (r 2 / 10 + 1) = 2 * r 2 + carry r (L - 3)"
    ])assert(norm(p.proof).includes(norm(s)),"exact equation "+s);
    assert(p.proof.includes("hBackU2, hBackV2, hBackR2, hLowU2, hLowV2, hLowR2"),"same parent carry tuple");
    for(const q of ["u","v","r"])assert(p.proof.includes("carry_bounded "+q+" L")&&p.proof.includes("(L - 3) (Nat.sub_le L 3)"),"bounded inward carry "+q);
    return {physical_index:2,inward_index:"L-3",middle_current_low:1,minimal_L:3};
  });
  observe("small_index_helpers_and_public_solver_zero",()=>{
    const names=[...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
    assert(JSON.stringify(names)===JSON.stringify(["two_le","two_lt","third_sub"]),"only three index helpers");
    for(const h of manual.private_helpers)assert(norm(D(source,h.name).type)===norm(h.type)&&h.nat_value_arguments===1,"index helper type "+h.name);
    assert(!/\b(?:omega|native_decide|by_contra|sorry|admit)\b/.test(p.proof),"public solver or proof hole");
    assert((source.match(/^import /gm)||[]).length===2,"two direct imports");
    return {new_helpers:3,max_Nat:1,public_solver_calls:0};
  });
  observe("actual_creation_reverse_and_whole_history",()=>{
    const c=JSON.parse(body("construction"));
    const get=r=>{const b=c.bodies.find(x=>x.computed_git_blob===r.computed_git_blob);assert(b,"creation body");return b.body;};
    for(const st of c.stages){const a=get(st.before),b=get(st.after),s=st.span;assert(a.slice(s.offset,s.offset+s.deleted.length)===s.deleted,"deleted text");assert(a.slice(0,s.offset)+s.inserted+a.slice(s.offset+s.deleted.length)===b,"forward creation");assert(b.slice(0,s.offset)+s.deleted+b.slice(s.offset+s.inserted.length)===a,"reverse creation");}
    assert(c.selected_changes_after_first===0,"no selected edit");
    assert(input.history.some(x=>x.event==="first_construction_cell_aborted_before_dispatch"),"pre-dispatch history");
    return {files:2,stages:2,positions:2,bodies:3,post_first_edits:0};
  });
  observe("qualified_dependency_receipts_and_manual_scope",()=>{
    const scalarAuthor=JSON.parse(body("scalar_author_review")),scalarPeer=JSON.parse(body("scalar_peer_review")),parent=JSON.parse(body("parent_author_review"));
    assert(scalarAuthor.first_observations.passed===3&&scalarAuthor.first_observations.total===8&&scalarAuthor.focused_contracts.passed===5,"retained scalar first/focused history");
    assert(scalarPeer.comparison.outcome==="7/7 first PASS"&&scalarPeer.limitations.native===0,"source-only scalar closure");
    assert(parent.comparison.first_pass_groups===10&&parent.native===0,"source-only raw second donor");
    assert(manual.topics.length===13&&manual.public_solver_calls===0,"manual review");
    assert(input.native===0&&input.provider_replay===0&&input.scalar_enumeration===0,"execution limits");
    return {manual_topics:13,source_only:true,scalar_peer_reused_without_replay:true,positive_age_discharge:false};
  });
  return {schema:"P196Earlier000PhysicalThirdAuthorChecks/v1",status:reports.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAILED_SOURCE_OBSERVATIONS",invocation:1,total:reports.length,passed:reports.filter(x=>x.pass).length,failed:reports.filter(x=>!x.pass),observations:reports,native:0,provider_replay:0,scalar_enumeration:0};
}
