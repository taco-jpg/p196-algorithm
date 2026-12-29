function runEarlier000AuthorCheck(inputBody,U,D,A) {
  const input=JSON.parse(inputBody), reports=[],norm=s=>s.replace(/\\s+/g," ").trim();
  const body=role=>{const b=input.bodies.find(x=>x.role===role);if(!b)throw Error("Missing whole body "+role);return b.body;};
  const assert=(v,m)=>{if(!v)throw Error(m);};
  const obs=(name,fn)=>{try{const detail=fn();reports.push({name,pass:true,detail});}catch(e){reports.push({name,pass:false,error:String(e)});}};
  const source=body("source"),audit=body("audit"),manual=JSON.parse(body("manual")),map=JSON.parse(body("map"));
  const names=["physical000_second_profiles","physical000_ten_nine_profile"];
  obs("complete_body_identities",()=>{for(const b of input.bodies)U.assertIdentity(U.rawIdentity(U.utf8Encode(b.body,33554432)),b.record,b.role);return {whole_bodies:input.bodies.length};});
  obs("full9_full10_headers_and_whole_results",()=>{
    for(let i=0;i<names.length;i++){const p=D(source,names[i]);assert(JSON.stringify(p.args)===JSON.stringify(input.expected_public_args[i]),names[i]+" arguments");assert(norm(p.header)===norm(map.publics[i].header)&&norm(p.result)===norm(map.publics[i].result),names[i]+" full type");}
    const p=D(source,names[0]);assert(p.header.includes("(hL : 2 ≤ L)")&&p.header.includes("(hu0 : u 0 = 1)"),"original domain");
    assert(p.header.includes("= 10 ∨")&&!p.header.includes("hG1"),"no selected G1");
    assert((p.result.match(/let /g)||[]).length===3,"all SAME result lets");
    return {arguments:[9,10],complete_return_groups:19};
  });
  obs("full_imported_audits",()=>{
    const rows=A(audit);assert(rows.length===2,"two full audits");
    for(let i=0;i<2;i++){const p=D(source,names[i]);assert(norm(rows[i].header)===norm(p.header)&&norm(rows[i].result)===norm(p.result),"full audit type "+i);assert(norm(rows[i].proof)===names[i]+" "+p.args.join(" "),"ordered full audit application "+i);}
    return {audit_arguments:[9,10],omitted_arguments:0};
  });
  obs("bounded_private_helpers_and_solver_free_assemblies",()=>{
    const actual=[...source.matchAll(/^private theorem (\\w+)/gm)].map(x=>x[1]);
    assert(actual.length===manual.private_assessments.length,"all private declarations assessed");
    for(const a of manual.private_assessments){assert(actual.includes(a.name),"helper "+a.name);const p=D(source,a.name);assert(norm(p.type)===norm(a.type),"helper type "+a.name);if(/\\bomega\\b/.test(p.proof))assert(a.nat_value_arguments<=4,"large scalar solver");}
    for(const n of [...names,"scalar_profiles","profile_ten_nine"])assert(!/\\b(?:omega|native_decide|decide\\s*\\+kernel)\\b/.test(D(source,n).proof),"assembly solver "+n);
    const uncommented=source.replace(/\\/-[\\s\\S]*?-\\//g,"").replace(/--[^\\n]*/g,"");
    assert(!/\\b(?:sorry|admit|native_decide|by_contra)\\b/.test(uncommented),"unsupported proof term");
    return {private_declarations:actual.length,max_scalar_Nat:4,solver_free_assemblies:4};
  });
  obs("literal_Foundation_API_and_physical_calls",()=>{
    const f=body("foundation");
    for(const [n,args]of [["next_column_no_overflow",["q","L","i","hi","hs","hc"]],["folded_carry_transition",["q","L","i","hi","hs"]],["admissible_next",["q","L","ha"]],["carry_bounded",["q","L","hq"]]])assert(JSON.stringify(D(f,n).args)===JSON.stringify(args),"Foundation API "+n);
    const p=D(source,names[0]).proof;
    for(const [token,count]of [["next_column_no_overflow",6],["folded_carry_transition",3],["carry_bounded",6],["admissible_next",2]])assert(p.split(token).length-1===count,token+" application count");
    assert(source.startsWith("import P196.Foundations.LychrelDigitSums\\n"),"canonical Foundation import");
    assert((source.match(/^import /gm)||[]).length===1,"no classifier import");
    return {nongrowing_equations:6,folded_windows:3,bounded_ports:6,admissibility_transports:2};
  });
  obs("exact_current_carry_equations_and_free_profiles",()=>{
    for(const s of ["a + x ≤ 9 ∧ b = 2 * a + x","1 = (b + y) / 10","c + 10 * (b / 10 + 1) = 2 * b + y","s = 10 + (c + z) / 10","d + 10 * (c / 10 + (c + z) / 10) = 2 * c + z"])assert(source.includes(s),"equation "+s);
    const start=source.indexOf("def SecondProfiles"),end=source.indexOf("\\nprivate theorem",start),p=source.slice(start,end);
    assert((p.match(/ ∨/g)||[]).length===7,"eight factored rows");
    assert(p.includes("x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1")&&p.includes("s = 10 + z ∧ d + 9 * z = 18"),"retained free crossing phase");
    const pub=D(source,names[0]).proof;
    assert(pub.includes("head_last")&&pub.includes("head_middle")&&pub.includes("hrHigh'")&&pub.includes("huWindow.2"),"derived heads and exact carry joins");
    return {factored_rows:8,current_carry_relation_retained:true};
  });
  obs("unique_head10_nine_projection",()=>{
    const p=D(source,names[1]);
    assert(p.proof.includes("physical000_second_profiles u L hu hL hu0 hcU hcV hcR (Or.inl hG)"),"same complete parent call");
    assert(p.result.includes("u 1 = 6 ∧ v 1 = 12 ∧ r 1 = 4")&&p.result.includes("carry u 2 = 0 ∧ carry v 2 = 1 ∧ carry r 2 = 0"),"all ordinary ports");
    assert(p.result.includes("carry u (L - 2) = 0 ∧ carry v (L - 2) = 0 ∧ carry r (L - 2) = 1"),"all reflected ports");
    return {fields:9,new_third_column_claim:false};
  });
  obs("actual_creation_and_reverse_text_recovery",()=>{
    const c=JSON.parse(body("construction")),pool=[c.empty,c.draft1,c.selected_source,c.selected_audit],get=r=>{const b=pool.find(x=>x.computed_git_blob===r.computed_git_blob);assert(b,"inverse body");return b.body;};
    for(const st of c.stages){const before=get(st.before),after=get(st.after),s=st.span;assert(before.slice(s.offset,s.offset+s.deleted.length)===s.deleted,"deleted span");assert(before.slice(0,s.offset)+s.inserted+before.slice(s.offset+s.deleted.length)===after,"forward span");assert(after.slice(0,s.offset)+s.deleted+after.slice(s.offset+s.inserted.length)===before,"reverse span");}
    assert(c.selected_source.body===source&&c.selected_audit.body===audit,"selected pair");
    const first=JSON.parse(body("first"));assert(first.source.body===source&&first.audit.body===audit,"FirstComplete exact");
    return {files:2,stages:3,positions:3,whole_bodies:4,post_first_source_edits:0};
  });
  obs("saved38_row_membership_only_no_search",()=>{
    const saved=JSON.parse(body("root_scalar_result"));assert(saved.rows.length===38,"saved row count");
    const counts=Array(8).fill(0);
    for(const r of saved.rows){
      const a=r.U1,b=r.V1,c=r.R1,s=r.G0,d=r.G1,x=r.backU2,y=r.backV2,z=r.backR2;
      const bits=[x,y,z].every(v=>v===0||v===1);
      const cases=[
        a===4&&b===9&&c===9&&x===1&&y===1&&s===10+z&&d+9*z===18,
        a===5&&b===10+x&&c===2*x+y&&s===10&&d===4*x+2*y+z,
        a===6&&b===12+x&&c===4+2*x+y&&s===10&&d===8+4*x+2*y+z,
        a===7&&b===14&&c===8&&x===0&&y===0&&s===10&&d===16+z,
        a===7&&b===14&&c===9&&x===0&&y===1&&s===10+z&&d+9*z===18,
        a===7&&b===15&&c===10+y&&x===1&&s===11&&d===2*y+z,
        a===8&&b===16+x&&c===12+2*x+y&&s===11&&d===4+4*x+2*y+z,
        a===9&&b===18&&c===16+y&&x===0&&s===11&&d===12+2*y+z
      ];
      assert(bits&&cases.filter(Boolean).length===1,"saved row cover "+JSON.stringify(r));
      counts[cases.indexOf(true)]++;
    }
    const nine=saved.rows.filter(r=>r.G0===10&&r.G1===9);
    assert(nine.length===1&&JSON.stringify(nine[0])===JSON.stringify({G0:10,U1:6,V1:12,R1:4,G1:9,backU2:0,backV2:0,backR2:1}),"unique saved head10-nine row");
    return {saved_rows:38,factored_memberships:counts,enumeration_invocations:0,qualification:"Custody/data comparison only; symbolic completeness is the manually assessed Lean source, not inferred from this table."};
  });
  obs("complete_manual_history_and_status",()=>{
    assert(manual.private_assessments.every(x=>x.status==="PASS_MANUAL_SOURCE"),"manual helper status");
    assert(manual.topics.length===16&&manual.status==="PASS_MANUAL_SOURCE_ONLY_UNCOMPILED","manual topics/status");
    assert(input.native===0&&input.author_scalar_enumeration===0&&input.ancestor_replay===0,"execution limits");
    assert(input.history.some(x=>x.event==="draft1_construction_cell_aborted_before_dispatch"),"preparation history");
    return {manual_topics:16,native:0,author_scalar_enumeration:0,ancestor_replay:0,independent_peer:"PENDING"};
  });
  return {schema:"P196Earlier000AuthorChecks/v1",status:reports.every(x=>x.pass)?"PASS_SOURCE_ONLY":"FAILED_SOURCE_OBSERVATIONS",invocation:1,total:reports.length,passed:reports.filter(x=>x.pass).length,failed:reports.filter(x=>!x.pass),observations:reports,native:0,Lean_compilation:0,scalar_enumeration:0,ancestor_replay:0};
}
