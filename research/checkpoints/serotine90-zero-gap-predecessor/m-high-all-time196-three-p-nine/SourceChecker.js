function checkM196ThreePSourceContracts(input,U,D,A) {
  const observations=[];
  const body=role=>{const id=input.roles[role];if(!id||!input.pool[id])throw Error("Missing role: "+role);return input.pool[id].body;};
  const obj=role=>JSON.parse(body(role));
  const must=(v,m)=>{if(!v)throw Error(m);};
  const n=s=>String(s).replace(/\s/g,"");
  function outer(s){
    s=s.trim();
    for(;;){
      if(s[0]!=="("||s[s.length-1]!==")")return s;
      let d=0,all=true;
      for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0&&i<s.length-1){all=false;break;}}
      if(!all)return s;s=s.slice(1,-1).trim();
    }
  }
  function split(s,token){
    s=s.trim();let d=0,start=0,out=[];
    for(let i=0;i<s.length;i++){
      if("([{⟨".includes(s[i]))d++;
      else if(")]}⟩".includes(s[i]))d--;
      else if(d===0&&s.slice(i,i+token.length)===token){out.push(s.slice(start,i).trim());start=i+token.length;i+=token.length-1;}
      if(d<0)throw Error("Unbalanced selected type");
    }
    if(d!==0)throw Error("Unbalanced selected type");
    out.push(s.slice(start).trim());return out;
  }
  const rows=s=>split(outer(s),"∨").map(x=>n(outer(x)));
  const run=(name,fn)=>{
    try{const evidence=fn();observations.push({name,status:"PASS",evidence});}
    catch(e){observations.push({name,status:"FAIL",error:String(e)});}
  };
  let d,pd,ed,ad,ng,pg;
  run("complete_direct_body_identity",()=>{
    must(Object.keys(input.pool).length===input.body_count,"Pool count");
    for(const [sha,item]of Object.entries(input.pool)){
      const actual=U.rawIdentity(U.utf8Encode(item.body,33554432));
      U.assertIdentity(actual,item.record,sha);
      must(actual.computed_git_blob===sha,"Pool key identity");
    }
    for(const [role,sha]of Object.entries(input.roles))must(input.pool[sha].roles.includes(role),"Role join "+role);
    return {whole_bodies:input.body_count,roles:Object.keys(input.roles).length,source:input.roles.source,audit:input.roles.audit};
  });
  run("literal196_full16_interface_and_import_binding",()=>{
    d=D(body("source"),input.endpoint);
    pd=D(body("parent_source"),"m_high_four_generation_p_five_reduction");
    ed=D(body("all_time_source"),"decimal196_all_time_no_five_four_fifteen");
    ad=A(body("audit"));
    const expected=["t","ht","p","a","m","k","P","A","N","M","hp","ha","hm","hk","hM","hWord"];
    must(JSON.stringify(d.args)===JSON.stringify(expected),"Full16 operands");
    const header=pd.header.replace("(n t : Nat) (hn : 0 < n)","(t : Nat)").replace(/\borbit n\b/g,"orbit 196");
    must(n(d.header)===n(header),"Only literal seed specialization");
    must(ed.args.join(",")==="t,p,L,hp","All-time full4");
    must(n(ed.result)===n("¬ Prefix (columnSum p L) L 5 4 15"),"All-time exact conclusion");
    must(body("source").startsWith("import P196.Direct196Nongrowth.MHighFourGenerationPFiveReduction\nimport P5AllTimePrefix196\n"),"Exact admitted import module");
    const code=body("source").replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    must(!/\b(private theorem|private def|omega|sorry|admit|native_decide)\b/.test(code),"Unexpected new helper/solver/hole");
    return {public_arguments:16,supplier_arguments:[18,4],minimum_time:6,private_helpers:0};
  });
  run("entire_parent_and_growing_result_retention",()=>{
    ng=split(d.result,"∧");pg=split(pd.result,"∧");
    must(ng.length===5&&pg.length===4,"Top conjunction groups");
    must(n(outer(ng[0]))===n(pd.result),"Whole M4 first conjunct");
    const alternatives=split(outer(pg[1]),"∨");
    must(alternatives.length===2,"Parent two complete P profiles");
    must(n(outer(ng[1]))===n(outer(alternatives[1])),"Complete growing result including lets");
    must(n(ng[1]).includes("letq:=columnSumpPletu:=columnSumaA"),"Both result lets");
    must(n(ng[1]).includes("backCarryqP5≤1"),"Free reflected fifth bound");
    return {whole_parent:true,growing_lets:2,complete_maps_and_carries:true,top_groups:5};
  });
  run("exact_supplier_calls_and_prefix_domain",()=>{
    const parentCall="MHighFourGenerationPFiveReduction.m_high_four_generation_p_five_reduction 196 t (by decide : 0 < (196 : Nat)) ht p a m k P A N M hp ha hm hk hM hWord";
    const allTimeCall="P196.Direct196Nongrowth.P5AllTimePrefix196.decimal196_all_time_no_five_four_fifteen (t - 3) p P hp";
    must(n(d.proof).includes(n(parentCall)),"Ordered parent18");
    must(n(d.proof).includes(n(allTimeCall)),"Ordered all-time4 at SAME age");
    must((d.proof.match(/m_high_four_generation_p_five_reduction/g)||[]).length===1,"Single parent call");
    must((d.proof.match(/decimal196_all_time_no_five_four_fifteen/g)||[]).length===1,"Single exclusion call");
    must(n(body("prefix_definition")).includes(n("def Prefix (q : Nat → Nat) (L a b c : Nat) : Prop := 3 ≤ L ∧ q 0 = a ∧ q 1 = b ∧ q 2 = c")),"Exact Prefix definition");
    must(n(d.proof).includes(n("Nat.le_trans (by decide : 3 ≤ 5) hLow.1")),"Low width projection");
    must(n(d.proof).includes(n("Nat.le_trans (by decide : 3 ≤ 8) hHigh.2.1")),"Growing width projection");
    must(n(d.proof).includes(n("hNoPrefix ⟨hPThree,hFive.1,hFive.2.1,hFive.2.2⟩")),"Complete Prefix inlet");
    return {calls:[18,4],P_width_derived_from:[5,8],new_age_premise:false};
  });
  run("three_rows_and_tail_correlations",()=>{
    const ps=split(outer(pg[2]),"→"),pe=split(outer(pg[3]),"→");
    const ns=split(outer(ng[3]),"→"),ne=split(outer(ng[4]),"→");
    must(ps.length===2&&pe.length===2&&ns.length===2&&ne.length===2,"Conditional boundaries");
    const sr=rows(ps[1]),er=rows(pe[1]);
    must(sr.length===2&&er.length===3,"Original five conditional alternatives");
    must(n(ps[0])===n(ns[0])&&n(pe[0])===n(ne[0]),"Tail selectors unchanged");
    must(JSON.stringify(rows(ns[1]))===JSON.stringify([sr[1]]),"M17 retains P7");
    must(JSON.stringify(rows(ne[1]))===JSON.stringify(er.slice(1)),"M18 retains P9/P8");
    must(JSON.stringify(rows(ng[2]))===JSON.stringify([sr[1],er[1],er[2]]),"Exact three growing rows");
    for(const marker of [
      "⟨_hP5,_hZero,_hSame,_hNext,_hMap,h0,h1,h2,_hTail⟩",
      "False.elim (hNoP5 ⟨h0,h1,h2⟩)",
      "hNoP5 ⟨hFive.1,hFive.2.1,hFive.2.2.1⟩",
      "rcases hWord.2.2.2.2 with h17 | h18",
      "exact ⟨hWhole,hGrowing,hThree,hSeventeen,hEighteen⟩"
    ])must(n(d.proof).includes(n(marker)),"Elimination/assembly marker "+marker);
    return {survivor_tails:[7,9,8],M17:[7],M18:[9,8],terminal_growth:1};
  });
  run("full16_17_17_imported_audits",()=>{
    must(ad.length===3,"Three imported examples");
    must(ad.map(x=>x.args.length).join(",")==="16,17,17","Full audit operand counts");
    must(n(ad[0].header)===n(d.header)&&n(ad[0].result)===n(d.result),"Full16 entire type");
    const ns=split(outer(ng[3]),"→"),ne=split(outer(ng[4]),"→");
    must(n(ad[1].header)===n(d.header+" (hSeventeen : columnSum k M 4 = 17)"),"Full17 M17 header");
    must(n(ad[2].header)===n(d.header+" (hEighteen : columnSum k M 4 = 18)"),"Full17 M18 header");
    must(JSON.stringify(rows(ad[1].result))===JSON.stringify(rows(ns[1])),"M17 result");
    must(JSON.stringify(rows(ad[2].result))===JSON.stringify(rows(ne[1])),"M18 result");
    const call=input.module+"."+input.endpoint+" t ht p a m k P A N M hp ha hm hk hM hWord";
    must(n(ad[0].proof)===n("by exact "+call),"Full16 application");
    must(n(ad[1].proof)===n("by exact ("+call+").2.2.2.1 hSeventeen"),"M17 application");
    must(n(ad[2].proof)===n("by exact ("+call+").2.2.2.2 hEighteen"),"M18 application");
    return {audits:[16,17,17],complete_types:true,complete_applications:true};
  });
  run("complete_creation_and_layout_inverse",()=>{
    const inv=obj("creation_inverse"),byId={};
    for(const item of inv.bodies){
      U.assertIdentity(U.rawIdentity(U.utf8Encode(item.body,33554432)),item.record,"inverse body");
      byId[item.record.computed_git_blob]=item.body;
    }
    let stages=0,positions=0;
    for(const pair of inv.pairs){
      let chain=pair.before.computed_git_blob;
      for(const stage of pair.stages){
        must(chain===stage.before.computed_git_blob,"Contiguous stage");
        const before=byId[stage.before.computed_git_blob],after=byId[stage.after.computed_git_blob];
        let forward=before;
        for(const span of [...stage.spans].sort((a,b)=>b.before_offset_utf16-a.before_offset_utf16)){
          must(forward.slice(span.before_offset_utf16,span.before_offset_utf16+span.deleted.length)===span.deleted,"Forward deleted bytes");
          forward=forward.slice(0,span.before_offset_utf16)+span.inserted+forward.slice(span.before_offset_utf16+span.deleted.length);
        }
        must(forward===after,"Complete forward body");
        let reverse=after;
        for(const span of [...stage.spans].sort((a,b)=>b.after_offset_utf16-a.after_offset_utf16)){
          must(reverse.slice(span.after_offset_utf16,span.after_offset_utf16+span.inserted.length)===span.inserted,"Reverse inserted bytes");
          reverse=reverse.slice(0,span.after_offset_utf16)+span.deleted+reverse.slice(span.after_offset_utf16+span.inserted.length);
        }
        must(reverse===before,"Complete reverse body");
        if(stage.kind==="indentation_only")must(n(before)===n(after),"Whitespace-only selected change");
        chain=stage.after.computed_git_blob;stages++;positions+=stage.spans.length;
      }
      must(chain===pair.after.computed_git_blob,"Pair final identity");
    }
    must(inv.pairs.length===2&&stages===4&&positions===5&&inv.bodies.length===5,"Exact inverse counts");
    must(n(body("original_source"))===n(body("source"))&&n(body("original_audit"))===n(body("audit")),"Original public/proof tokens retained");
    const h=obj("construction_history");
    must(h.original_audit_readback.status==="EXACT_ONCE_RECOVERY_READ","Original readback recovery preserved");
    must(h.MHigh_native_receipt_custody.length===1&&h.MHigh_native_receipt_custody[0].retry===0,"Failed external receipt read preserved");
    return {pairs:2,stages,positions,whole_bodies:5,mathematical_source_changes:0};
  });
  run("exact_dependency_receipts_and_source_only_boundary",()=>{
    const r=obj("all_time_result"),s=obj("all_time_statement_review"),peer=obj("parent_peer_review");
    must(r.status==="THREEPASS_AND_INDEPENDENT_REVIEWS"&&r.module==="P5AllTimePrefix196","All-time accepted result/module");
    must(JSON.stringify(r.source).includes(input.roles.all_time_source),"Native selected source identity");
    must(JSON.stringify(r.audit).includes(input.roles.all_time_audit),"Native full audit identity");
    for(const role of ["all_time_compile","all_time_replay","all_time_full_audit"]){
      const stage=obj(role);
      must(stage.exit_code===0&&stage.source.git_blob===input.roles.all_time_source,"Stage source/exit "+role);
      must(stage.providers_before.length===14&&stage.providers_unchanged===true,"Fourteen provider identities "+role);
      if(role!=="all_time_compile")must(stage.object_unchanged===true,"Object unchanged "+role);
    }
    must(s.review_status==="STATIC_SPECIFICATION_REVIEW_ACCEPTED"&&s.specification_problems_found.length===0,"Independent statement review");
    must(peer.comparison.first_pass_groups===16&&peer.comparison.invocations===1,"Closed M4 peer reused");
    must(input.source_status==="SOURCE_ONLY_UNCOMPILED"&&input.current_native===0&&input.comparison_invocations===0,"New consumer not native-admitted");
    return {all_time:"held_THREEPASS_and_statement_review",M4:"source_peer16_reused",new_native:0,remaining_chain_pending:true};
  });
  return {
    schema:"P196M196ThreePAuthorChecks/v1",status:observations.every(x=>x.status==="PASS")?"PASS":"FAIL",
    observations,passed:observations.filter(x=>x.status==="PASS").length,
    failed:observations.filter(x=>x.status!=="PASS"),total:observations.length,
    current_native:0,provider_replay:0,model_or_scalar_enumeration:0,inverse_or_rank_recomputation:0,
    qualification:"Static source/API/text-custody observations only; no Lean/kernel execution."
  };
}
