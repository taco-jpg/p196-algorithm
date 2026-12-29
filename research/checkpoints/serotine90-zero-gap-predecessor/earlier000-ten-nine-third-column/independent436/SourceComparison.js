function reviewEarlier000PhysicalThird436(I,U) {
  const observations=[];
  const B=Object.fromEntries(I.bodies.map(x=>[x.role,x]));
  const get=(r)=>{if(!B[r]||typeof B[r].body!=="string")throw Error("Missing whole body: "+r);return B[r].body;};
  const J=(r)=>JSON.parse(get(r));
  const norm=(s)=>s.replace(/\s+/g," ").trim();
  const must=(v,m)=>{if(!v)throw Error(m);};
  const eq=(a,b,m)=>must(a===b,m);
  const includes=(s,t,m)=>must(norm(s).includes(norm(t)),m);
  const count=(s,r)=>(s.match(r)||[]).length;
  const check=(name,fn)=>{try{observations.push({name,pass:true,detail:fn()});}catch(e){observations.push({name,pass:false,error:String(e.message||e)});}};
  const parse=Function(get("declaration_reader")+";return parseDH16Declaration;")();
  const audits=Function(get("audit_reader")+";return parseZeroSixteenAudits437;")();
  const s=get("source"),a=get("audit"),ps=get("parent_source"),ss=get("scalar_source");
  const map=J("peer_map"),manual=J("peer_manual");
  let d,parent,bounds,conditional;
  function outer(t){
    t=t.trim();must(t[0]==="(","Expected outer parenthesis");let depth=0;
    for(let i=0;i<t.length;i++){if(t[i]==="(")depth++;else if(t[i]===")")depth--;
      if(depth===0)return {inner:t.slice(1,i),rest:t.slice(i+1).trim()};}
    throw Error("Unclosed parenthesized result");
  }
  function balanced(t){
    const stack=[],close={")":"(","]":"[","}":"{"};
    for(const c of t){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){if(stack.pop()!==close[c])return false;}}
    return stack.length===0;
  }
  const vals={a:"u 2",b:"v 2",c:"r 2",d:"g 2",x:"carry u (L - 3)",y:"carry v (L - 3)",z:"carry r (L - 3)"};
  const subst=(t)=>t.replace(/\b[abcdxyz]\b/g,x=>vals[x]);
  const lets="let v := nextColumns u L let r := nextColumns v L let g := nextColumns r L ";
  const seven="(u 2) (v 2) (r 2) (g 2) (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 3))";
  check("whole_selected_input_and_first_custody",()=>{
    eq(I.bodies.length,28,"Expected28 direct bodies");
    for(const w of I.bodies){const id=U.rawIdentity(U.utf8Encode(w.body,33554432));
      eq(id.computed_git_blob,w.record.computed_git_blob,"Whole identity "+w.role);
      eq(id.sha256,w.record.sha256,"SHA256 "+w.role);eq(id.bytes,w.record.bytes,"Byte length "+w.role);}
    eq(B.source.record.computed_git_blob,"57c260c8e79a1195c09973d5d8b7618924c1fb4e","Selected source");
    eq(B.audit.record.computed_git_blob,"f8ea2f05b3f24bd0f8949a61f1f4de7e2b85b170","Selected audit");
    const first=J("first");eq(first.source.body,s,"First source literal");eq(first.audit.body,a,"First audit literal");
    return {whole_bodies:28,source_unchanged:true,audit_unchanged:true};
  });
  check("full10_caller_and_entire_full9_parent",()=>{
    d=parse(s,"physical000_ten_nine_third_profiles");parent=parse(ps,"physical000_second_profiles");
    bounds=parse(ss,"third_profile_bounds");conditional=parse(ss,"after_two_small_prefix_exclusions");
    eq(JSON.stringify(d.args),JSON.stringify(["u","L","hu","hL","hu0","hcU","hcV","hcR","hG","hG1"]),"Full10 binder order");
    must(balanced(d.header)&&balanced(d.result),"Balanced full dependent type");
    includes(d.header,"(hL : 3 ≤ L)","Minimum width3");
    must(!/\bhn[23]\b/.test(d.header),"Exclusions must not be caller hypotheses");
    const first=outer(d.result);eq(norm(first.inner),norm(parent.result),"Whole raw9 retained literally");
    must(first.rest.startsWith("∧"),"Retained parent conjunction");
    eq(norm(d.type),norm(J("first").public.type),"First full type including all let-result clauses");
    return {caller:10,retained_parent:9,parent_groups:19,added_age_or_exclusion_premise:false};
  });
  check("same_parent_applications_and_exact_six_ports",()=>{
    includes(d.proof,"physical000_second_profiles u L hu (two_le L hL) hu0 hcU hcV hcR (Or.inl hG)","Full9 call");
    includes(d.proof,"physical000_ten_nine_profile u L hu (two_le L hL) hu0 hcU hcV hcR hG hG1","Full10 call");
    includes(d.proof,"obtain ⟨_, _, _, hBackU2, hBackV2, hBackR2, hLowU2, hLowV2, hLowR2⟩ := hPorts","Port order");
    const ports=parse(ps,"physical000_ten_nine_profile");
    includes(ports.result,"carry u (L - 2) = 0 ∧ carry v (L - 2) = 0 ∧ carry r (L - 2) = 1 ∧ carry u 2 = 0 ∧ carry v 2 = 1 ∧ carry r 2 = 0","Supplier six ports");
    for(const t of ["let v := nextColumns u L","let r := nextColumns v L","let g := nextColumns r L","change carry v L = 0 at hcV","change carry r L = 0 at hcR"])includes(d.proof,t,"SAME alias "+t);
    return {parent_calls:[9,10],reflected_two:[0,0,1],ordinary_two:[0,1,0],witness_reselection:false};
  });
  check("foundation_interfaces_and_all_indexed_applications",()=>{
    const fs=get("foundation");
    for(const [name,expected]of Object.entries(map.foundation_interfaces)){
      const found=parse(fs,name);eq(norm("theorem "+name+" "+found.type),norm(expected),"Foundation interface "+name);}
    eq(count(d.proof,/\bfolded_carry_transition\b/g),3,"Three folded transitions");
    eq(count(d.proof,/\bnext_column_no_overflow\b/g),3,"Three emissions");
    eq(count(d.proof,/\bcarry_bounded\b/g),3,"Three inward carry bounds");
    eq(count(d.proof,/\badmissible_next\b/g),2,"Two admissibility transfers");
    for(const q of ["u","v","r"]){const h=q==="u"?"hu":q==="v"?"hv":"hr",cap=q.toUpperCase();
      includes(d.proof,"(folded_carry_transition "+q+" L 2 h2 "+h+".2.2.2.1).2","Folded exact "+q);
      includes(d.proof,"next_column_no_overflow "+q+" L 2 h2 "+h+".2.2.2.1 hc"+cap,"Emission exact "+q);
      includes(d.proof,"carry_bounded "+q+" L "+h+".2.2.1 (L - 3) (Nat.sub_le L 3)","Bound exact "+q);}
    includes(d.proof,"simpa only [nextWidth, hcU, if_true] using admissible_next u L hu","V width");
    includes(d.proof,"simpa only [nextWidth, hcV, if_true] using admissible_next v L hv","R width");
    includes(d.proof,"have h2 : 2 < L := two_lt L hL","Exact physical index");
    return {physical_index:2,inward_index:"L-3",folded:3,emissions:3,bounds:3,admissible_transports:2,L3_retained:true};
  });
  check("exact_third_equations_and_scalar_field_assembly",()=>{
    for(const t of [
      "have hU : 0 = (u 2 + carry u (L - 3)) / 10",
      "have hV : 0 = (v 2 + carry v (L - 3)) / 10",
      "have hR : 1 = (r 2 + carry r (L - 3)) / 10",
      "have hLowU3 : carry u 3 = u 2 / 10",
      "have hLowV3 : carry v 3 = (v 2 + 1) / 10",
      "have hLowR3 : carry r 3 = r 2 / 10",
      "have hUV : v 2 + 10 * (u 2 / 10) = 2 * u 2 + carry u (L - 3)",
      "have hVR : r 2 + 10 * ((v 2 + 1) / 10) = 2 * v 2 + 1 + carry v (L - 3)",
      "have hRG : g 2 + 10 * (r 2 / 10 + 1) = 2 * r 2 + carry r (L - 3)",
      "⟨hu.2.2.1 2 h2, hx, hy, hz, hU, hV, hR, hUV, hVR, hRG⟩"
    ])includes(d.proof,t,"Required third field "+t);
    for(const q of ["U","V","R"]){
      includes(d.proof,"simpa only [third_sub L, hBack"+q+"2] using hFold"+q,"Reflected substitution "+q);
      includes(d.proof,"simpa only [third_sub L, hLow"+q+"3, hBack"+q+"2, hLow"+q+"2, Nat.add_zero] using hEmission"+q,"Emission substitution "+q);}
    const def=ss.slice(ss.indexOf("def ThirdProfiles"),ss.indexOf("private theorem"));
    for(const t of ["a ≤ 18 ∧ x ≤ 1 ∧ y ≤ 1 ∧ z ≤ 1","0 = (a + x) / 10","0 = (b + y) / 10","1 = (c + z) / 10","b + 10 * (a / 10) = 2 * a + x","c + 10 * ((b + 1) / 10) = 2 * b + 1 + y","d + 10 * (c / 10 + 1) = 2 * c + z"])includes(def,t,"Exact scalar contract");
    return {scalar_fields:10,quotients:3,emissions:3,current_V_low_one_preserved:true,reflected_R_one_preserved:true};
  });
  check("complete_scalar_results_and_conditional_retention",()=>{
    const first=outer(d.result),second=outer(first.rest.slice(1).trim());
    eq(second.rest,"","No omitted trailing public result");
    const expected=lets+"ThirdProfiles "+seven+" ∧ ("+subst(bounds.result)+") ∧ (u 2 ≠ 2 → u 2 ≠ 3 → "+subst(conditional.result)+")";
    eq(norm(second.inner),norm(expected),"Complete scalar/profile/bounds/conditional result");
    includes(d.proof,"third_profile_bounds "+seven+" hP","Exact scalar8 operands");
    includes(d.proof,"fun hn2 hn3 => after_two_small_prefix_exclusions "+seven+" hP hn2 hn3","Exact scalar10 operands under returned conditions");
    return {scalar_calls:[8,10],unconditional_bounds:"2<=U2<=4,G2<=17",two_exclusions:"RETURNED_ONLY",both_profile_branches:true,all_five_G_outputs:true};
  });
  check("complete_imported_audits10_11_12",()=>{
    const A=audits(a);eq(A.length,3,"Three complete audits");
    eq(JSON.stringify(A.map(x=>x.args.length)),JSON.stringify([10,11,12]),"Audit argument counts");
    eq(norm(A[0].header),norm(d.header),"Full10 audit header");eq(norm(A[0].result),norm(d.result),"Full10 complete audit result");
    eq(norm(A[1].header),norm(d.header+" (hn2 : u 2 ≠ 2)"),"Full11 header");
    eq(norm(A[2].header),norm(d.header+" (hn2 : u 2 ≠ 2) (hn3 : u 2 ≠ 3)"),"Full12 header");
    eq(norm(A[1].result),norm(lets+"u 2 ≠ 3 → "+subst(conditional.result)),"Full11 returned final exclusion");
    eq(norm(A[2].result),norm(lets+subst(conditional.result)),"Full12 correlated result");
    for(let i=0;i<3;i++){eq(norm(A[i].proof),norm(map.audit[i].application),"Audit complete application "+i);must(balanced(A[i].header)&&balanced(A[i].result),"Balanced audit "+i);}
    eq(count(a,/^#print axioms /gm),1,"One public axiom query");
    includes(a,"#print axioms P196.Direct196Nongrowth.Earlier000TenNineThirdColumn.physical000_ten_nine_third_profiles","Public axiom endpoint");
    return {full_arities:[10,11,12],complete_types:true,partial_condition_audited:true};
  });
  check("three_small_helpers_and_creation_history",()=>{
    const names=[...s.matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
    eq(JSON.stringify(names),JSON.stringify(["two_le","two_lt","third_sub"]),"Exact three helpers");
    for(const [name,type]of [["two_le","(L : Nat) (hL : 3 ≤ L) : 2 ≤ L"],["two_lt","(L : Nat) (hL : 3 ≤ L) : 2 < L"],["third_sub","(L : Nat) : L - 1 - 2 = L - 3"]])eq(norm(parse(s,name).type),norm(type),"Helper type "+name);
    must(!/\b(omega|norm_num|interval_cases|native_decide|by_contra)\b/.test(d.proof),"Public assembly solver-free");
    must(!/\b(sorry|admit|native_decide|norm_num|interval_cases|by_contra)\b/.test(s),"No forbidden proof escape/unavailable tactic");
    const C=J("construction");eq(JSON.stringify(C.counts),JSON.stringify({files:2,stages:2,positions:2,whole_bodies:3}),"Creation2/2/2/3");
    for(const stage of C.stages){
      const before=C.bodies.find(x=>x.computed_git_blob===stage.before.computed_git_blob);
      const after=C.bodies.find(x=>x.computed_git_blob===stage.after.computed_git_blob);
      must(before&&after,"Complete creation bodies");
      const sp=stage.span;
      eq(before.body.slice(sp.offset,sp.offset+sp.deleted.length),sp.deleted,"Forward deleted text");
      eq(before.body.slice(0,sp.offset)+sp.inserted+before.body.slice(sp.offset+sp.deleted.length),after.body,"Forward creation");
      eq(after.body.slice(sp.offset,sp.offset+sp.inserted.length),sp.inserted,"Reverse inserted text");
      eq(after.body.slice(0,sp.offset)+sp.deleted+after.body.slice(sp.offset+sp.inserted.length),before.body,"Reverse creation");}
    const H=J("author_history");eq(H.source_changes_after_first,0,"No source post-first edit");eq(H.audit_changes_after_first,0,"No audit post-first edit");
    eq(H.failed_locator_read.original,"a9c81974e91cf5a37b00334a0ef25e9e63cd3a1c7","Failed original locator retained");
    eq(H.failed_locator_read.corrected,"a9c81974e91cf5a37b00334a0ef25e9e63cd3a1c","Corrected locator retained");
    return {private_helpers:3,max_Nat_values:1,creation:[2,2,2,3],post_first_edits:0,failed_locator_history_preserved:true};
  });
  check("qualified_author_receipts_late_parent_peer_and_manual_scope",()=>{
    const AC=J("author_checks");eq(AC.invocation,1,"Author first invocation");eq(AC.total,8,"Author total8");eq(AC.passed,8,"Author8 firstPASS");must(Array.isArray(AC.failed)&&AC.failed.length===0,"Author no failed observations");
    eq(J("parent_peer_review").status,"PASS_SOURCE_ONLY_NO_SELECTED_CORRECTION","Existing second peer");
    eq(J("scalar_peer_review").status,"PASS_SOURCE_ONLY_NO_SELECTED_CORRECTION","Existing scalar peer");
    eq(B.parent_peer_index.record.computed_git_blob,"e2e5b19407feb5822653710e48e2f5c3a3fd0146","External late second peer");
    eq(B.scalar_peer_index.record.computed_git_blob,"a9c81974e91cf5a37b00334a0ef25e9e63cd3a1c","Existing scalar peer index");
    eq(manual.topics.length,17,"Complete manual17 topics");eq(manual.status,"MANUAL_SOURCE_API_REVIEW_COMPLETE_NO_CONCRETE_DEFECT","Manual status");
    eq(I.source_status,"UNCOMPILED_SOURCE_ONLY","No native inference");
    for(const [k,v]of Object.entries(I.restrictions))eq(v,0,"No prohibited execution "+k);
    return {author_first:"8/8 retained without replay",late_second_peer:"9/9 externally joined",existing_scalar_peer:"7/7 reused",manual_topics:17,new_native_calls:0,source_only:true};
  });
  const failed=observations.filter(x=>!x.pass);
  return {schema:"P196Earlier000PhysicalThirdPeer436SourceChecks/v1",status:failed.length?"FAIL_SOURCE_OBSERVATION":"PASS_SOURCE_ONLY",invocation:1,total:observations.length,passed:observations.length-failed.length,failed,observations,native:0,provider_replay:0,author_replay:0,scalar_enumeration:0};
}

