"use strict";
function checkTask52(input,H,U){
 const checks=[],check=(id,p)=>checks.push({id,pass:Boolean(p)}),eq=(a,b)=>JSON.stringify(U.stable(a))===JSON.stringify(U.stable(b)),J=k=>JSON.parse(input.texts[k]),F=input.texts,S=F.source,A=F.audit,api=J("api"),ext=J("extension"),donors=J("donors"),res=J("residuals"),status=J("status");
 const module="P196.Actual196NongrowthAdjacency.TenFourSixFifteenReturnFrontier",names=["actual196_ten_four_six_fifteen_incoming","actual196_ten_four_six_fifteen_width_lower","actual196_ten_four_six_fourteen_sixteen_closed_return","actual196_ten_four_seven_nine_closed_low_second_frontier"],endpoints=names.map(n=>module+"."+n),rawLengths=[1781,299,3822,9032],counts=[15,15,11,9],E=U.extractNative119(S,A,module);
 check("source.actual-core",input.source_core==="8cb2f801375f53ad92a622b5cbfb63a140a8a426"&&input.metadata.source.sha===input.source_core);
 check("source.exact-source-pin",eq(H(S),{bytes:51075,sha256:"00c47d6d67e8953395a6776af78dfa197dd802e5774aef4be7d7d6d6f075a5c3",git_blob:"4844592183b4206283389d7b0cad8a7f6f98e574"}));
 check("source.exact-audit-pin",eq(H(A),{bytes:16372,sha256:"84dcf59cb7e53219e37f361e83c4badabab71a111ffdf3cce2372c2d5c221350",git_blob:"fc7448781659bd588f521244677f49f1e31ee35a"}));
 check("source.four-imports",eq([...S.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier","P196.Actual196NongrowthAdjacency.TenThirteenSixFifteenTerminalCut"]));
 check("audit.only-target-import",eq([...A.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[module]));
 check("source.strict-options",S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false")&&A.includes("set_option autoImplicit false")&&A.includes("set_option Elab.async false"));
 check("source.no-known-forbidden-admissions",!/\b(sorry|admit|native_decide|by_contra|norm_num)\b/.test(S)&&!/^axiom\b/m.test(S)&&!/^opaque\b/m.test(S));
 check("source.declaration-boundary",E.public_names.length===4&&E.private_names.length===31&&Object.keys(E.blocks).length===35&&E.example_count===4);
 check("source.exact-endpoints",eq(Object.keys(E.raw_public_types),endpoints)&&eq(api.endpoints,endpoints));
 for(const [i,e]of endpoints.entries()){
  check("api.raw-length."+i,H(E.raw_public_types[e]).bytes===rawLengths[i]);
  check("api.raw-source-audit."+i,E.raw_public_types[e]===E.raw_expanded_types[e]);
  check("api.full-source-audit."+i,E.full_public_types[e]===E.full_expanded_types[e]);
  for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])check("api.map."+key+"."+i,api[key][e]===E[key][e]);
  check("api.raw-pin."+i,eq(api.raw_type_pins[e],H(E.raw_public_types[e])));
  check("api.full-pin."+i,eq(api.full_type_pins[e],H(E.full_public_types[e])));
  check("api.caller-count."+i,E.explicit_argument_counts[e]===counts[i]&&api.explicit_argument_counts[e]===counts[i]);
  check("api.caller-order."+i,eq(E.calls[e].args,E.argument_order[e])&&eq(api.argument_order[e],E.argument_order[e]));
  const command="#print axioms "+e;
  check("api.source-print."+i,S.split("\n").filter(x=>x===command).length===1);
  check("api.audit-print."+i,A.split("\n").filter(x=>x===command).length===1);
 }
 check("api.numeric-four",api.explicit_imported_types===4&&api.full_type_count===4&&api.full_endpoint_count===4);
 check("api.complete-maps",["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(k=>eq(Object.keys(api[k]),endpoints)));
 check("api.original-author-source-only",api.native_acceptance===false&&api.independent_review_pending===true);
 const parents={};
 for(const [p,m]of [["parent44","TenFourSevenNineReturnFrontier"],["parent49","TenThirteenSixFifteenTerminalCut"]]){
  const pe=U.extractNative119(F[p+"_source"],F[p+"_audit"],"P196.Actual196NongrowthAdjacency."+m),pa=J(p+"_api"),pr=J(p+"_review");parents[p]=pe;
  check(p+".review-status",pr.schema==="p196-independent-source-api-review-v1"&&pr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&pr.native_acceptance===false&&pr.checks_failed===0);
  check(p+".actual-reviewed-source",pr.reviewed_commit===input.origins[p+"_source"].commit&&pr.source.commit===input.origins[p+"_source"].commit&&pr.source.path===input.origins[p+"_source"].path);
  check(p+".complete-source-audit",["bytes","sha256","git_blob"].every(k=>pr.source[k]===H(F[p+"_source"])[k]&&pr.audit[k]===H(F[p+"_audit"])[k]));
  for(const ep of Object.keys(pe.raw_public_types)){
   for(const key of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"])check(p+".map."+ep+"."+key,pa[key][ep]===pe[key][ep]&&pr[key][ep]===pe[key][ep]);
  }
 }
 check("donors.exact-eighteen",donors.declarations.length===18&&donors.literal_declaration_count===18&&new Set(donors.declarations.map(x=>x.name)).size===18);
 for(const d of donors.declarations){
  check("donor.body."+d.name,E.blocks[d.name]===parents.parent44.blocks[d.name]&&E.blocks[d.name]===d.body);
  check("donor.pin."+d.name,eq(H(E.blocks[d.name]),d.pin));
  check("donor.origin."+d.name,d.source_commit===input.origins.parent44_source.commit&&d.source_path===input.origins.parent44_source.path);
 }
 check("new.exact-seventeen",input.new_declarations.length===17&&input.new_declarations.every(x=>!donors.declarations.some(d=>d.name===x.name)));
 for(const d of input.new_declarations)check("new.whole-reviewed-body."+d.name,typeof E.blocks[d.name]==="string"&&eq(H(E.blocks[d.name]),d.pin));
 const norm=s=>s.replace(/\s+/g," ").trim(),has=(name,parts)=>{const b=norm(E.blocks[name]);for(const [i,p]of parts.entries())check("proof."+name+"."+i,b.includes(norm(p)));};
 has("growing_ten_four_six_fifteen_third_scalar",["a = (x+h)/10","6+9*b = (x+1)%10+(14+a)%10","b = 0 ∧ x = 1+9*a","rcases haCases with rfl | rfl <;> rcases hbCases with rfl | rfl"]);
 has("growing_ten_four_six_terminal_fourth_scalar",["v = (x+t)/10","5+2*e+9*c = (x+a)%10+(1+9*a+v)%10","c = 0 ∧ x = 4+2*e+9*v","rcases hcCases with rfl | rfl"]);
 has("ng_zero_zero_six_fifteen",["NgCell x 0 0 (6+9*b) l h","x = 3+4*b ∧ l = 0 ∧ h = b"]);
 has("ng_zero_bit_terminal_fourth",["NgCell x 0 b (5+2*e+9*c) l h","x = 2+10*b+e+5*c ∧ l = b ∧ h = 1-c"]);
 has("ng_one_zero_three_seven",["NgCell x 1 0 (3+4*b) l h","x = 1+2*b ∧ l = 0 ∧ h = 0"]);
 has("ng_zero_zero_seven_seventeen",["NgCell x 0 0 (7+10*b+e) l h","x = 3+5*b+e ∧ l = 0 ∧ h = 1-e"]);
 has("ng_one_one_three_four",["NgCell x 1 1 (3+e) l h","x = 11 ∧ l = 1 ∧ h = e"]);
 has("ten_four_six_growing_source_width_seven",["L = 4 ∨ L = 5 ∨ L = 6","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2"]);
 has("incoming_ten_four_six_fifteen_growing_profile",["[9,14,1+9*a,4+2*e+9*v]","[0,0,1,a,v]","[1,1,a,v,t]","(L = 7 → v = 0)","ha.2.2.2.2 3","high_transition p L 2","high_transition p L 3"]);
 has("incoming_ten_four_six_fifteen_nongrowing_profile",["[5,2,3+4*b,2+10*b+e+5*c]","[0,0,0,0,b]","[0,0,0,b,1-c]","ng_cell p L 3 0 b"]);
 has("incoming_five_two_three_seven_high_fourth_profile",["five_two_forces_nongrowing p L ha hL h0 h1","[2,11,1+2*b,3+5*b+e]","[0,0,1,0,0]","[0,1,0,0,1-e]"]);
 has("incoming_two_eleven_one_three_four_profile",["two_eleven_small_third_forces_nongrowing p L 1","[1,5,10,11]","[0,0,0,1,1]","[0,0,1,1,e]"]);
 has(names[0],["actual_predecessor k W d hk hcanon hW","hcanP,ha,hL,hnext,hjoin","by_cases hng","L = W","L+1 = W"]);
 has("actual_ten_four_six_high_fourth_three_ng",["actual196_ten_four_six_fifteen_incoming k W d 0 e 1","[5,2,3,7+e]","[2,11,1,3+e]","[1,5,10,11]","actual_predecessor (k-1) W p1","actual_predecessor ((k-1)-1) W q1","have hc0 : (1 : Nat) = 0"]);
 has(names[1],["W = 5 ∨ W = 6 ∨ W = 7","haD.2.2.2.1 1","haD.2.2.2.1 2","have hc1 : c = 1","actual_ten_four_six_high_fourth_three_ng","have he1 : e = 1","haQ.2.2.2.2 3","have hbzero : b = 0"]);
 has(names[2],["actual_ten_four_six_high_fourth_three_ng","(((k-1)-1)-1) W r1 0","((((k-1)-1)-1)-1) (W-1) s1 b2 0 c2","actual196_ten_thirteen_six_fifteen_family_impossible","actual196_ten_four_six_fifteen_width_lower","have hW9 : 9 ≤ W","hnextS,hjoinS,hpreS',hlowS,hhighS,hboundary,ha0"]);
 has(names[3],["actual196_ten_four_seven_nine_low_second_frontier","hNG hngP e he h3P","hterminal","((((k-1)-1)-1)-1) (W-1) s b e c","intro hb0 hc1","((((k-1)-1)-1)-1) (W-1) s e he"]);
 const parentRaw=parents.parent49.raw_public_types[ext.parent_endpoint],currentRaw=E.raw_public_types[ext.current_endpoint],frame=ext.frame;
 check("extension.actual-parent",ext.parent_source===input.origins.parent49_source.commit&&ext.parent_genuine===input.origins.parent49_review.commit);
 check("extension.complete-types",ext.parent_raw_type===parentRaw&&ext.current_raw_type===currentRaw);
 check("extension.4596-plus-4436",H(parentRaw).bytes===4596&&H(currentRaw).bytes===9032&&H(currentRaw).bytes-H(parentRaw).bytes===4436);
 check("extension.unique-frame",frame.count===1&&parentRaw.split(frame.before).length===2&&currentRaw.split(frame.after).length===2);
 check("extension.full-forward-inverse",parentRaw.replace(frame.before,frame.after)===currentRaw&&currentRaw.replace(frame.after,frame.before)===parentRaw);
 const closed=E.raw_public_types[endpoints[2]],tail=closed.slice(closed.indexOf(":\n")+2).trim(),transport=tail.replace(/\bk\b/g,"((((k-1)-1)-1)-1)").replace(/\bW\b/g,"(W-1)").replace(/\bd\b/g,"s"),expected=frame.before.slice(0,-2)+" ∧ 8 ≤ W-1 ∧\n        (b = 0 → c = 1 →\n          ("+transport+"))))";
 check("extension.independent-full-instantiation",expected===frame.after);
 check("extension.same-original-e",ext.original_e_preserved===true&&ext.new_return_parameter_e===0&&ext.return_branch_guard==="b = 0 → c = 1");
 check("residual.exact-guard",res.proved_in_source.guarded_closed_return.guard==="b = 0 ∧ c = 1");
 check("residual.two-open-arms",res.remaining_branches.length===2&&res.remaining_branches.every(x=>x.status==="OPEN_ACTUAL_PREDECESSOR_OBLIGATION"));
 check("status.no-native-or-global-claim",status.native_acceptance===false&&status.global_exclusion_claimed===false&&status.remaining_branches_explicit===true);
 check("review.no-enumeration",input.scalar_diagnostics_executed===false&&input.old_proof_suites_executed===false&&input.native_processes===0);
 return {schema:"p196-native117-task52-independent-source-checks-v1",source_core:input.source_core,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,scalar_diagnostics_executed:false,old_proof_suites_executed:false,native_processes:0,original_requests:0};
}
module.exports={checkTask52};
