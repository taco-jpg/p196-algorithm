
function checkSmall60Decomposition(input){
 const {H,U,T}=new Function(input.engine+input.parser+"return{H,U,T};")(),checks=[];
 const ck=(name,ok,detail={})=>{if(!ok)throw Error(name+" "+JSON.stringify(detail));checks.push({name,pass:true,...detail});};
 const compact=s=>s.replace(/\s+/g,"");
 for(const[key,pin]of [["source",input.source_pin],["audit",input.audit_pin],["old_source",input.old_source_pin],["helpers",input.helpers_pin]]){const p=H.textPin(input[key]);for(const k of ["bytes","sha256","git_blob"])ck(key+"."+k,p[k]===pin[k]);}
 const endpoints=["high_seventeen_one_five_two_small","high_seventeen_one_five_two_small_ports"];
 for(const n of endpoints){const a=U.signature(input.source,n),b=U.signature(input.old_source,n);ck(n+".full30",a.names.length===30&&b.names.length===30);ck(n+".literal_declaration",U.decl(input.source,n)===U.decl(input.old_source,n));ck(n+".audit_full_application",input.audit.includes("exact P196.Direct196Nongrowth.HighSeventeenOneFiveTwoSmall."+n+" "+a.names.join(" ")));ck(n+".strict_room",a.header.includes("(hRoom : i+3<N)"));}
 const oldNames=["back_bit","growing_balance","nongrowing_balance","column_constraints","narrow_matched_ten","narrow_nine_map"];
 for(const n of oldNames)ck(n+".literal_old_private",U.decl(input.source,n)===U.decl(input.old_source,n));
 const newNames=[...input.helpers.matchAll(/private theorem ([A-Za-z0-9_]+)/g)].map(m=>m[1]);
 ck("thirteen_new_helpers",newNames.length===13);
 for(const n of newNames)ck(n+".exact_helper_body",U.decl(input.source,n)===U.decl(input.helpers,n));
 const d=input.delta;
 ck("exact_old_core",U.decl(input.old_source,"high_seventeen_one_five_two_small_core")===d.old_core);
 ck("new_core_full_statement",U.signature(input.source,"high_seventeen_one_five_two_small_core").header===U.signature(input.old_source,"high_seventeen_one_five_two_small_core").header);
 ck("whole_source_inverse",input.source.replace(input.helpers+"\n"+d.new_core,d.old_core).replace(d.new_note,d.old_note)===input.old_source);
 const core=U.decl(input.source,"high_seventeen_one_five_two_small_core"),body=core.slice(core.indexOf(":= by")+5);
 ck("core_no_omega",!/\bomega\b/.test(body));
 ck("no_forbidden_declaration",!/\b(sorry|admit|native_decide|implemented_by|unsafe)\b/.test(input.source)&&!/(^|\n)\s*axiom\b/.test(input.source));
 ck("literal_audit",input.audit===input.old_audit);
 ck("same_imports",input.source.match(/^import .+$/gm).join("\n")===input.old_source.match(/^import .+$/gm).join("\n"));
 ck("same_execution_options",input.source.match(/^set_option .+$/gm).join("\n")===input.old_source.match(/^set_option .+$/gm).join("\n"));
 ck("old_review_reuse",input.previous_review==="af4e6ce6cc0c52d1ee6ddd8ec7863052c175c487");
 for(const[have,helper,idx,next]of [["hCurrentPorts","narrow_five_current_ports","i","(i+1)"],["hNextPorts","narrow_two_next_ports","(i+1)","(i+2)"]]){
  const vars=["k","j","c","b","kn","jn","cn","bn","kb","jb","cb","bb"];
  const terms=["k","j","c","b"].map(v=>v+" "+idx).concat(["k","j","c","b"].map(v=>"carry "+v+" "+next),["k","j","c","b"].map(v=>"backCarry "+v+" (N+1) "+next));
  const sub=Object.fromEntries(vars.map((v,i)=>[v,terms[i]]));
  const target=U.replaceNames(U.signature(input.helpers,helper).returnType,sub);
  const m=body.match(new RegExp("have "+have+"\\s*:\\s*([\\s\\S]*?) := by"));
  ck(have+".exact_scalar_conclusion",!!m&&compact(m[1])===compact(target));
  ck(have+".complete_ordered_twelve_arguments",body.includes("apply "+helper+" "+terms.map(t=>"("+t+")").join(" ")));
 }
 const constructions=[
 ["previous_column_index","rw [hPred] at hMPrevious"],
 ["current_phase_derived","hCurrentPorts.1] using hMMap"],
 ["next_phase_derived","hNextPorts.1] using hMGNext"],
 ["current_matched_parameters","(backCarry m N (i-1)) (m i) (carry m (i+1))"],
 ["next_matched_parameters","(m (i+1)) (carry m (i+2)) (backCarry m N (i+1)) (backCarry m N (i+2)) hMMatched"],
 ["carry_zero_transitive","hMNextMatched.2.trans hMPreviousZero.2"],
 ["same_imported_ray","m k N (i+3) hm hk hMG hMK hRoom"],
 ["ray_matched_phase","hMAfterNine.1 hKAfterNine hMNine.2.1 hMAfterNine.2.2 hKBackAfter"],
 ["exact_exported_ports","hNextPorts.2.2.2.2⟩"],
 ["right_room_last","(hMK (i+1+1) hILast) hILast hMNextBound"],
 ["right_room_after","(hMK (i+2+1) hRoom) hRoom hMAtLastBound"]
 ];
 for(const[n,t]of constructions)ck(n,body.includes(t));
 ck("matched_bound_two_calls",(body.match(/OlderHighAdjacentBounds\.growing_next_bound_of_matched_previous/g)||[]).length===2);
 ck("strict_three_column_supplier_one_call",(body.match(/ThreeNongrowingHighZeroZeroBound\.three_nongrowing_high_zero_zero_bound/g)||[]).length===1);
 ck("matched_ray_one_call",(body.match(/GrowingMatchedNineFiniteRay\.growing_matched_nine_ray_impossible/g)||[]).length===1);
 ck("linear_thirteen",input.linear_summary.implications===13);
 ck("linear_896",input.linear_summary.checks===896);
 ck("linear_all_pass",input.linear_summary.all_pass===true);
 ck("linear_source_exact",input.linear_input.provenance.source_draft.git_blob===input.helpers_pin.git_blob);
 ck("resource_scope_same",input.scope.remaining_active===138.33003082700088&&input.scope.remaining_cleanup===4.982564648998959&&input.scope.no_reset===true);
 return {schema:"p196-small60-decomposition-author-report-v1",status:"PASS_SOURCE_STRUCTURE_AND_SEPARATELY_VERIFIED_SCALAR_IMPLICATIONS_NOT_NATIVE",checks,check_count:checks.length,source:input.source_pin,audit:input.audit_pin,linear:input.linear_summary,prior_review_reused:input.previous_review,public_arities:[30,30],new_helpers:13,core_omega:0,whole_inverse:true,diagnostic_qualification:"RSS failure has empty logs; exact stalled declaration unknown. This is a static proof decomposition, no cause or native success claim.",scope:input.scope,native:0,P196:"UNDECIDED"};
}
