function validate(input,H){
 const checks=[],check=(name,ok)=>checks.push({name,pass:Boolean(ok)});
 const p=input.author,s=p["RootEightThirteenTwelveSixteenNextHead.lean"],sup=input.support,b=input.bindings,si=H.inspectLeanSource(s);
 for(const r of input.author_rows){check("author_sha:"+r.path,H.sha256(p[r.path])===r.sha256);check("author_size:"+r.path,H.utf8(p[r.path]).length===r.utf8_bytes);}
 for(const r of input.support_rows){check("support_sha:"+r.path,H.sha256(sup[r.path])===r.sha256);check("support_size:"+r.path,H.utf8(sup[r.path]).length===r.utf8_bytes);}
 check("actual14tree",input.actual_rows.length===14&&input.actual_rows.every(r=>r.exact&&r.sha256===H.sha256(p[r.path])&&r.actual_tree_size===H.utf8(p[r.path]).length));
 const core=JSON.parse(p["accepted501_core.json"]);check("accepted501_context",core.pairs.length===501&&H.sha256(p["accepted501_core.json"])===b.accepted_context.core_sha256);
 for(const r of b.accepted_api_tuples)check("accepted_tuple:"+r.module,JSON.stringify(core.pairs.find(x=>x.module===r.module))===JSON.stringify(r));
 check("direct_imports",JSON.stringify(si.imports)===JSON.stringify(b.direct_pending_sources.map(x=>x.module)));
 for(const r of b.direct_pending_sources)check("pending_source:"+r.module,H.sha256(p[r.path])===r.sha256&&r.native_gate==="PENDING");
 const all={...p,...Object.fromEntries(Object.entries(sup).map(([k,v])=>["review_support/"+k,v]))};
 for(const r of b.complete_contracts){const d=H.inspectLeanSource(all[r.path]).declarations[r.name];check("full_api:"+r.name,d&&d.header===r.header&&H.sha256(all[r.path])===r.source_sha256);}
 const old=b.parent_physical_header.replace("returning_phase10_twelve_one_late_head_correlations","returning_phase10_twelve_one_sixteen_next_head").replace(/\s*:=\s*$/,"");
 check("literal70field_header_prefix",b.current_physical_header.startsWith(old));
 const parent=p["support/RootEightThirteenTwelveLateHeadCorrelations.lean"];
 const pa=parent.lastIndexOf("  exact ⟨hold,"),pb=parent.indexOf("⟩",pa),pn=parent.slice(pa+9,pb).split(",").map(x=>x.trim()).filter(Boolean);
 const ca=s.lastIndexOf("  exact ⟨hold,"),cb=s.indexOf("⟩",ca),cn=s.slice(ca+9,cb).split(",").map(x=>x.trim()).filter(Boolean);
 check("exact70_constructor_prefix",pn.length===70&&cn.length===71&&JSON.stringify(pn)===JSON.stringify(cn.slice(0,70))&&cn[70]==="hsixteen");
 const o=b.opening_projection;check("exact123_opening_projection",o.producer_fields.length===123&&JSON.stringify(o.producer_fields)===JSON.stringify(o.consumer_fields.map(x=>x.slice(1))));
 for(const[n,i]of Object.entries(o.bound_argument_positions_zero_based))check("opening_argument:"+n,o.consumer_fields[i]===n);
 const needs=[
 ["same_opening_word","returning_phase0_seven_thirteen_twelve_complete_front Q h F hrow7"],
 ["exact_phase6_arguments","oK F on ohK ohF7 ohn ohnext h16"],
 ["phase6_actual_ports","obtain ⟨_,L,_,_,_,_,_,hr,hne⟩ := hs"],
 ["raw_nonempty_H","(hHne : F.tail≠[])"],
 ["raw_actual_H_reverse0","(hHr : exitCarry F.tail.reverse 0=0)"],
 ["raw_full_aligned_E","(hEfull : E=N152CarrySeparation.NeutralRunInverse.aligned F 1 0++[8])"],
 ["raw_full_phase8","(hfull : phase8Residual E 0 6=D++[16])"],
 ["raw_actual_D_reverse1","(hDr : exitCarry D.tail.reverse 1=1)"],
 ["neutral_low1_terminal16","phase8Residual G 1 13=L++[16]"],
 ["actual_M_carry","let c := exitCarry M.reverse 0"],
 ["actual_K_carry","let q := exitCarry K.reverse 0"],
 ["actual_N_carry","let e := exitCarry N.reverse 1"],
 ["true_forward_low","aligned M ((h+1)/10) 0++[8]"],
 ["physical_true_word","have hrow7 : Q 7=8::13::12::F"],
 ["same_B_parent","Q h R z hz hrow10 V B htrace"],
 ["private_macro_arguments","ffba_sixteen_next_phase8_cons G 13 0 6"]
 ];
 for(const[n,t]of needs)check(n,s.includes(t));
 const rows=["2,0,5,0,9","2,1,6,0,10","3,0,7,0,11","3,1,8,0,12","6,1,14,1,9","7,0,15,1,10","7,1,16,1,11","8,0,17,1,12","8,1,18,1,13"];
 const a=s.indexOf("abbrev NineNextRows"),z=s.indexOf("\nprivate theorem scalar_next_rows",a),body=s.slice(a,z).replace(/\s+/g,"");
 for(const row of rows){const[h,c,g,k,j]=row.split(",");check("exact_correlated_row:"+row,body.includes("(h="+h+"∧c="+c+"∧g="+g+"∧k="+k+"∧j="+j+")"));}
 check("two_endpoint_audits",si.audits.length===2&&Object.keys(si.declarations).length===4);
 check("no_untrusted_proof_shortcuts",!/\b(?:sorry|admit|native_decide|run_tac|evalTactic|by_contra)\b/.test(s));
 check("no_procedure_name_in_rw",!/(?:rw|rewrite)\s*\[[^\]]*Nat\.reduce/s.test(s));
 check("no_heartbeat_increase",s.includes("set_option maxHeartbeats 4000000")&&s.includes("set_option maxRecDepth 10000"));
 return {schema:"p196-independent-source-data-checks/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,proof_execution:false,numeric_enumeration:false};
}