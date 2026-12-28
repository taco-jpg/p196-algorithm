function checkTask49Source(I,H){
 const C=[],ck=(name,pass)=>C.push({name,pass:pass===true});
 const norm=v=>Array.isArray(v)?v.map(norm):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,norm(v[k])])):v;
 const eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
 const s=I.source,a=I.audit,p=I.provenance,api=I.api,ext=I.extension;
 const module="P196.Actual196NongrowthAdjacency.TenThirteenSixFifteenTerminalCut";
 const ds=[...s.matchAll(/^theorem (\w+)/gm)].map(m=>{const at=m.index+m[0].length;return {name:m[1],ep:module+"."+m[1],raw:s.slice(at,s.indexOf(":= by",at))};});
 const audits=[...a.matchAll(/^example/gm)].map(m=>{const at=m.index+m[0].length;return a.slice(at,a.indexOf(":= by",at));});
 ck("source_current_pin",eq(H(s),I.source_pin));
 ck("audit_current_pin",eq(H(a),I.audit_pin));
 ck("exact_two_public_endpoints",ds.length===2&&eq(ds.map(x=>x.ep),api.endpoints));
 ck("two_explicit_examples",audits.length===2);
 ck("current_three_imports",eq(s.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier"]));
 ck("no_proof_escape",!/(?:\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|\bnative_decide\b|implemented_by|#eval)/.test(s+a));
 const orders=[["k","W","d","b","e","c","hb","he","hc","hcanon","hW","h0","h1","h2","h3"],["k","W","d","hcanon","hW","h0","h1","h2","h3"]];
 for(let i=0;i<2;i++){const d=ds[i],ep=d.ep;
  ck("same_raw_audit:"+d.name,d.raw===audits[i]);
  ck("full_public_map:"+d.name,api.full_public_types[ep]===d.raw.trim());
  ck("full_imported_map:"+d.name,api.full_expanded_types[ep]===audits[i].trim());
  ck("raw_public_map:"+d.name,api.raw_public_types[ep]===d.raw);
  ck("raw_imported_map:"+d.name,api.raw_expanded_types[ep]===audits[i]);
  ck("complete_caller_order:"+d.name,eq(api.argument_order[ep],orders[i])&&api.explicit_argument_counts[ep]===orders[i].length);
  ck("exact_imported_application:"+d.name,new RegExp("exact "+ep.replaceAll(".","\\.")+"\\s+"+orders[i].join("\\s+")+"(?:\\s|$)").test(a));
  ck("source_axiom_audit:"+d.name,s.includes("#print axioms "+ep));
  ck("imported_axiom_audit:"+d.name,a.includes("#print axioms "+ep));
 }
 ck("numeric_imported_count",api.explicit_imported_types===2);
 ck("35_declarations",[...s.matchAll(/^(?:private )?(?:def|theorem) \w+/gm)].length===35);
 ck("literal_private_count",p.literal_private_declarations===21&&p.entries.filter(x=>x.original===x.emitted).length===21);
 ck("visibility_only_count",p.visibility_only_declarations===3&&p.entries.filter(x=>x.original!==x.emitted).length===3);
 for(const e of p.entries){
  ck("donor_original_pin:"+e.name,eq(H(e.original),e.original_pin));
  ck("donor_emitted_pin:"+e.name,eq(H(e.emitted),e.emitted_pin));
  ck("actual_complete_donor:"+e.name,I.donors[e.origin_key].includes(e.original));
  ck("literal_current_declaration:"+e.name,s.includes(e.emitted));
  ck("allowed_declaration_adaptation:"+e.name,e.original===e.emitted||e.emitted==="private "+e.original);
 }
 const signature=(txt,n)=>{const k=txt.indexOf("theorem "+n)+("theorem "+n).length;return txt.slice(k,txt.indexOf(":= by",k));};
 const canonical=txt=>{const names=[...txt.matchAll(/\(([\w\s]+)\s*:/g)].flatMap(x=>x[1].trim().split(/\s+/));let out=txt;names.forEach((n,i)=>{out=out.replace(new RegExp("\\b"+n+"\\b","g"),"BINDER"+i);});return out.replace(/\s+/g,"");};
 ck("Task14_Task30_positional_utility_identical",canonical(signature(I.donors.task14source,"one_six_second_scalar"))===canonical(signature(I.donors.task30source,"one_six_second_scalar")));
 const parentName=ext.parent_endpoint.split(".").at(-1),parentRaw=signature(I.parent_source,parentName);
 ck("complete_actual_parent_type",parentRaw===ext.parent_raw_type);
 ck("complete_current_wrapper_type",ds[1].raw===ext.current_raw_type);
 ck("one_exact_parent_frame",parentRaw.split(ext.frame.before).length-1===1&&ds[1].raw.split(ext.frame.after).length-1===1);
 ck("wrapper_forward_exact",parentRaw.replace(ext.frame.before,ext.frame.after)===ds[1].raw);
 ck("wrapper_inverse_exact",ds[1].raw.replace(ext.frame.after,ext.frame.before)===parentRaw);
 ck("ten_utf8_byte_guard_only",H(ds[1].raw).bytes-H(parentRaw).bytes===10&&ext.added_utf8_bytes===10);
 ck("parent_current_genuine_source",I.parent_genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&I.parent_genuine.source_origin_commit===I.parent_origin.commit&&I.parent_genuine.checks_failed===0);
 ck("parent_same_complete_type",I.parent_genuine.raw_public_types[ext.parent_endpoint]===parentRaw);

 const contains=(name,text)=>ck(name,s.includes(text));
 contains("family_exact_binary_inputs","(b e c : Nat)\n    (hb : b ≤ 1) (he : e ≤ 1) (hc : c ≤ 1)");
 contains("family_exact_current_prefix","(h2 : columnSum d W 2 = 6+9*b) (h3 : columnSum d W 3 = 5+2*e+9*c)");
 ck("family_false_only_under_hypotheses",ds[0].raw.trim().endsWith("False"));
 for(const [name,text] of [
  ["P_correlated_row","[5,6,13+4*b,2+10*b+e+4*c]"],
  ["P_low","[0,0,0,1,b]"],["P_high","[0,0,1,b,c]"],
  ["Q_correlated_row","[2,13,6+2*b,1+5*b+2*c]"],
  ["Q_low","[0,0,1,0,0]"],["Q_high","[0,1,0,0,e]"],
  ["R_correlated_row","[1,6,13+b,2*b+c]"],
  ["R_low","[0,0,0,1,0]"],["R_high","[0,0,1,0,b]"]
 ])contains(name,text);
 for(const name of ["ng_zero_one_six_fifteen","ng_one_bit_terminal_fourth","ng_one_zero_thirteen_seventeen","ng_zero_zero_terminal_fourth","ng_zero_one_six_eight","ng_one_zero_terminal_fourth"])contains("new_scalar:"+name,"private theorem "+name);
 contains("first_growth_cut","exact growing_ten_thirteen_impossible p L ha hL hg h0 h1");
 contains("second_growth_cut","exact growing_five_six_high_third_impossible p L ha hL hg h0 h1 (by omega)");
 contains("third_growth_cut","exact growing_two_thirteen_impossible p L ha hL hg h0 h1");
 contains("first_actual_predecessor","actual_predecessor k W d hk hcanon hW");
 contains("second_actual_predecessor","actual_predecessor (k-1) W p hkP hcanP hW");
 contains("third_actual_predecessor","actual_predecessor ((k-1)-1) W q hkQ hcanQ hW");
 contains("first_actual_clock","actual_positive_clock k W d hcanon hW");
 contains("second_actual_clock","actual_positive_clock (k-1) W p hcanP hW");
 contains("third_actual_clock","actual_positive_clock ((k-1)-1) W q hcanQ hW");
 for(const x of ["P","Q","R"])contains("exact_nongrowing_width:"+x,"simpa only [nextWidth,if_pos hng"+x+"] using hnext"+x);
 contains("b_zero_lower_bound","actual196_one_six_thirteen_fourth_ge_seven\n      (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr2");
 contains("b_one_lower_bound","actual196_one_six_fourteen_fourth_ge_eight\n      (((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr2");
 contains("same_parent_endpoint",ext.parent_endpoint+"\n      k W d hcanon hW h0 h1 h2 h3");
 contains("same_parent_first_predecessor","refine ⟨hW8,hk,hstrictP,p,L,hcanP,haP,hL,hnextP,hjoinP,hcases,?_⟩");
 contains("same_original_e","intro hngP e he h3P");
 contains("same_terminal_witness","hcanS,haS,hgS,hnextS,hjoinS,hpreS,hlowS,hhighS,hboundary⟩ := hterminal");
 contains("cut_at_exact_fourth_clock","((((k-1)-1)-1)-1) (W-1) s b e c hbb he hcb hcanS (by omega)");
 contains("full_terminal_reassembled","hcanS,haS,hgS,hnextS,hjoinS,hpreS,hlowS,hhighS,hboundary,ha0⟩");
 ck("native_parent_remains_pending",I.parent_genuine.native_acceptance===false||I.parent_genuine.status==="SOURCE_API_PASS_NATIVE_PENDING");
 ck("saved_new_cells_count",I.cells.total_distinct_scalar_cases===26&&I.cells.total_distinct_states===1976&&I.cells.failures===0);
 ck("no_scalar_suite_replay",I.cells.old_arithmetic_suite_replays===0&&I.scalar_reexecutions===0);
 return C;
}

module.exports={checkTask49Source};
