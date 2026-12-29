function check480Repair(i,U,H){
const B=i.bodies,o=B.Original.text,n=B.Selected.text,C=[],add=(name,pass)=>C.push({name,pass:!!pass});
const edits=[
["    simpa only [Nat.sub_self, Nat.add_zero, hRL5] using hCG4","    have hCG4Named : 5 + 10 * (carry r 5 + (10 - 10)) =\n        2 * r 4 + 1 + carry r (L - 5) := hCG4\n    simpa only [Nat.sub_self, Nat.add_zero, hRL5] using hCG4Named"],
["    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5, Nat.add_zero] using\n      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0","    have hVL5Named : carry v 5 = 0 := hVL5\n    simpa only [Nat.sub_sub, Nat.reduceAdd, hVL5Named, Nat.add_zero] using\n      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0"]
];
const once=(s,t)=>s.split(t).length-1===1;
add("all_six_original_selected_audit_evidence_identities",Object.values(B).every(v=>{const h=H.identity(v.text);return h.computed_git_blob===v.identity.git_blob&&h.sha256===v.identity.sha256&&h.bytes===v.identity.bytes;}));
add("both_exact_old_and_new_anchors_unique",edits.every(([a,b])=>once(o,a)&&once(n,b)));
add("exact_two_block_forward",edits.reduce((s,[a,b])=>s.replace(a,b),o)===n);
add("exact_two_block_inverse",edits.slice().reverse().reduce((s,[a,b])=>s.replace(b,a),n)===o);
const names=[...o.matchAll(/^theorem ([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
add("four_complete_public_types_literal",names.length===4&&names.every(name=>U.decl(o,name).type===U.decl(n,name).type));
function count(h){let d=0,a=0,t=0;for(let j=0;j<h.length;j++){if(h[j]==="("){if(d++===0)a=j+1;}else if(h[j]===")"&&--d===0)t+=h.slice(a,j).split(":")[0].trim().split(/\s+/).length;}return t;}
add("full13_11_7_11_retained",JSON.stringify(names.map(name=>count(U.decl(n,name).header)))===JSON.stringify([13,11,7,11]));
const a=o.indexOf("theorem physical_ten_five_sixth_upper"),b=o.indexOf("\nprivate theorem ten_ancestor_ports",a),c=n.indexOf("theorem physical_ten_five_sixth_upper"),d=n.indexOf("\nprivate theorem ten_ancestor_ports",c);
add("entire_prefix_suffix_other_proofs_literal",o.slice(0,a)===n.slice(0,c)&&o.slice(b)===n.slice(d));
add("five_private_declarations_retained",(o.match(/^private theorem /gm)||[]).length===5&&(n.match(/^private theorem /gm)||[]).length===5);
add("imports_namespace_options_exact",o.split("\n").filter(x=>/^(import|namespace|open|set_option)/.test(x)).join("\n")===n.split("\n").filter(x=>/^(import|namespace|open|set_option)/.test(x)).join("\n"));
add("whole_full_audit_pin_and_four_examples",H.identity(B.Audit.text).computed_git_blob==="9f576dbdc2e226c252a5ab62e59349ca4966a23c"&&U.examples(B.Audit.text).length===4);
add("all_four_axiom_queries_literal",o.split("\n").filter(x=>x.startsWith("#print axioms")).join("\n")===n.split("\n").filter(x=>x.startsWith("#print axioms")).join("\n")&&(n.match(/^#print axioms /gm)||[]).length===4);
add("same_local_v_r_definitions_literal",o.includes("let v := nextColumns u L\n  let r := nextColumns v L")&&n.includes("let v := nextColumns u L\n  let r := nextColumns v L"));
add("provider_original_balance_field_matches",B.ProviderSource.text.includes("g4 + 10 * (carry r 5 + (g3 - 10)) =\n    2 * r 4 + 1 + carry r (L - 5)")&&B.ProviderSource.text.includes("carry u 5 = 1 ∧ carry v 5 = 0"));
add("first_alias_uses_original_hCG4_and_local_hRL5",n.includes("carry r (L - 5) := hCG4")&&n.includes("have hRL5 : carry r 5 = (r 4 + 1) / 10")&&n.includes("using hCG4Named"));
add("second_alias_uses_original_hVL5_and_same_emission",n.includes("have hVL5Named : carry v 5 = 0 := hVL5")&&n.includes("using\n      folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV0"));
const r=JSON.parse(B.OriginalReceipt.text);
add("original_failed_compile_only_receipt",r.source.identity.git_blob===B.Original.identity.git_blob&&r.audit.identity.git_blob===B.Audit.identity.git_blob&&r.stages.length===1&&r.stages[0].stage==="compile"&&r.stages[0].returncode===1&&r.status==="FAILED_OR_INTERRUPTED");
add("both_exact_original_diagnostics_retained",B.OriginalLog.text.includes(".lean:104:4: error: type mismatch")&&B.OriginalLog.text.includes(".lean:127:4: error: type mismatch")&&B.OriginalLog.text.includes("sorryAx"));
add("no_new_admission_or_gate_change",!(/\b(sorry|admit|native_decide|axiom)\b/.test(n))&&!n.includes("maxHeartbeats 0"));
return{schema:"p196-480e-independent-focused-first.v1",checks:C,counts:{passed:C.filter(x=>x.pass).length,total:C.length},native_calls:0,parser_calls:0,provider_reproofs:0};
}
