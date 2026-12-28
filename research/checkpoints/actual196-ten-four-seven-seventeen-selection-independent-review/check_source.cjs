"use strict";
const {H}=require("./hash_runtime.cjs");
function decl(s,name){if(!/^[A-Za-z0-9_]+$/.test(name))throw Error("Invalid declaration identifier");const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(s);if(!m)throw Error("missing "+name);const rest=s.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def) |\/--|#print|end )/.exec(rest);return(n?rest.slice(0,n.index):rest).trim();}
function check(I){
const checks=[],ok=(id,v)=>checks.push({id,pass:!!v}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),get=id=>I.refs[id].content,J=id=>JSON.parse(get(id));
for(const [id,r]of Object.entries(I.refs)){const h=H(r.content);ok("whole:"+id,h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob);ok("immutable-origin:"+id,/^[a-f0-9]{40}$/.test(r.commit)&&!!r.path&&!r.path.includes(".."));}
const s=get("source"),a=get("audit"),api=J("api"),b=J("binding"),p=J("parentInterface"),deps=J("dependencies"),cur=J("currentDependencies"),receipt=J("authorReceipt");
const mod=api.module,ep=api.endpoints[0],short=ep.slice(mod.length+1),pub=decl(s,short);
const raw=pub.slice(("theorem "+short).length,pub.indexOf(":= by"));
const auditMatch=/^example([\s\S]*?) := by\n/m.exec(a),auditRaw=auditMatch?auditMatch[1]+" ":null;
const parentName=p.parent.name,parentShort=parentName.slice(p.parent.module.length+1),parent=decl(get("parentSource"),parentShort),parentRaw=parent.slice(("theorem "+parentShort).length,parent.indexOf(":= by"));
ok("one-current-endpoint",api.endpoints.length===1&&api.explicit_imported_types===1&&[...s.matchAll(/^theorem /gm)].length===1);
ok("current-module",mod==="P196.Actual196NongrowthAdjacency.TenFourSevenSeventeenReturnSelection");
ok("current-source-pin",H(s).git_blob===api.source.git_blob&&H(s).sha256===api.source.sha256&&H(s).bytes===api.source.bytes);
ok("current-audit-pin",H(a).git_blob===api.audit.git_blob&&H(a).sha256===api.audit.sha256&&H(a).bytes===api.audit.bytes);
ok("raw-source-map",raw===api.raw_public_types[ep]);ok("raw-audit-map",auditRaw===api.raw_expanded_types[ep]);ok("identical-raw-public-imported",raw===auditRaw);
ok("trimmed-source-map",raw.trim()===api.full_public_types[ep]);ok("trimmed-audit-map",auditRaw.trim()===api.full_expanded_types[ep]);
ok("actual-parent-raw",parentRaw===p.parent_raw_type&&parentRaw===J("parentGenuine").raw_public_types[parentName]);
ok("only-exact24-byte-append",p.append==="∧ a ≤ b ∧ a ≤ c "&&H(p.append).bytes===24&&raw===parentRaw+p.append);
ok("raw-widths",H(parentRaw).bytes===3605&&H(raw).bytes===3629);
ok("new-full-interface",p.new_raw_type===raw&&p.existential_history_replaced_by_cases===false&&p.all_original_fields_preserved===true);
const args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
ok("nine-callers",eq(api.argument_order[ep],args)&&api.explicit_argument_counts[ep]===9);
ok("exact-audit-application",a.includes("exact "+ep+"\n    "+args.join(" ")));
ok("source-axioms",s.includes("#print axioms "+ep));ok("audit-axioms",a.includes("#print axioms "+ep));
for(const f of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"]){ok("binding-interface:"+f,eq(b[f],api[f]));ok("receipt-interface:"+f,eq(receipt[f],api[f]));}
const imported=[...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);
ok("exact-three-imports",eq(imported,["P196.Actual196NongrowthAdjacency.TenFourSevenSeventeenReturnFrontier","P196.Actual196NongrowthAdjacency.TenThirteenSixObstruction","P196.Actual196NongrowthAdjacency.TenThirteenFifteenFourthLowerBound"]));
ok("direct-pending-imports",eq(deps.direct_unaccepted_imports,imported));
ok("strict-options",s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&a.includes("set_option autoImplicit false")&&a.includes("set_option Elab.async false"));
ok("no-unverified-proof-token",!/\b(sorry|admit|axiom|opaque|unsafe|native_decide|run_tac|by_contra)\b/.test(s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"")));
const take=/obtain ⟨([\s\S]*?)⟩ :=\n/.exec(pub),give=/  exact ⟨([\s\S]*?)⟩\s*$/.exec(pub),tuple=t=>t.split(",").map(x=>x.trim());
const oldItems=take?tuple(take[1]):[],newItems=give?tuple(give[1]):[];
ok("actual-parent-tuple55",eq(oldItems,p.original_tuple_items)&&oldItems.length===55);
ok("actual-returned-tuple57",eq(newItems,p.returned_tuple_items)&&newItems.length===57);
ok("all55-original-positions",eq(newItems.slice(0,55),oldItems)&&eq(newItems.slice(55),["hab","hac"]));
ok("same-parent-call",pub.includes("TenFourSevenSeventeenReturnFrontier.actual196_ten_four_seven_seventeen_return_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
ok("one-parent-consumption",pub.split("TenFourSevenSeventeenReturnFrontier.actual196_ten_four_seven_seventeen_return_frontier").length===2);
ok("saved-full-prefix",pub.includes("have hs := hpreS\n  simp only [List.cons.injEq,and_true] at hs")&&newItems.includes("hpreS"));
ok("oldest-width-from-parent",pub.includes("have hSW : 5 ≤ W-1 := by omega")&&oldItems.includes("hW9")&&parentRaw.includes("9 ≤ W"));
const hab=pub.slice(pub.indexOf("  have hab :"),pub.indexOf("  have hac :")),hac=pub.slice(pub.indexOf("  have hac :"),pub.lastIndexOf("  exact ⟨"));
ok("hab-negation-split",hab.includes("by_cases hab : a ≤ b")&&hab.includes("have ha1 : a = 1 := by omega")&&hab.includes("have hb0 : b = 0 := by omega"));
ok("hab-row-specialization",hab.includes("columnSum s (W-1) 1 = 13")&&hab.includes("columnSum s (W-1) 2 = 6")&&hab.includes("using hs.2.1")&&hab.includes("using hs.2.2.1"));
ok("hab-same-actual-call",hab.includes("TenThirteenSixObstruction.actual196_ten_thirteen_six_impossible\n          ((((k-1)-1)-1)-1) (W-1) s hcanS hSW hs.1 hs1 hs2"));
ok("hac-negation-split",hac.includes("by_cases hac : a ≤ c")&&hac.includes("have ha1 : a = 1 := by omega")&&hac.includes("have hc0 : c = 0 := by omega")&&hac.includes("have hb1 : b = 1 := by omega"));
ok("hac-uses-prior-correlation",pub.indexOf("  have hab :")<pub.indexOf("  have hac :")&&hac.includes("have hb1 : b = 1 := by omega"));
ok("hac-row-specialization",hac.includes("columnSum s (W-1) 1 = 13")&&hac.includes("columnSum s (W-1) 2 = 15")&&hac.includes("columnSum s (W-1) 3 = 8")&&hac.includes("using hs.2.2.2"));
ok("hac-same-actual-call",hac.includes("TenThirteenFifteenFourthLowerBound.actual196_ten_thirteen_fifteen_fourth_ge_seventeen\n          ((((k-1)-1)-1)-1) (W-1) s hcanS hSW hs.1 hs1 hs2"));
ok("hac-actual-contradiction",hac.includes("exact False.elim ((by decide : ¬ (17 : Nat) ≤ 8) (hs3 ▸ hbound))"));
for(let i=0;i<deps.suppliers.length;i++){
 const sup=deps.suppliers[i],g=J(["parentGenuine","sixGenuine","fifteenGenuine"][i]);
 ok("supplier-status:"+i,g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.native_acceptance===false&&g.checks_failed===0);
 ok("supplier-source:"+i,sup.source_origin===g.source_origin&&sup.audit_origin===g.audit_origin);
 for(const f of ["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types","argument_order","explicit_argument_counts"])ok("supplier-interface:"+i+":"+f,eq(sup[f][sup.name],g[f][sup.name]));
 const current=cur.current_suppliers[i];ok("current-supplier:"+i,current.source_origin===sup.source_origin&&current.status==="SOURCE_API_PASS_NATIVE_PENDING"&&current.native_acceptance===false);
}
ok("historical-null-genuines-qualified",deps.suppliers[1].genuine===null&&deps.suppliers[2].genuine===null&&cur.source_snapshot_qualification.includes("pending"));
ok("actual-core",I.actual.source.sha===api.source_origin&&b.reviewed_commit===I.actual.source.sha&&b.core_tree===I.actual.source.tree.sha&&I.actual.source.parents[0].sha===b.core_parent);
ok("actual-binding",I.actual.binding.parents.length===1&&I.actual.binding.parents[0].sha===I.actual.source.sha);
ok("actual-source-prefix",I.actual.source_path.chain[0].tree===I.actual.source.tree.sha&&I.actual.source_path.leaf.type==="tree");
ok("actual-final-prefix",I.actual.final_path.chain[0].tree===I.actual.final.tree.sha&&I.actual.final_path.leaf.sha==="3b0780843a40006d7873bf557bb5f51ef9deac8a");
ok("author-reproduction-separate",receipt.returned_source_checks===211&&receipt.returned_failed===0&&receipt.native_acceptance===false&&receipt.lean_executed===false);
ok("scope-unchanged",b.current_fixed_batch_changed===false&&deps.current_fixed_batch_changed===false&&cur.current_fixed_batch_changed===false);
return{schema:"p196-fourth17-selection-independent-checks-v1",checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,whole_input_reference_count:Object.keys(I.refs).length,whole_input_reference_bytes:Object.values(I.refs).reduce((z,r)=>z+r.bytes,0),native_acceptance:false,old_source_suites_reexecuted:0,author_suites_reexecuted:0,old_scalar_suites_reexecuted:0};
}
module.exports={check};
