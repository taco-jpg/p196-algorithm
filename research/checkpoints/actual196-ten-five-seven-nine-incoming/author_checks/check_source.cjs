"use strict";
const C={"origin":"433a07b56b219667f2eac8dc40dbc8ffa50afcbf","module":"P196.Actual196NongrowthAdjacency.TenFiveSevenNineIncoming","tree":"83dddfe04364d847f94ff2072a3899d2a6847814","subtree":"af015ab7e37fe3bbe3915bbdce774cc71885c4f0","parent":"0c938a9035111ffe46f4225bb9331ef1d5e47ce9"};

function checkSource(inputs,{H,extract,declarations}) {
 const checks=[],R=Object.fromEntries(inputs.map(r=>[r.id,r])),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok)=>checks.push({id,ok:!!ok}),body=id=>{if(!R[id])throw Error(id);return R[id].content;},json=id=>JSON.parse(body(id));
 check("unique-inputs",Object.keys(R).length===inputs.length);
 for(const r of inputs){const p=H(r.content);check("whole-pin:"+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref));}
 const s=body("current:sources/TenFiveSevenNineIncoming.lean.txt"),a=body("current:sources/ImportedAudit.lean.txt"),api=json("current-bound-api"),b=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),status=json("current:SOURCE_STATUS.json"),literal=json("current:LITERAL_HELPERS.json");
 const ds=declarations(s),D=Object.fromEntries(ds.map(d=>[d.name,d.text])),ex=extract(s,a,C.module),name="actual196_ten_five_seven_nine_growing_incoming",ep=C.module+"."+name,raw=ex.raw_public_types[ep];
 check("complete-declarations",ds.length===30&&ds.filter(d=>d.private).length===29&&eq(ds.filter(d=>!d.private).map(d=>d.name),[name]));
 check("exact-imports",eq(s.split("\n").filter(l=>l.startsWith("import ")),dep.direct_imports.map(n=>"import "+n))&&eq(dep.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.OneSixFourteenNineReturnFrontier"]));
 check("no-new-unavailable-tactics",!/\b(?:by_contra|native_decide|sorry|admit|axiom)\b/.test(s));
 check("fixed-options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){check("full-api-map:"+f,eq(api[f],ex[f]));check("full-binding-map:"+f,eq(b[f],ex[f]));}
 check("raw-and-trimmed-audit-match",raw===ex.raw_expanded_types[ep]&&ex.full_public_types[ep]===ex.full_expanded_types[ep]);
 check("one-explicit-audit",api.explicit_imported_types===1&&typeof api.explicit_imported_types==="number"&&(a.match(/^example\b/gm)||[]).length===1);
 check("raw1195-nine-callers",H(raw).bytes===1195&&ex.explicit_argument_counts[ep]===9);
 check("exact-caller-order",eq(ex.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&eq(ex.calls[ep],{name:ep,args:["k","W","d","hcanon","hW","h0","h1","h2","h3"]}));
 check("both-axiom-prints",eq(s.match(/^#print axioms .+$/gm),["#print axioms "+ep])&&eq(a.match(/^#print axioms .+$/gm),["#print axioms "+ep]));
 check("strict-origin-strings",api.source_origin===C.origin&&api.audit_origin===C.origin&&b.source_origin===C.origin&&b.audit_origin===C.origin&&b.reviewed_commit===C.origin);
 for(const [kind,text] of [["source",s],["audit",a]])check("exact-"+kind+"-object",eq(api[kind],b[kind])&&api[kind].origin===C.origin&&api[kind].path.includes("/sources/")&&eq(H(text),{bytes:api[kind].bytes,sha256:api[kind].sha256,git_blob:api[kind].git_blob}));
 check("actual-tree-and-parent",b.actual_core_tree===C.tree&&b.actual_core_subtree===C.subtree&&eq(b.sole_parent,[C.parent]));
 check("whole-eight-core-leaves",b.all_current_core_files.length===8&&b.full_source_and_audit_read===true&&b.core_leaf_authentication===true);
 for(const x of b.all_current_core_files){const r=inputs.find(r=>r.ref===C.origin&&r.path===x.path);check("actual-leaf:"+x.path,!!r&&r.bytes===x.bytes&&r.sha256===x.sha256&&r.git_blob===x.git_blob);}
 check("eighteen-literal-helpers",literal.count===18&&literal.helpers.length===18&&dep.literal_helpers.length===18);
 check("sixteen-accepted42-helpers",literal.helpers.filter(x=>x.donor==="task42-accepted-source").length===16&&R["task42-accepted-source"].ref==="cbb5367c3f542170e25758b1e03e0bd9628bbccd");
 for(const h of literal.helpers){const old=declarations(body(h.donor)).find(d=>d.name===h.name);check("literal-helper:"+h.name,!!old&&D[h.name]===old.text&&eq(H(old.text),h.pin)&&h.literal===true);}
 check("accepted42-metadata-held",body("task42-accepted-metadata").includes("OneFiveThirteenNineReturnFrontier")&&body("task42-admission").length>0);
 const supplier=extract(body("task40-source"),body("task40-audit"),"P196.Actual196NongrowthAdjacency.OneSixFourteenNineReturnFrontier"),p=dep.task40.selected_api;
 check("exact-supplier-origins",dep.task40.source.ref==="c98210b57c7b59cdc626d7214853231d6beef793"&&dep.task40.audit.ref===dep.task40.source.ref);
 check("whole-supplier-types",p.raw_type===supplier.raw_public_types[p.name]&&p.expanded_raw_type===supplier.raw_expanded_types[p.name]&&p.full_type===supplier.full_public_types[p.name]);
 check("supplier-eight-callers",p.caller_count===8&&eq(p.argument_order,["k","W","d","hcanon","hW","h0","h1","h2"]));
 check("supplier-genuine-repair-unheld",dep.task40.status.whole_genuine_held===false&&dep.task40.status.later_repair_held===false);
 for(const [key,n] of Object.entries({by_contra:7,old_unsplit_two_eleven_scalar:1,fixed_numeric_post_rw_decide:2,let_bound_reflected_remainder_rfl:1}))check("Task40-compatibility:"+key,dep.task40.status.known_sites[key]===n);
 const ng=[["ng_zero_one_seven","0 1 7","x = 13 ∧ a = 1 ∧ b = 1"],["ng_one_one_nine","1 1 9","x = 14 ∧ a = 1 ∧ b = 0"],["ng_one_zero_seven","1 0 7","x = 3 ∧ a = 0 ∧ b = 0"]];
 for(const [n,port,result] of ng){check("exact-new-NG-scalar:"+n,D[n].includes("NgCell x "+port+" a b")&&D[n].includes(result));check("free-binary-cases:"+n,D[n].includes("a = 0 ∨ a = 1")&&D[n].includes("b = 0 ∨ b = 1")&&!D[n].includes("let "));}
 const gs=[["ten_five_second_scalar","x = 15",["a"]],["ten_five_seven_third_scalar","x = 1+9*a ∧ (x+1)/10 = a",["a","b"]],["ten_five_seven_nine_fourth_scalar","x = 8+9*b ∧ (x+a)/10 = b",["a","b","t"]]];
 for(const [n,result,bits] of gs){check("exact-new-G-scalar:"+n,D[n].includes(result)&&!D[n].includes("let "));for(const bit of bits)check("G-free-bit:"+n+":"+bit,D[n].includes(bit+" = 0 ∨ "+bit+" = 1"));}
 const ps=[["incoming_ten_five_seven_nine_nongrowing","p 0 = 5 ∧ p 1 = 2 ∧ p 2 = 13 ∧ p 3 = 14","[0,0,0,1,1]","[0,0,1,1,0]"],["incoming_five_two_thirteen_fourteen","p 0 = 2 ∧ p 1 = 11 ∧ p 2 = 6 ∧ p 3 = 7","[0,0,1,0,0]","[0,1,0,0,0]"],["incoming_two_eleven_six_seven","p 0 = 1 ∧ p 1 = 5 ∧ p 2 = 13 ∧ p 3 = 3","[0,0,0,1,0]","[0,0,1,0,0]"]];
 for(const [n,row,lo,hi] of ps){check("NG-profile-row:"+n,D[n].includes(row));check("NG-both-carry-lists:"+n,D[n].includes(lo)&&D[n].includes(hi));check("four-exact-NG-cells:"+n,[0,1,2,3].every(i=>D[n].includes("ng_cell p L "+i+" ")));}
 const patterns={
 incoming_ten_five_seven_nine_nongrowing:["(hng : carry p L = 0)"],
 incoming_five_two_thirteen_fourteen:["five_two_forces_nongrowing p L ha hL h0 h1","ng_one_zero_thirteen_plus_four _ 0 _ _ (by decide)"],
 incoming_two_eleven_six_seven:["two_eleven_small_third_forces_nongrowing p L 6 ha hL (by decide) h0 h1 h2"],
 actual_five_two_thirteen_fourteen_impossible:["actual_predecessor k W d hkpos hcanon hW","actual_predecessor (k-1) W q hk1pos hq hW","simpa only [nextWidth,if_pos hqng] using hqnext","simpa only [nextWidth,if_pos hrng] using hrnext","subst M","subst N","((k-1)-1) W r hr hW hr0 hr1 hr2","rw [hr3] at hbound"],
 incoming_ten_five_seven_nine_growing:["[p 0,p 1,p 2,p 3] = [9,15,1+9*a,8+9*b]","[0,0,1,a,b]","[1,1,a,b,t]","rw [hp1,hl1]\n  have hb2","simpa only [hl2] using hquot2","simpa only [hl3] using hquot3","simp only [hg,hh1,a,b,t]","have hi : L-4 = 4 := by omega","simpa only [hi] using hl4"],
 actual196_ten_five_seven_nine_growing_incoming:["by_cases hng : carry (columnSum p L) L = 0","(k-1) L p hp hL5 hp0 hp1 hp2 hp3","simpa only [nextWidth,if_neg hng] using hpnext","exact ⟨hklt,p,L,a,b,t,hp,hpa,hL8,hwidth,hLlt,hab,hbb,htb,"]};
 for(const [n,list] of Object.entries(patterns))for(let i=0;i<list.length;i++)check("source-obligation:"+n+":"+i,D[n].includes(list[i]));
 check("G-let-bits-not-substituted-by-rfl",!/\brcases .*with rfl/.test(D.incoming_ten_five_seven_nine_growing));
 for(const x of ["(hW : 9 ≤ W)","(k-1) < k","Canonical (orbit 196 (k-1)) p L","Admissible L (columnSum p L)","8 ≤ L ∧ L+1 = W ∧ L < W","a ≤ 1 ∧ b ≤ 1 ∧ t ≤ 1","carry (columnSum p L) L = 1","nextWidth (columnSum p L) L = W","∀ i : Nat, i < W","nextColumns (columnSum p L) L i = columnSum d W i","a = carry (columnSum p L) (L-2)","b = carry (columnSum p L) (L-3)","t = carry (columnSum p L) (L-4)","[9,15,1+9*a,8+9*b]","(L = 8 → t = b)"])check("complete-public-obligation:"+x,raw.includes(x));
 for(const v of ["q","r"])check("all-SAME-"+v+"-joins",[0,1,2,3].every(i=>D.actual_five_two_thirteen_fourteen_impossible.includes("(h"+v+"join "+i+" (by omega)).trans")));
 check("source-only-native-false",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_review==="PENDING"&&!status.native_acceptance&&!status.lean_executed&&!b.native_verified);
 check("other-arms-retained",status.outer_u_zero==="retained"&&status.outer_high_second_arm==="[10,14,7,9] retained"&&status.task21_compatibility.includes("unchanged"));
 check("zero-old-suite-census-native-actions",Object.values(status.operations).every(n=>n===0)&&Object.values(b.actions).every(n=>n===0)&&dep.new_scalar_census===0);
 return{schema:"p196-ten-five-seven-nine-source-author-checks-v1",checks,passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,lean_executed:false,scalar_census_executed:false,old_suite_replayed:false,native_acceptance:false};
}
module.exports={checkSource};
