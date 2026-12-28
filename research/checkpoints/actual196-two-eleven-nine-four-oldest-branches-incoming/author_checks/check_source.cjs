"use strict";
const C={"origin":"d2ef6b233feb32439aa005114e4e8f94b715e9c1","tree":"02f8dab119f651cc28cd0c390e8008498bd9d6a1","subtree":"7c9d710aad983f59d066b903e32684a76b67c5d9","parent":"7893cdfdbdb6921e69dd6e4ae4b8b08482071f98","module":"P196.Actual196NongrowthAdjacency.TwoElevenNineFourOldestBranchesIncoming","parent_module":"P196.Actual196NongrowthAdjacency.TwoElevenNineFourLowOldestIncoming","classifier_module":"P196.Actual196NongrowthAdjacency.TenFourteenSevenNineIncoming"};

function checkSource(inputs,{H,extract,declarations}) {
 const checks=[],R=Object.fromEntries(inputs.map(r=>[r.id,r])),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok)=>checks.push({id,ok:!!ok}),body=id=>{if(!R[id])throw Error(id);return R[id].content;},json=id=>JSON.parse(body(id));
 check("unique21inputs",inputs.length===21&&Object.keys(R).length===21);
 for(const r of inputs){const p=H(r.content);check("whole-pin:"+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref));}
 const s=body("current:sources/TwoElevenNineFourOldestBranchesIncoming.lean.txt"),a=body("current:sources/ImportedAudit.lean.txt"),api=json("current-bound-api"),b=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),status=json("current:SOURCE_STATUS.json"),ext=json("current:PARENT_TYPE_EXTENSION.json");
 const ds=declarations(s),ex=extract(s,a,C.module),name="actual196_two_eleven_nine_four_oldest_branches_incoming",ep=C.module+"."+name,raw=ex.raw_public_types[ep];
 check("one-public-no-copied-proof-helper",ds.length===1&&!ds[0].private&&ds[0].name===name);
 check("exact-two-imports",eq(s.split("\n").filter(x=>x.startsWith("import ")),dep.direct_imports.map(x=>"import "+x))&&eq(dep.direct_imports,[C.parent_module,C.classifier_module]));
 check("no-admitted-or-unavailable-tactic",!/\b(?:by_contra|native_decide|sorry|admit|axiom)\b/.test(s));
 check("fixed-options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)));
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){check("full-api:"+f,eq(api[f],ex[f]));check("full-binding:"+f,eq(b[f],ex[f]));}
 check("raw9197-and-expanded-literal",H(raw).bytes===9197&&raw===ex.raw_expanded_types[ep]&&ex.full_public_types[ep]===ex.full_expanded_types[ep]);
 check("single-numeric-audit",api.explicit_imported_types===1&&b.explicit_imported_types===1&&api.full_type_count===1&&(a.match(/^example\b/gm)||[]).length===1);
 check("all-nine-callers",eq(ex.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&ex.explicit_argument_counts[ep]===9&&eq(ex.calls[ep],{name:ep,args:ex.argument_order[ep]}));
 check("both-print-commands",eq(s.match(/^#print axioms .+$/gm),["#print axioms "+ep])&&eq(a.match(/^#print axioms .+$/gm),["#print axioms "+ep]));
 check("actual-origin-aliases",api.source_origin===C.origin&&api.audit_origin===C.origin&&b.source_origin===C.origin&&b.audit_origin===C.origin&&b.reviewed_commit===C.origin);
 for(const[kind,text]of[["source",s],["audit",a]])check("actual-"+kind+"-body",eq(api[kind],b[kind])&&api[kind].origin===C.origin&&api[kind].path.includes("/sources/")&&eq(H(text),{bytes:api[kind].bytes,sha256:api[kind].sha256,git_blob:api[kind].git_blob}));
 check("actual-ancestry-subtree",b.actual_core_tree===C.tree&&b.actual_core_subtree===C.subtree&&eq(b.sole_parent,[C.parent]));
 check("eight-current-leaves",b.core_leaf_authentication.length===8&&b.all_current_core_files.length===8);
 for(const leaf of b.core_leaf_authentication){const r=R["current:"+leaf.path];check("actual-leaf:"+leaf.path,!!r&&leaf.whole_read===true&&leaf.actual_git_blob===r.git_blob&&eq(H(r.content),{bytes:leaf.bytes,sha256:leaf.sha256,git_blob:leaf.git_blob}));}
 const px=extract(body("parent-source"),body("parent-audit"),C.parent_module),pn=px.endpoints[0],praw=px.raw_public_types[pn],pa=json("parent-api");
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])check("complete-parent-map:"+f,eq(pa[f],px[f]));
 check("complete-parent6913",H(praw).bytes===6913&&praw===px.raw_expanded_types[pn]&&ext.parent_raw_type===praw);
 check("complete2284-insertion",H(ext.inserted_payload).bytes===2284&&ext.payload_bytes===2284&&ext.current_raw_bytes===9197&&ext.parent_raw_bytes===6913);
 check("whole-parent-forward",praw.slice(0,ext.insert_at_utf16)+ext.inserted_payload+praw.slice(ext.insert_at_utf16)===raw&&ext.current_raw_type===raw);
 check("whole-parent-inverse",raw.slice(0,ext.insert_at_utf16)+raw.slice(ext.insert_at_utf16+ext.inserted_payload.length)===praw&&ext.full_inverse_literal===true);
 check("57-47-prefix-preserved",ext.original_outer_tuple_items===57&&ext.original_inner_tuple_items===47&&ext.current_inner_tuple_items===48&&ext.retains_low_conditional===true&&b.outer_tuple_items===57&&b.old_inner_tuple_items===47&&b.new_inner_tuple_items===48);
 const cx=extract(body("classifier:sources/TenFourteenSevenNineIncoming.lean.txt"),body("classifier:sources/ImportedAudit.lean.txt"),C.classifier_module),cn=C.classifier_module+".actual196_ten_fourteen_seven_nine_incoming",ca=json("classifier-api"),cb=json("classifier-binding");
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"])check("complete-classifier-map:"+f,eq(ca[f],cx[f])&&eq(cb[f],cx[f]));
 check("complete-classifier2046",H(cx.raw_public_types[cn]).bytes===2046&&cx.raw_public_types[cn]===cx.raw_expanded_types[cn]&&cx.explicit_argument_counts[cn]===9);

 const conclusion=cx.raw_public_types[cn].slice(cx.raw_public_types[cn].indexOf(" :\n")+3).trim();
 const mapped=conclusion.replace(/\b(?:k|W|d|p|q|L|a|v|w|t)\b/g,x=>ext.substitutions[x]);
 check("complete-supplier-conclusion-transport",ext.original_conclusion===conclusion&&ext.mapped_conclusion===mapped&&ext.inserted_payload===" ∧\n        (a4 = 1 →\n          "+mapped+")");
 check("exact-target-clock-and-width",ext.substitutions.k==="((((((k-1)-1)-1)-1)-1)-1)"&&ext.substitutions.W==="(M-1)"&&ext.substitutions.d==="r4");
 check("exact-new-witness-renaming",eq(ext.substitutions,{k:"((((((k-1)-1)-1)-1)-1)-1)",W:"(M-1)",d:"r4",p:"r5h",q:"r6",L:"N6",a:"a6",v:"v6",w:"w6",t:"t6"}));
 const proof=ds[0].text.slice(ds[0].text.indexOf(":= by")),parentProof=declarations(body("parent-source"))[0].text;
 const tuple=(text,start,end)=>{const p=text.indexOf(start);if(p<0)throw Error(start);const q=text.indexOf(end,p+start.length);if(q<0)throw Error(end);return text.slice(p+start.length,q).replace(/\s+/g,"").split(",");};
 const po=tuple(parentProof,"  obtain ⟨","⟩ :="),co=tuple(proof,"  obtain ⟨","⟩ :=");
 check("full57-outer-unpack-literal",po.length===57&&eq(po,co));
 const pi=tuple(parentProof,"    obtain ⟨hM9","⟩ := hreturn hu1");pi[0]="hM9"+pi[0];
 const ci=tuple(proof,"    obtain ⟨hM9","⟩ := hreturn hu1");ci[0]="hM9"+ci[0];
 check("full47-inner-unpack-retains-low-field",pi.length===46&&ci.length===47&&eq(ci.slice(0,-1),pi)&&ci.at(-1)==="hlowOldest");
 const restored=tuple(proof,"    refine ⟨hM9","⟩");restored[0]="hM9"+restored[0];
 check("full48-inner-rebuild",restored.length===48&&eq(restored.slice(0,-1),ci)&&restored.at(-1)==="?_");
 const outerReturn=tuple(proof,"  exact ⟨hW6","⟩");outerReturn[0]="hW6"+outerReturn[0];
 check("all57-outer-fields-returned",outerReturn.length===57&&eq(outerReturn,co.slice(0,-1).concat(["hreturn'"])));
 check("same-parent-API-call",proof.includes("TwoElevenNineFourLowOldestIncoming.actual196_two_eleven_nine_four_low_oldest_incoming\n      k W d hcanon hW h0 h1 h2 h3"));
 check("new-proof-only-under-both-guards",proof.includes("intro hu1")&&proof.includes("⟩ := hreturn hu1")&&proof.includes("intro ha41"));
 check("same-r4-profile-projected",proof.includes("have hcells := hpR4")&&proof.includes("rcases hcells with ⟨hr40,hr41,hr42,hr43⟩")&&proof.includes("simpa only [ha41,Nat.mul_one,Nat.reduceAdd] using hr41"));
 check("exact-same-r4-high-call",proof.includes("TenFourteenSevenNineIncoming.actual196_ten_fourteen_seven_nine_incoming\n      ((((((k-1)-1)-1)-1)-1)-1) (M-1) r4 hcR4 hM1ge9 hr40 hr41' hr42 hr43"));
 check("complete-return-type-occurs-in-proof",proof.includes("have hreturn' : u = 1 →")&&proof.includes(mapped+") := by"));
 check("two-new-canonical-histories",mapped.includes("Canonical (orbit 196 (((((((k-1)-1)-1)-1)-1)-1)-1)) r5h (M-1)")&&mapped.includes("Canonical (orbit 196 ((((((((k-1)-1)-1)-1)-1)-1)-1)-1)) r6 N6"));
 check("both-new-full-joins",mapped.includes("nextColumns (columnSum r5h (M-1)) (M-1) i = columnSum r4 (M-1) i")&&mapped.includes("nextColumns (columnSum r6 N6) N6 i = columnSum r5h (M-1) i"));
 check("new-NG-ports-literal",mapped.includes("[5,7,3,9]")&&mapped.includes("[0,0,0,0,0]")&&mapped.includes("[0,0,0,1,1]"));
 check("new-G-ports-literal",mapped.includes("[14,2+9*a6,1+9*v6,8+9*w6]")&&mapped.includes("[0,1,a6,v6,w6]")&&mapped.includes("[1,a6,v6,w6,t6]"));
 check("new-four-bits-preserved",mapped.includes("a6 ≤ 1 ∧ v6 ≤ 1 ∧ w6 ≤ 1 ∧ t6 ≤ 1"));
 check("new-width-and-overlap-preserved",mapped.includes("8 ≤ N6 ∧ N6+1 = (M-1) ∧ N6 < (M-1)")&&mapped.includes("(N6 = 8 → t6 = w6)"));
 check("both-new-strict-clocks",mapped.startsWith("(((((((k-1)-1)-1)-1)-1)-1)-1) < ((((((k-1)-1)-1)-1)-1)-1) ∧ ((((((((k-1)-1)-1)-1)-1)-1)-1)-1) <"));
 check("old-low-conditional-literal",raw.includes("(a4 = 0 →")&&raw.includes("[9,15,1+9*a5,8+9*b5]")&&raw.includes("(N = 8 → t5 = b5)")&&proof.includes("hlowOldest,?_"));
 check("u-zero-not-eliminated",status.u_zero==="retained"&&status.high_oldest_conditional==="appended only for u=1,a4=1"&&ext.condition==="u=1 and a4=1");
 check("parent-and-classifier-origin-bindings",dep.parent.source_origin===pa.source_origin&&dep.parent.audit_origin===pa.audit_origin&&dep.high_classifier.source_origin===ca.source_origin&&dep.high_classifier.audit_origin===ca.audit_origin);
 check("two-suppliers-native-pending",dep.parent.native_acceptance===false&&dep.high_classifier.native_acceptance===false&&dep.parent.independent_review==="PENDING"&&dep.high_classifier.independent_review==="PENDING");
 check("historical-task21-qualification",dep.old_parent_documentation.includes("historical snapshots")&&dep.Task21_current_root_relay.status.includes("native pending")&&dep.Task21_current_root_relay.status.includes("Root relay"));
 check("later-task14-is-root-relay",dep.Task14_current_root_relay.result==="9de89761479d68446ab8d09dadaed91fe22029ad"&&dep.Task14_current_root_relay.status.includes("not reopened"));
 check("task40-repair-not-invented",dep.Task40_current_coordination.includes("R134 owns")&&dep.Task40_current_coordination.includes("no corrected immutable source"));
 check("task15-task17-current-obligations",dep.Task15_Task17.includes("whole genuine unheld")&&dep.Task15_Task17.includes("by_contra debt unresolved"));
 check("source-only-status",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&status.lean_executed===false&&b.native_verified===false);
 check("current-independent-review-pending",b.independent_review==="PENDING"&&status.independent_review==="PENDING");
 check("no-native-original-ref-or-scalar-action",Object.values(status.actions).every(x=>x===0)&&Object.values(b.actions).every(x=>x===0));
 check("remaining-family-obstruction-unclaimed",status.remaining_gap.includes("No obstruction or finite-family return"));
 const failed=checks.filter(x=>!x.ok);
 return {schema:"p196-source-author-checks-v1",status:failed.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",source_origin:C.origin,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,native_executed:false};
}
module.exports={checkSource};
