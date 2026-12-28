"use strict";
const C={"origin":"ef2c1c71048189a3d51e943e020af7241fa28e48","tree":"008f18295f3b4be6654dfd8cdff81cafccd5f160","subtree":"c71eb854126f58204820f70d1c51ff406cad5f7f","parent":"4bc7684ee3ea16c86cd67ded099644a16e039c9c","module":"P196.Actual196NongrowthAdjacency.TenFourteenSevenNineIncoming","raw_bytes":[222,2046],"task15":"b99661d39680d9f7d4b8eac2ee52aab2ef57ae08","task17":"3bacaea0543239b464fd0732aaec20a3604c5b0a"};

function checkSource(inputs,{H,extract,declarations}) {
 const checks=[],R=Object.fromEntries(inputs.map(r=>[r.id,r])),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,ok)=>checks.push({id,ok:!!ok}),body=id=>{if(!R[id])throw Error(id);return R[id].content;},json=id=>JSON.parse(body(id));
 check("unique-complete-inputs",inputs.length===24&&Object.keys(R).length===24);
 for(const r of inputs){const p=H(r.content);check("whole-pin:"+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref));}
 const s=body("current:sources/TenFourteenSevenNineIncoming.lean.txt"),a=body("current:sources/ImportedAudit.lean.txt"),api=json("current-bound-api"),b=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),status=json("current:SOURCE_STATUS.json"),lit=json("current:LITERAL_HELPERS.json");
 const ds=declarations(s),D=Object.fromEntries(ds.map(d=>[d.name,d.text])),ex=extract(s,a,C.module),names=["actual196_five_seven_three_fourteen_impossible","actual196_ten_fourteen_seven_nine_incoming"];
 check("28-complete-declarations",ds.length===28&&ds.filter(d=>d.private).length===26&&eq(ds.filter(d=>!d.private).map(d=>d.name),names));
 check("exact-five-imports",eq(s.split("\n").filter(l=>l.startsWith("import ")),dep.direct_imports.map(n=>"import "+n))&&eq(dep.direct_imports,["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Actual196NongrowthAdjacency.FiveSevenSharedFamilyIncoming","P196.Actual196NongrowthAdjacency.FiveSevenNongrowingSelection","P196.Actual196NongrowthAdjacency.OneSixHighThirdIncomingBound"]));
 check("no-new-unavailable-tactics",!/\b(?:by_contra|native_decide|sorry|admit|axiom)\b/.test(s));
 check("fixed-checked-options",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 8000000"].every(x=>s.includes("set_option "+x)));
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){check("complete-api-map:"+f,eq(api[f],ex[f]));check("complete-binding-map:"+f,eq(b[f],ex[f]));}
 for(let i=0;i<names.length;i++){const ep=C.module+"."+names[i],raw=ex.raw_public_types[ep];check("literal-raw-audit:"+names[i],raw===ex.raw_expanded_types[ep]&&ex.full_public_types[ep]===ex.full_expanded_types[ep]);check("raw-bytes:"+names[i],H(raw).bytes===C.raw_bytes[i]);check("nine-callers:"+names[i],eq(ex.argument_order[ep],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&ex.explicit_argument_counts[ep]===9&&eq(ex.calls[ep],{name:ep,args:ex.argument_order[ep]}));}
 check("numeric-two-explicit-types",api.explicit_imported_types===2&&b.explicit_imported_types===2&&api.full_type_count===2&&(a.match(/^example\b/gm)||[]).length===2);
 check("source-axiom-prints",eq(s.match(/^#print axioms .+$/gm),ex.endpoints.map(n=>"#print axioms "+n)));
 check("audit-axiom-prints",eq(a.match(/^#print axioms .+$/gm),ex.endpoints.map(n=>"#print axioms "+n)));
 check("exact-origin-strings",api.source_origin===C.origin&&api.audit_origin===C.origin&&b.source_origin===C.origin&&b.audit_origin===C.origin&&b.reviewed_commit===C.origin);
 for(const [kind,text] of [["source",s],["audit",a]])check("actual-"+kind+"-pin",eq(api[kind],b[kind])&&api[kind].origin===C.origin&&api[kind].path.includes("/sources/")&&eq(H(text),{bytes:api[kind].bytes,sha256:api[kind].sha256,git_blob:api[kind].git_blob}));
 check("actual-parent-tree-subtree",b.actual_core_tree===C.tree&&b.actual_core_subtree===C.subtree&&eq(b.sole_parent,[C.parent]));
 check("eight-core-leaves",b.core_leaf_authentication.length===8&&b.all_current_core_files.length===8);
 for(const leaf of b.core_leaf_authentication){const r=R["current:"+leaf.path];check("actual-leaf:"+leaf.path,!!r&&leaf.whole_read===true&&leaf.actual_git_blob===r.git_blob&&eq(H(r.content),{bytes:leaf.bytes,sha256:leaf.sha256,git_blob:leaf.git_blob}));}
 check("twenty-literal-helper-bindings",lit.helpers.length===20&&eq(lit.helpers,dep.literal_helpers));
 for(const h of lit.helpers){const donor=declarations(body(h.donor)).find(d=>d.name===h.name);check("literal-helper:"+h.name,!!donor&&D[h.name]===donor.text&&eq(H(donor.text),h.pin)&&h.literal===true);}
 check("accepted42-twelve",lit.helpers.filter(x=>x.donor==="accepted42-source").length===12);
 check("accepted19-wrap",lit.helpers.some(x=>x.name==="two_eleven_nine_third_scalar"&&x.donor==="task19-accepted-source"));
 check("task15-four-literal-scalars",lit.helpers.filter(x=>x.donor==="task15-source").length===4);
 check("task17-third-only-copy",lit.helpers.filter(x=>x.donor==="task17-source-original").length===1&&D.two_thirteen_high_third_scalar.includes("NgCell x 0 1 (10+h+3*b)"));
 check("task14-task40-helper-only",lit.helpers.filter(x=>x.donor==="task14-current-source").length===1&&lit.helpers.filter(x=>x.donor==="task40-source").length===1&&!dep.direct_imports.some(x=>x.endsWith("OneSixFourteenNineReturnFrontier")||x.endsWith("ZeroArmHighSecondChainObstruction")));

 check("named-binary-six-scalar",D.ng_one_one_six.includes("NgCell x 1 1 6")&&D.ng_one_one_six.includes("x = 12 ∧ a = 1 ∧ b = 1")&&D.ng_one_one_six.includes("rcases haCases with ha0 | ha1")&&D.ng_one_one_six.includes("rcases hbCases with hb0 | hb1"));
 const first=D.incoming_ten_fourteen_seven_nine_profile;
 check("initial-zero-zero-third-retained",first.includes("ng_zero_zero _ 7 _ _")&&first.includes("carry p (L-3) = 1")&&first.includes("p 2 = 3"));
 check("both-initial-fourths-retained",first.includes("p 3 = 9+5*e")&&first.includes("[0,0,0,0,e]")&&first.includes("[0,0,0,1,1]")&&first.includes("two_eleven_nine_third_scalar _ _ _ hc3"));
 check("growing-ten-fourteen-cut",D.ten_fourteen_forces_nongrowing.includes("have hp0 : p 0 = 9")&&D.ten_fourteen_forces_nongrowing.includes("have hl1 : carry p 1 = 0")&&D.ten_fourteen_forces_nongrowing.includes("have hh1 : carry p (L-1) = 1")&&D.ten_fourteen_forces_nongrowing.includes("Nat.mod_lt (p 1)"));
 const grow=D.growing_five_seven_three_fourth_le_eleven;
 check("grow-five-seven-third-scalars-reused",grow.includes("five_seven_growing_second_scalar")&&grow.includes("five_seven_growing_third_scalar (p 2) 1 0 a v w"));
 check("grow-five-seven-fourth-bound",grow.includes("nextColumns p L 3 ≤ 11")&&grow.includes("have hp2' : p 2 = 1+9*v")&&grow.includes("have hright : (1+9*v+w)%10 ≤ 2"));
 check("named-let-bound-v-cases",grow.includes("let v := carry p (L-2)")&&grow.includes("rcases hvCases with hv0 | hv1")&&grow.includes("rw [hv0]")&&grow.includes("rw [hv1]")&&!grow.includes("with rfl"));
 const ng1=D.incoming_five_seven_three_fourteen_profile,ng2=D.incoming_two_thirteen_eleven_six_profile;
 check("five-seven-fourteen-exact-profile",ng1.includes("p 0 = 2 ∧ p 1 = 13 ∧ p 2 = 11 ∧ p 3 = 6")&&ng1.includes("[0,0,1,1,0]")&&ng1.includes("[0,1,1,0,1]"));
 check("five-seven-grow-excluded-at-fourteen",ng1.includes("growing_five_seven_three_fourth_le_eleven p L ha hL hg h0 h1 h2")&&ng1.includes("rw [h3] at hbound"));
 check("five-seven-existing-third-cell-specialization",ng1.includes("five_seven_third_scalar _ 1 0")&&ng1.includes("ng_one_zero_fourteen _ _ _ hc3"));
 check("two-thirteen-six-exact-profile",ng2.includes("p 0 = 1 ∧ p 1 = 6 ∧ p 2 = 15 ∧ p 3 = 12")&&ng2.includes("[0,0,0,1,1]")&&ng2.includes("[0,0,1,1,1]"));
 check("two-thirteen-growing-excluded-literally",ng2.includes("growing_two_thirteen_impossible p L ha hL hg h0 h1"));
 check("two-thirteen-existing-third-cell-specialization",ng2.includes("two_thirteen_high_third_scalar _ 1 0")&&ng2.includes("ng_one_one_six _ _ _ hc3"));
 const obs=D.actual196_five_seven_three_fourteen_impossible;
 check("obstruction-two-same-predecessors",(obs.match(/actual_predecessor /g)||[]).length===2&&obs.includes("actual_predecessor k W d hkpos hcanon hW")&&obs.includes("actual_predecessor (k-1) W p hk1pos hp hW"));
 check("obstruction-two-width-equalities",obs.includes("simpa only [nextWidth,if_pos hpng] using hpnext")&&obs.includes("simpa only [nextWidth,if_pos hqng] using hqnext"));
 check("obstruction-four-joins-per-step",(obs.match(/\(\(hpjoin [0-3] /g)||[]).length===4&&(obs.match(/\(\(hqjoin [0-3] /g)||[]).length===4);
 check("accepted16-same-q-call",obs.includes("OneSixHighThirdIncomingBound.actual196_one_six_high_third_bounds\n      ((k-1)-1) W q hq hW hq0 hq1).2 hq2")&&obs.includes("rw [hq3] at hbound"));
 const main=D.actual196_ten_fourteen_seven_nine_incoming,raw=ex.raw_public_types[C.module+"."+names[1]];
 check("main-both-strict-clocks",raw.includes("(k-1) < k ∧ ((k-1)-1) < k-1"));
 check("main-two-full-canonical-witnesses",raw.includes("Canonical (orbit 196 (k-1)) p W")&&raw.includes("Canonical (orbit 196 ((k-1)-1)) q L"));
 check("main-full-same-column-joins",(raw.match(/∀ i : Nat/g)||[]).length===2&&raw.includes("nextColumns (columnSum p W) W i = columnSum d W i")&&raw.includes("nextColumns (columnSum q L) L i = columnSum p W i"));
 check("main-carry-and-width-frontier",raw.includes("[5,7,3,9]")&&raw.includes("[0,0,0,0,0]")&&raw.includes("[0,0,0,1,1]")&&raw.includes("8 ≤ L ∧ L+1 = W ∧ L < W"));
 check("main-full-grown-family",raw.includes("[14,2+9*a,1+9*v,8+9*w]")&&raw.includes("[0,1,a,v,w]")&&raw.includes("[1,a,v,w,t]"));
 check("main-all-four-bits",raw.includes("a ≤ 1 ∧ v ≤ 1 ∧ w ≤ 1 ∧ t ≤ 1"));
 for(const [v,i] of [["a",1],["v",2],["w",3],["t",4]])check("reflected-alias:"+v,raw.includes(v+" = carry (columnSum q L) (L-"+i+")"));
 check("main-width-eight-same-carry",raw.includes("(L = 8 → t = w)")&&main.includes("have hind : L-4 = 4")&&main.includes("rw [hind] at hteq")&&main.includes("hteq.symm.trans hql4"));
 check("same-fourth14-branch-only-eliminated",main.includes("by_cases he0 : e = 0")&&main.includes("actual196_five_seven_three_fourteen_impossible\n        (k-1) W p hp hW5 hp0 hp1 hp2 hp314"));
 check("existing-task15-direct-call",main.includes("FiveSevenSharedFamilyIncoming.actual196_five_seven_shared_family_incoming\n      (k-1) W 1 0 1 0 p hp hW5"));
 check("existing-task17-same-witness-direct-call",main.includes("FiveSevenNongrowingSelection.actual196_two_thirteen_high_nongrowing_selection\n        ((k-1)-1) L 1 0 1 0 f q hq")&&main.includes("hq0 hq1 hq2 hq3).1")&&main.includes("cases hbad"));
 check("existing-G-arm-returned-in-full",main.includes("obtain ⟨hqg,hLW,_hj0,a,v,w,t,hab,hvb,hwb,htb,_hzero,hqrow,hqlow,hqhigh⟩")&&main.includes("haeq.symm,hveq.symm,hweq.symm,hteq.symm,hqrow',hqlow,hqhigh,hoverlap"));
 for(const d of dep.selected_dependencies){const sr=R[d.source.id],ar=R[d.audit.id],e=extract(sr.content,ar.content,d.module),n=d.selected_api.name;check("supplier-raw:"+d.label,e.raw_public_types[n]===d.selected_api.raw_type&&e.raw_expanded_types[n]===d.selected_api.expanded_raw_type&&e.raw_public_types[n]===e.raw_expanded_types[n]);check("supplier-full:"+d.label,e.full_public_types[n]===d.selected_api.full_type&&e.full_expanded_types[n]===d.selected_api.expanded_full_type);check("supplier-callers:"+d.label,e.explicit_argument_counts[n]===d.selected_api.caller_count&&eq(e.argument_order[n],d.selected_api.argument_order));if(d.api){const ap=json(d.api.id);check("supplier-api-four-maps:"+d.label,["raw_public_types","raw_expanded_types","full_public_types","full_expanded_types"].every(f=>ap[f][n]===e[f][n]));}}
 check("supplier-21-25-7-caller-counts",eq(dep.selected_dependencies.map(d=>d.selected_api.caller_count),[21,25,7]));
 const g=json("task17-genuine");check("task17-actual-original-genuine",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.source_origin_commit===C.task17&&g.audit_origin_commit===C.task17&&g.source.git_blob===R["task17-source-original"].git_blob&&g.audit.git_blob===R["task17-audit-original"].git_blob&&g.native_acceptance===false);
 check("task17-native-debt-not-hidden",(body("task17-source-original").match(/\bby_contra\b/g)||[]).length===1&&status.task17_known_by_contra===1&&dep.task17_known_compatibility[0].line===169);
 check("task15-genuine-unheld",dep.task15_whole_genuine_held===false&&status.task15_whole_genuine==="UNHELD"&&status.task15_native==="PENDING");
 const accepted=json("accepted16-metadata");check("accepted16-source-authority",accepted.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.source_sha256===R["accepted16-source"].sha256&&accepted.source_bytes===R["accepted16-source"].bytes&&accepted.explicit_imported_types===2&&accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
 check("accepted16-axioms-no-sorry",Object.values(accepted.observed_axioms).every(x=>eq(x,["Classical.choice","Quot.sound","propext"])));
 check("no-current-native-claim",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_acceptance===false&&status.lean_executed===false&&b.native_verified===false&&b.independent_review==="PENDING");
 check("zero-disallowed-operations",Object.values(status.operations).every(x=>x===0)&&Object.values(b.actions).every(x=>x===0));
 check("root-parity-shortcut-explicitly-rejected",body("current:MATHEMATICS.md").includes("(3,0,1)")&&body("current:MATHEMATICS.md").includes("no parity exclusion")&&body("current:MATHEMATICS.md").includes("fourth14 row"));
 check("outer-unselected-arms-retained",dep.outer_scope.u_zero==="retained"&&status.remaining_gap.includes("No obstruction")&&dep.task21_later_update.status.includes("native pending"));
 const failed=checks.filter(c=>!c.ok);
 return {schema:"p196-source-author-checks-v1",status:failed.length?"FAIL":"SOURCE_AUTHOR_PASS_NATIVE_PENDING",source_origin:C.origin,checks_passed:checks.length-failed.length,checks_failed:failed.length,checks,failures:failed,native_executed:false};
}
module.exports={checkSource};
