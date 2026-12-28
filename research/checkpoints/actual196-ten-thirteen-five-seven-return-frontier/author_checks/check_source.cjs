"use strict";
function checkSource(inputs,helpers) {
  const {H,extract,declarations}=helpers,checks=[],byId=Object.fromEntries(inputs.map(r=>[r.id,r]));
  const check=(id,ok)=>checks.push({id,ok:!!ok}),text=id=>{if(!byId[id])throw Error("Missing input "+id);return byId[id].content;},json=id=>JSON.parse(text(id)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("unique-input-ids",Object.keys(byId).length===inputs.length);
  for(const r of inputs){const h=H(r.content);check("whole-input:"+r.id,r.complete===true&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref));}
  const origin="51ec0b6dfd4e0b53d91bee1af04e8d043b4b5fca",moduleName="P196.Actual196NongrowthAdjacency.TenThirteenFiveSevenReturnFrontier";
  const source=text("current:sources/TenThirteenFiveSevenReturnFrontier.lean.txt"),audit=text("current:sources/ImportedAudit.lean.txt"),api=json("current-bound-api"),binding=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),status=json("current:SOURCE_STATUS.json"),ext=json("current:TYPE_EXTENSION.json"),donor=json("current:DONOR_BINDINGS.json");
  const ex=extract(source,audit,moduleName),ds=declarations(source),byName=Object.fromEntries(ds.map(d=>[d.name,d.text]));
  const publicNames=["actual196_ten_thirteen_five_seven_nongrowing_bridge","actual196_ten_thirteen_five_seven_growing_return_frontier"];
  const endpoints=publicNames.map(n=>moduleName+"."+n);
  check("declaration-inventory",ds.length===29&&ds.filter(d=>d.private).length===27&&eq(ds.filter(d=>!d.private).map(d=>d.name),publicNames));
  check("exact-imports",eq(source.split("\n").filter(l=>l.startsWith("import ")),dep.direct_imports.map(n=>"import "+n)));
  check("exact-three-imports",dep.direct_imports.length===3&&dep.direct_imports[2]==="P196.Actual196NongrowthAdjacency.OneSixTwelveCorrelatedGrowingIncoming");
  check("no-Task21-import",!source.includes("import P196.Actual196NongrowthAdjacency.TenThirteenFiveFourthBound"));
  check("no-Task14-import",!source.includes("import P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction"));
  check("no-unavailable-or-admission-tactics",!/\b(?:by_contra|native_decide|sorry|admit|axiom)\b/.test(source));
  check("fixed-options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(s=>source.includes(s)));
  check("source-only-header",source.includes("SOURCE_ONLY_UNCOMPILED"));
  check("explicit-two-audits",api.explicit_imported_types===2&&typeof api.explicit_imported_types==="number"&&(audit.match(/^example\b/gm)||[]).length===2);
  check("nine-callers-each",eq(Object.values(ex.explicit_argument_counts),[9,9]));
  for(const field of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){
    check("complete-api-map:"+field,eq(api[field],ex[field]));
    check("complete-binding-map:"+field,eq(binding[field],ex[field]));
  }
  for(const e of endpoints){
    check("whole-raw-audit:"+e,ex.raw_public_types[e]===ex.raw_expanded_types[e]);
    check("whole-trimmed-audit:"+e,ex.full_public_types[e]===ex.full_expanded_types[e]);
    check("complete-caller-order:"+e,eq(ex.argument_order[e],["k","W","d","hcanon","hW","h0","h1","h2","h3"])&&eq(ex.calls[e],{name:e,args:["k","W","d","hcanon","hW","h0","h1","h2","h3"]}));
    check("source-axiom-command:"+e,source.includes("#print axioms "+e));
    check("audit-axiom-command:"+e,audit.includes("#print axioms "+e));
  }
  check("raw-byte-counts",eq(endpoints.map(e=>H(ex.raw_public_types[e]).bytes),[2412,3434]));
  check("strict-current-source-origins",api.source_origin===origin&&api.audit_origin===origin&&binding.source_origin===origin&&binding.audit_origin===origin&&binding.reviewed_commit===origin);
  check("actual-source-pin",eq(H(source),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob})&&api.source.path.endsWith("/sources/TenThirteenFiveSevenReturnFrontier.lean.txt"));
  check("actual-audit-pin",eq(H(audit),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob})&&api.audit.path.endsWith("/sources/ImportedAudit.lean.txt"));
  check("bound-source-audit-objects",eq(api.source,binding.source)&&eq(api.audit,binding.audit));
  check("actual-core-tree",binding.actual_core_tree==="df775079732f86901d521fd00468f466990e8e67"&&binding.actual_core_subtree==="cddb81f016cefeb37dca32585ed017cf197d33d9");
  check("sole-source-parent",eq(binding.sole_parent,["4e5261fede3b9a32dbd46f22c3616d66d3454d85"]));
  check("whole-core-read",binding.full_source_and_audit_read===true&&binding.core_leaf_authentication===true&&binding.all_current_core_files.length===9);
  for(const r of binding.all_current_core_files){const hit=inputs.find(x=>x.ref===origin&&x.path===r.path);check("actual-core-leaf:"+r.path,!!hit&&hit.bytes===r.bytes&&hit.sha256===r.sha256&&hit.git_blob===r.git_blob);}
  const donorSource=declarations(text("task14-current-source"));
  check("twenty-literal-utilities",donor.declarations.length===20&&dep.literal_utility_count===20&&dep.utility_donor_is_lean_import===false);
  for(const d of donor.declarations){
    const old=donorSource.find(x=>x.name===d.name);
    check("literal-full-utility:"+d.name,!!old&&byName[d.name]===old.text&&eq(H(old.text),d.donor)&&eq(H(byName[d.name]),d.current)&&d.literal===true);
  }
  const specs=[
    {name:"ng_one_one_seven",port:"1 1 7",result:"x = 13 ∧ a = 1 ∧ b = 0"},
    {name:"ng_zero_one_thirteen",port:"0 1 13",result:"x = 16 ∧ a = 1 ∧ b = 1"},
    {name:"ng_one_one_sixteen",port:"1 1 16",result:"x = 17 ∧ a = 1 ∧ b = 1"}
  ];
  for(const s of specs){const d=byName[s.name];check("exact-new-scalar:"+s.name,d.includes("NgCell x "+s.port+" a b")&&d.includes(s.result));check("both-free-carry-splits:"+s.name,d.includes("have haCases : a = 0 ∨ a = 1")&&d.includes("have hbCases : b = 0 ∨ b = 1")&&d.includes("exact ⟨by omega,by omega,by omega⟩"));}
  const profs=[
    {name:"incoming_ten_thirteen_five_seven",growth:"growing_ten_thirteen_impossible",third:"ng_zero_one_five",fourth:"ng_one_one_seven",lo:"[0,0,0,1,1]",hi:"[0,0,1,1,0]"},
    {name:"incoming_five_six_twelve_thirteen",growth:"growing_five_six_twelve_impossible",third:"ng_one_zero_twelve",fourth:"ng_zero_one_thirteen",lo:"[0,0,1,0,1]",hi:"[0,1,0,1,1]"},
    {name:"incoming_two_thirteen_five_sixteen",growth:"growing_two_thirteen_impossible",third:"ng_zero_one_five",fourth:"ng_one_one_sixteen",lo:"[0,0,0,1,1]",hi:"[0,0,1,1,1]"}
  ];
  for(const p of profs){const d=byName[p.name];check("both-width-alternatives:"+p.name,d.includes("by_cases hz : carry p L = 0")&&d.includes("exact False.elim")&&d.includes(p.growth+" p L ha hL hg h0 h1"));check("retained-fourth-cell:"+p.name,d.includes(p.third+" _ _ _")&&d.includes(p.fourth+" _ _ _ hc3")&&d.includes("change NgCell (p 3)"));check("both-five-carry-lists:"+p.name,d.includes(p.lo)&&d.includes(p.hi)&&d.includes("carry p (L-4)"));}
  const width=byName.five_six_twelve_thirteen_width;
  check("width-four-through-eight-retained",width.includes("L = 4 ∨ L = 5 ∨ L = 6 ∨ L = 7 ∨ L = 8"));
  check("three-reflection-boundaries",[0,1,2].every(i=>width.includes("ha.2.2.2.1 "+i+" (by omega)")));
  check("same-central-parity-boundary",width.includes("ha.2.2.2.2 3")&&width.includes("rw [hp3] at hcentral"));
  check("same-width-eight-carry-boundary",width.includes("hl4.symm.trans (by simpa only [hi] using hh4)"));
  const first=byName[publicNames[0]],second=byName[publicNames[1]];
  check("three-actual-predecessor-calls",(first.match(/\bactual_predecessor\b/g)||[]).length===3);
  check("three-current-physical-profiles",profs.every(p=>first.includes(p.name+" (columnSum ")));
  for(const [p,w,hng] of [["p","L","hpng"],["q","M","hqng"],["r","N","hrng"]])check("same-width-"+p,first.includes("have h"+w+"W : "+w+" = W")&&first.includes("[nextWidth,if_pos "+hng+"]")&&first.includes("subst "+w));
  for(const [join,prev] of [["hpjoin","h"],["hqjoin","hp"],["hrjoin","hq"]])for(let i=0;i<4;i++)check("same-column-"+join+"-"+i,first.includes("(("+join+" "+i+" (by omega)).trans "+prev+i+")"));
  check("three-strict-clock-proofs",first.includes("have hklt : (k-1) < k")&&first.includes("have hk1lt : ((k-1)-1) < (k-1)")&&first.includes("have hk2lt : (((k-1)-1)-1) < ((k-1)-1)"));
  check("whole-parent-raw-prefix",ex.raw_public_types[endpoints[1]]===ex.raw_public_types[endpoints[0]]+ext.exact_append&&ext.parent_raw_type===ex.raw_public_types[endpoints[0]]&&ext.child_raw_type===ex.raw_public_types[endpoints[1]]);
  check("exact-extension-size",ext.parent_bytes===2412&&ext.append_bytes===1022&&ext.child_bytes===3434);
  check("full-tuple-count-record",ext.parent_flat_tuple_items===31&&ext.child_flat_tuple_items===46&&status.parent_tuple_items===31&&status.composition_tuple_items===46);
  check("direct-existing-supplier-only-once",(second.match(/OneSixTwelveCorrelatedGrowingIncoming\.actual196_one_six_twelve_correlated_growing_incoming/g)||[]).length===1);
  check("same-r-clock-and-j-u",second.includes("(((k-1)-1)-1) W 1 1 r hr hW (by decide) (by decide) (by decide)"));
  check("source-guard-forced-bits",second.includes("obtain ⟨hb0,hv0,ht1⟩ := hjone rfl"));
  check("oldest-row-and-ports-retained",second.includes("[10,5+9*a,7,9]")&&second.includes("[0,1,a,0,0]")&&second.includes("[1,a,0,1,1]"));
  check("same-s-width-eight-conflict",second.includes("hl4.symm.trans (by simpa only [hi] using hh4)")&&second.includes("have hM9 : 9 ≤ W-1")&&second.includes("have hW10 : 10 ≤ W"));
  check("fourth-full-join-retained",second.includes("hsnext,hsjoin,")&&second.includes("columnSum r W i"));
  check("no-terminal-exclusion-claim",!ex.full_public_types[endpoints[1]].trimEnd().endsWith("False")&&status.remaining_gap.includes("neither its occurrence nor its exclusion"));
  const correlatedModule="P196.Actual196NongrowthAdjacency.OneSixTwelveCorrelatedGrowingIncoming";
  const corr=extract(text("one-six-correlated-source"),text("one-six-correlated-audit"),correlatedModule),corrName=correlatedModule+".actual196_one_six_twelve_correlated_growing_incoming",genuine=json("one-six-correlated-genuine");
  check("correlated-full-public-audit",corr.raw_public_types[corrName]===corr.raw_expanded_types[corrName]);
  check("complete-used-supplier-type",dep.selected_supplier_api.raw_type===corr.raw_public_types[corrName]&&dep.selected_supplier_api.full_type===corr.full_public_types[corrName]);
  check("fourteen-supplier-callers",corr.explicit_argument_counts[corrName]===14&&eq(dep.selected_supplier_api.argument_order,corr.argument_order[corrName]));
  check("correlated-genuine-status",genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&genuine.module===correlatedModule&&genuine.raw_public_types[corrName]===corr.raw_public_types[corrName]);
  check("correlated-original-source",dep.source_dependency.ref==="cb061c0fd0fb746e457b520c1c201f26b9a690c0"&&byId["one-six-correlated-source"].ref===dep.source_dependency.ref);
  check("current-utility-donor-qualified",dep.literal_utility_donor.ref==="709d12001c07c661abdf2c8de66489ba1fd8daaa"&&json("task14-current-genuine").status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("Task21-known-debt-explicit",(text("task21-source").match(/\bby_contra\b/g)||[]).length===4&&dep.task21.successor_repair_held===false&&dep.task21.direct_import===false);
  check("outer-selection-debt-retained",json("outer-selection-status").native_readiness==="BLOCKED_BY_KNOWN_SUPPLIER_COMPATIBILITY"&&json("outer-selection-status").task21_compatibility_repaired===false);
  const outer=extract(text("outer-selection-source"),text("outer-selection-audit"),"P196.Actual196NongrowthAdjacency.OneFiveNineTwelveHighSecondSelection");
  check("outer-complete-API-held",eq(outer.raw_public_types,json("outer-selection-api").raw_public_types));
  check("even-fourth-API-not-called",!source.includes("TenThirteenFiveEvenFourStepFrontier")&&text("even-fourth-api").includes("2*j"));
  check("attribution-complete",dep.attribution.root.includes("Proposed")&&dep.attribution.native117.credit.includes("Limited scalar consultation")&&dep.existing_supplier_proofs_replayed===false);
  check("native-and-independent-pending",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_review==="PENDING"&&status.native_verified===false&&binding.native_verified===false);
  check("no-authorized-latch-used",Object.values(status.actions).every(n=>n===0));
  const failed=checks.filter(c=>!c.ok);
  return {schema:"p196-five-seven-source-author-checks-v1",passed:checks.length-failed.length,failed:failed.length,checks,failures:failed,proof_compilation:false,old_suite_replayed:false,scalar_census:0,native_acceptance:false};
}
module.exports={checkSource};
