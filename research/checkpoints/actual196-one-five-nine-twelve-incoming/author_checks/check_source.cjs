"use strict";
function checkSource(inputs, helpers) {
  const {H,extract,declarations}=helpers;
  const checks=[],byId=Object.fromEntries(inputs.map(r=>[r.id,r]));
  const check=(id,ok,detail)=>checks.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
  const text=id=>{if(!byId[id])throw Error("Missing input "+id);return byId[id].content;};
  const json=id=>JSON.parse(text(id)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("unique-complete-inputs",Object.keys(byId).length===inputs.length);
  for(const r of inputs){const p=H(r.content);check("whole-input:"+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref));}
  const moduleName="P196.Actual196NongrowthAdjacency.OneFiveNineTwelveIncoming",origin="54c50f796b89495520130581fcbb5aa9233c3869";
  const source=text("current:sources/OneFiveNineTwelveIncoming.lean.txt"),audit=text("current:sources/ImportedAudit.lean.txt");
  const api=json("current-bound-api"),binding=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),status=json("current:SOURCE_STATUS.json"),delta=json("current:PARENT_TYPE_EXTENSION.json");
  const ex=extract(source,audit,moduleName),decl=declarations(source);
  const names=["admissible_one_five_nine_twelve_incoming","actual196_one_five_nine_twelve_incoming","actual196_two_eleven_nine_four_growing_return_frontier"];
  const endpoints=names.map(n=>moduleName+"."+n),rawLengths=[698,1275,2290],callerCounts=[8,9,9];
  check("complete-declaration-inventory",decl.length===16&&decl.filter(d=>d.private).length===13&&eq(decl.filter(d=>!d.private).map(d=>d.name),names));
  check("exact-direct-imports",eq(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Foundations.LychrelDigitSums","import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","import P196.Actual196NongrowthAdjacency.TwoElevenNineFourReturnFrontier"]));
  check("no-unproved-or-unavailable-tactic",!/\b(?:sorry|admit|by_contra|native_decide)\b|^\s*axiom\b/m.test(source));
  check("standard-options-only",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&!source.includes("set_option linter.unusedVariables false"));
  check("full-three-endpoint-inventory",eq(ex.endpoints,endpoints)&&eq(api.endpoints,endpoints)&&eq(binding.endpoints,endpoints));
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
    check("complete-map:"+map,eq(ex[map],api[map])&&eq(ex[map],binding[map]));
  for(let i=0;i<endpoints.length;i++){
    const e=endpoints[i],args=i===0?["p","L","ha","_hL","h0","h1","h2","h3"]:["k","W","d","hcanon","hW","h0","h1","h2","h3"];
    check("raw-audit-equal:"+names[i],ex.raw_public_types[e]===ex.raw_expanded_types[e]);
    check("raw-length:"+names[i],H(ex.raw_public_types[e]).bytes===rawLengths[i]);
    check("trimmed-length:"+names[i],H(ex.full_public_types[e]).bytes===rawLengths[i]-6&&ex.full_public_types[e]===ex.raw_public_types[e].trim());
    check("all-callers:"+names[i],eq(ex.argument_order[e],args)&&ex.explicit_argument_counts[e]===callerCounts[i]&&ex.calls[e]?.name===e&&eq(ex.calls[e]?.args,args));
  }
  check("numeric-imported-count",api.explicit_imported_types===3&&binding.explicit_imported_types===3&&api.full_type_count===3);
  check("source-three-axiom-prints",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),endpoints));
  check("audit-three-axiom-prints",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]),endpoints));
  for(const k of ["source_origin","audit_origin","source_origin_commit","audit_origin_commit"])
    check("strict-origin:"+k,api[k]===origin&&binding[k]===origin);
  for(const [kind,body] of [["source",source],["audit",audit]]){
    const p=H(body),suffix=kind==="source"?"/sources/OneFiveNineTwelveIncoming.lean.txt":"/sources/ImportedAudit.lean.txt";
    check("actual-"+kind+"-pin",api[kind].commit===origin&&api[kind].path.endsWith(suffix)&&api[kind].bytes===p.bytes&&api[kind].sha256===p.sha256&&api[kind].git_blob===p.git_blob&&eq(api[kind],binding[kind]));
  }
  check("actual-core-parent",binding.source_parent==="2f0e402e9e3536bd94cf87e1abcedd3c83d5d82e"&&binding.source_git_metadata.commit.sha===origin&&binding.source_git_metadata.commit.parents.length===1&&binding.source_git_metadata.commit.parents[0].sha===binding.source_parent);
  check("actual-core-tree-subtree",binding.source_git_metadata.commit.tree.sha===binding.source_tree&&binding.source_git_metadata.walk.leaf.sha===binding.source_subtree&&!binding.source_git_metadata.tree.truncated);
  const leaves=binding.source_git_metadata.tree.tree.filter(x=>x.type==="blob");
  check("ten-exact-core-leaves",leaves.length===10&&binding.source_whole_readbacks.length===10);
  for(const r of inputs.filter(r=>r.id.startsWith("current:"))){
    const rel=r.id.slice(8),l=leaves.find(x=>x.path===rel);
    check("actual-core-leaf:"+rel,!!l&&l.sha===r.git_blob&&l.size===r.bytes);
  }
  const donorDecl=declarations(text("accepted-task19-source")),tenNames=["GrowingHead","growing_head","growing_emission","same_canonical_columns","actual_predecessor","growing_head_small","canonical_clock_width_upper","actual_positive_clock","high_transition","one_five_second_scalar"];
  for(const n of tenNames)check("literal-accepted-utility:"+n,decl.find(x=>x.name===n)?.text===donorDecl.find(x=>x.name===n)?.text);
  const template=declarations(text("fourth10-donor-source"));
  check("literal-third-cell-proof",decl.find(x=>x.name==="one_five_nine_third_scalar").text===template.find(x=>x.name==="one_five_nine_third_scalar").text);
  check("eleven-exact-literal-donors",eq(dep.literal_donors[0].helper_names,tenNames)&&eq(dep.literal_donors[1].helper_names,["one_five_nine_third_scalar"]));
  check("accepted-utility-provenance",dep.literal_donors[0].source.git_blob===H(text("accepted-task19-source")).git_blob&&dep.literal_donors[0].status==="LEAN_ACCEPTED_RECEIVED_IMPORT_ONLY"&&dep.literal_donors[0].proof_replayed===false);
  const scalar=decl.find(x=>x.name==="one_five_nine_twelve_fourth_scalar").text;
  check("fourth-scalar-exact-equations",scalar.includes("(_hback : c = (x+t)/10)")&&scalar.includes("(_hemit : 12 = (x+b)%10+(5+9*b+c)%10)")&&scalar.includes("x = 7+9*c ∧ (x+b)/10 = c"));
  check("explicit-free-bit-cases",["hb01","hc01","ht01"].every(n=>scalar.includes("rcases "+n+" with rfl | rfl"))&&scalar.includes("constructor <;> omega"));
  const physical=decl.find(x=>x.name===names[0]).text;
  check("first-three-cell-template-retained",physical.includes("one_five_second_scalar (p 1) a b")&&physical.includes("one_five_nine_third_scalar (p 2) a b c"));
  check("fourth-cell-current-scalar",physical.includes("one_five_nine_twelve_fourth_scalar (p 3) b c t hx3 hbb hcb heb hback3 he3"));
  check("named-let-equality-cases",physical.includes("rcases ha01 with ha0 | ha1")&&!physical.includes("rcases ha01 with rfl"));
  check("explicit-reflected-list-definitional-change",physical.includes("change [carry p L,a,b,c,t] = [1,a,b,c,t]\n    rw [hg]"));
  check("complete-physical-prefix-and-carries",ex.raw_public_types[endpoints[0]].includes("[10,4+9*a,5+9*b,7+9*c]")&&ex.raw_public_types[endpoints[0]].includes("[0,1,a,b,c]")&&ex.raw_public_types[endpoints[0]].includes("[1,a,b,c,t]"));
  const width=decl.find(x=>x.name==="one_five_nine_twelve_width_constraints").text;
  check("width-four-five-six-reflection",width.includes("L = 4 ∨ L = 5 ∨ L = 6")&&["0","1","2"].every(i=>width.includes("ha.2.2.2.1 "+i+" (by omega)")));
  check("width-seven-central-parity",width.includes("ha.2.2.2.2 3 (by omega) (by omega)")&&width.includes("have hc1 : c = 1 := by omega"));
  check("width-seven-carry-overlap",width.includes("have hi : L-4 = 3")&&width.includes("have htb : t = b := ht.trans"));
  check("width-eight-carry-overlap",width.includes("have hi : L-4 = 4")&&width.includes("exact ht.trans (by simpa only [hi] using hl4)"));
  check("both-width-guards-public",ex.raw_public_types[endpoints[1]].includes("(L = 7 → c = 1 ∧ t = b) ∧ (L = 8 → t = c)"));
  check("same-actual-row-and-growth-width",ex.raw_public_types[endpoints[1]].includes("Canonical (orbit 196 (k-1)) p L")&&ex.raw_public_types[endpoints[1]].includes("7 ≤ L ∧ L+1 = W")&&ex.raw_public_types[endpoints[1]].includes("nextWidth (columnSum p L) L = W"));
  check("actual-full-join",ex.raw_public_types[endpoints[1]].includes("(∀ i : Nat, i < W →\n        nextColumns (columnSum p L) L i = columnSum d W i)"));
  const parentModule="P196.Actual196NongrowthAdjacency.TwoElevenNineFourReturnFrontier";
  const pe=extract(text("parent-source"),text("parent-audit"),parentModule),pn=parentModule+".actual196_two_eleven_nine_four_incoming";
  check("full-current-parent-type",pe.raw_public_types[pn]===delta.parent_raw_type&&H(delta.parent_raw_type).bytes===1201&&json("parent-api").raw_public_types[pn]===delta.parent_raw_type);
  const f=delta.frame,p=delta.parent_raw_type,forward=p.slice(0,f.at)+f.after+p.slice(f.at+f.before.length),reverse=forward.slice(0,f.at)+f.before+forward.slice(f.at+f.after.length);
  check("complete-parent-forward-frame",p.slice(f.at,f.at+f.before.length)===f.before&&forward===delta.child_raw_type&&forward===ex.raw_public_types[endpoints[2]]);
  check("complete-parent-inverse-frame",reverse===p&&delta.entire_parent_retained===true&&f.at===p.length-1);
  const marker="(h3 : columnSum d W 3 = 12) :\n",ar=ex.raw_public_types[endpoints[1]],inner0=ar.slice(ar.indexOf(marker)+marker.length).trim();
  const rename={p:"q",L:"M",a:"u",b:"v",c:"w",t:"z",k:"(k-1)",d:"p"},inner=inner0.replace(/\b(?:p|L|a|b|c|t|k|d)\b/g,m=>rename[m]);
  check("entire-actual-payload-transport",inner===delta.nested_payload&&f.after===" ∧\n        ("+inner+") ");
  const chain=decl.find(x=>x.name===names[2]).text;
  check("existing-parent-called-directly",chain.includes("TwoElevenNineFourReturnFrontier.actual196_two_eleven_nine_four_incoming\n      k W d hcanon hW h0 h1 h2 h3"));
  check("same-p-exact-next-clock-call",chain.includes("actual196_one_five_nine_twelve_incoming\n    (k-1) W p hcanP hW hp.1 hp.2.1 hp2 hp3"));
  check("all-parent-proof-fields-retained",chain.includes("hs,hx,hab,hbb,hpre,hlow,hhigh,haq,hbq,he,hs0,hx12,ha1,hb0,hgrown"));
  check("unchanged-other-terminal",status.other_low_terminal_untouched==="[2,11,9,1]"&&!chain.includes("actual196_two_eleven_nine_one"));
  check("no-unsupported-bit-selection",dep.new_bit_exclusion_claim===false&&!chain.includes("TenThirteenFiveFourthBound")&&!source.includes("ZeroArmHighSecondChainObstruction"));
  check("source-only-parent-scope",dep.parent.source_origin==="efee837d4a12296ba197ba1b2e64fb94df84e86b"&&dep.parent.native_accepted===false&&dep.parent.genuine===null&&dep.parent.full_raw_type===p);
  check("source-only-bound-status",dep.transitive_bound.status==="SOURCE_API_PASS_NATIVE_PENDING"&&json("parent-bound-genuine").status==="SOURCE_API_PASS_NATIVE_PENDING");
  check("generic-API-bounded-search",dep.generic_api_search.length===2&&dep.generic_api_search.every(x=>x.public_predecessor_witness_found===false));
  check("fourth10-api-not-misapplied",!source.includes("OneFiveNineTenIncoming.actual196")&&text("fourth10-donor-source").includes("(h3 : columnSum d W 3 = 10)"));
  check("fourth5-7-api-not-misapplied",!source.includes("OneFiveNineGrowingIncoming.actual196")&&text("fourth5-7-source").includes("5+2*j"));
  const diagnostic=json("current:NEW_SCALAR_DIAGNOSTIC.json");
  check("new-scalar-saved-evidence-only",diagnostic.assignments===152&&diagnostic.eligible===8&&diagnostic.rows.length===8&&diagnostic.failures.length===0&&!diagnostic.old_diagnostics_replayed&&!diagnostic.native_execution&&!diagnostic.proof_authority);
  check("new-scalar-not-reexecuted",status.new_scalar_diagnostic.executions===1&&status.new_scalar_diagnostic.proof_authority===false);
  check("native-and-genuine-pending",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.native_verified===false&&status.independent_review==="PENDING"&&binding.native_verified===false);
  check("all-prohibited-actions-zero",Object.values(status.actions).every(x=>x===0));
  check("attribution-complete",dep.attribution.root_preliminary_prefix===true&&dep.attribution.prior_v1_task19_and_low_terminal_authorship===true&&dep.attribution.native117_current_consultation.includes("no tools"));
  return {schema:"p196-one-five-nine-twelve-author-checks-v1",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,lean_executed:false,new_scalar_reexecuted:false,old_suite_replayed:false,native_acceptance:false,independent_review:false};
}
module.exports={checkSource};
