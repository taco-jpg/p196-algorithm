"use strict";
function checkSource(inputs,helpers) {
  const {H,extract,declarations}=helpers,checks=[],byId=Object.fromEntries(inputs.map(r=>[r.id,r]));
  const check=(id,ok)=>checks.push({id,ok:!!ok}),text=id=>{if(!byId[id])throw Error("Missing input "+id);return byId[id].content;},json=id=>JSON.parse(text(id)),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  check("unique-inputs",Object.keys(byId).length===inputs.length);
  for(const r of inputs){const h=H(r.content);check("whole-input:"+r.id,r.complete===true&&h.bytes===r.bytes&&h.sha256===r.sha256&&h.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref));}
  const moduleName="P196.Actual196NongrowthAdjacency.OneFiveNineTwelveHighSecondSelection",origin="8c3cc3798f28ccc9ee45dc043be22f6dc609d579",parentModule="P196.Actual196NongrowthAdjacency.OneFiveNineTwelveIncoming";
  const source=text("current:sources/OneFiveNineTwelveHighSecondSelection.lean.txt"),audit=text("current:sources/ImportedAudit.lean.txt"),api=json("current-bound-api"),binding=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),status=json("current:SOURCE_STATUS.json"),extensions=json("current:PARENT_TYPE_EXTENSIONS.json");
  const ex=extract(source,audit,moduleName),decl=declarations(source);
  const names=["actual196_one_five_nine_twelve_high_second_selection","actual196_two_eleven_nine_four_high_second_selection"],endpoints=names.map(n=>moduleName+"."+n);
  check("one-private-two-public",decl.length===3&&decl[0].private&&decl[0].name==="high_second_bits_zero"&&eq(decl.filter(x=>!x.private).map(x=>x.name),names));
  check("exact-three-imports",eq(source.split("\n").filter(s=>s.startsWith("import ")),["import "+parentModule,"import P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction","import P196.Actual196NongrowthAdjacency.TenThirteenFiveFourthBound"]));
  check("no-unproved-or-unavailable-tactic",!/\b(?:sorry|admit|by_contra|native_decide)\b|^\s*axiom\b/m.test(source));
  check("explicit-source-only-compatibility-note",source.includes("Task21 has four recorded compatibility sites")&&source.includes("SOURCE_ONLY_UNCOMPILED"));
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])
    check("four-complete-current-maps:"+map,eq(ex[map],api[map])&&eq(ex[map],binding[map]));
  check("full-endpoint-inventory",eq(ex.endpoints,endpoints)&&eq(api.endpoints,endpoints));
  const args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
  for(let i=0;i<2;i++){const e=endpoints[i];
    check("source-audit-equal:"+names[i],ex.raw_public_types[e]===ex.raw_expanded_types[e]);
    check("raw-trimmed-length:"+names[i],H(ex.raw_public_types[e]).bytes===[1313,2330][i]&&H(ex.full_public_types[e]).bytes===[1307,2324][i]);
    check("complete-callers:"+names[i],eq(ex.argument_order[e],args)&&ex.explicit_argument_counts[e]===9&&ex.calls[e]?.name===e&&eq(ex.calls[e]?.args,args));
  }
  check("numeric-imported-two",api.explicit_imported_types===2&&binding.explicit_imported_types===2&&api.full_type_count===2);
  check("exact-source-print-list",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
  check("exact-audit-print-list",eq([...audit.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),endpoints));
  for(const k of ["source_origin","audit_origin","source_origin_commit","audit_origin_commit"])check("strict-origin:"+k,api[k]===origin&&binding[k]===origin);
  for(const [kind,body] of [["source",source],["audit",audit]]){const h=H(body);
    check("actual-"+kind+"-binding",api[kind].commit===origin&&api[kind].path.includes("/sources/")&&api[kind].bytes===h.bytes&&api[kind].git_blob===h.git_blob&&api[kind].sha256===h.sha256&&eq(api[kind],binding[kind]));}
  check("exact-core-parent",binding.source_parent==="929b0e6c3d06bc3c1380054ed81020e63451e999"&&binding.source_git_metadata.commit.parents.length===1&&binding.source_git_metadata.commit.parents[0].sha===binding.source_parent);
  check("exact-core-tree",binding.source_git_metadata.commit.sha===origin&&binding.source_git_metadata.commit.tree.sha===binding.source_tree&&binding.source_git_metadata.walk.leaf.sha===binding.source_subtree&&!binding.source_git_metadata.tree.truncated);
  const leaves=binding.source_git_metadata.tree.tree.filter(x=>x.type==="blob");
  check("eight-core-leaves",leaves.length===8&&binding.source_whole_readbacks.length===8);
  for(const r of inputs.filter(x=>x.id.startsWith("current:"))){const leaf=leaves.find(x=>x.path===r.id.slice(8));check("actual-leaf:"+r.id,!!leaf&&leaf.sha===r.git_blob&&leaf.size===r.bytes);}
  const parent=extract(text("parent-source"),text("parent-audit"),parentModule),parentApi=json("parent-api");
  check("parent-current-origin",parentApi.source_origin==="54c50f796b89495520130581fcbb5aa9233c3869"&&dep.parent.source_origin===parentApi.source_origin&&dep.parent.author_final==="929b0e6c3d06bc3c1380054ed81020e63451e999");
  check("both-complete-parent-frames",extensions.frames.length===2);
  for(let i=0;i<2;i++){const t=extensions.frames[i],p=t.parent_raw_type,f=t.frame;
    const forward=p.slice(0,f.at)+f.after+p.slice(f.at+f.before.length),inverse=forward.slice(0,f.at)+f.before+forward.slice(f.at+f.after.length);
    check("complete-parent-type:"+i,parent.raw_public_types[t.parent_endpoint]===p&&parentApi.raw_public_types[t.parent_endpoint]===p&&H(p).bytes===[1275,2290][i]);
    check("exact-forward-frame:"+i,p.slice(f.at,f.at+f.before.length)===f.before&&forward===t.child_raw_type&&forward===ex.raw_public_types[t.child_endpoint]);
    check("exact-inverse-frame:"+i,inverse===p);
    check("only-guard-type-delta:"+i,H(forward).bytes-H(p).bytes===[38,40][i]);
    const d=decl.find(x=>x.name===names[i]).text,unpack=d.match(/obtain ⟨([\s\S]*?)⟩ :=/),ret=d.match(/exact ⟨([\s\S]*?)⟩\s*$/);
    const u=unpack?unpack[1].replace(/\s/g,"").split(","):[],r=ret?ret[1].replace(/\s/g,"").split(","):[];
    check("all-original-proof-items:"+i,u.length===[28,55][i]&&eq(r.slice(0,-1),u)&&r.at(-1)==="hselected"&&r.length===[29,56][i]);
    check("tuple-count-contract:"+i,t.parent_tuple_items===u.length&&t.child_tuple_items===r.length);
  }
  check("nested-q-guard-stays-inside-existential",extensions.frames[1].frame.before===") "&&extensions.frames[1].frame.at===extensions.frames[1].parent_raw_type.lastIndexOf(")")&&extensions.frames[1].frame.after===" ∧\n        (u = 1 → v = 0 ∧ w = 0)) ");
  check("standalone-same-clock-call",source.includes("(k-1) L b c p hcanP (by omega) hbb hcb hp.1 hp1 hp.2.2.1 hp.2.2.2"));
  check("full-chain-same-clock-call",source.includes("((k-1)-1) M v w q hcanQ (by omega) hv hw hq.1 hq1 hq.2.2.1 hq.2.2.2"));
  check("both-parent-APIs-called-directly",source.includes("OneFiveNineTwelveIncoming.actual196_one_five_nine_twelve_incoming\n      k W d hcanon hW h0 h1 h2 h3")&&source.includes("OneFiveNineTwelveIncoming.actual196_two_eleven_nine_four_growing_return_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
  const helper=decl[0].text;
  check("existing-no-fourteen-call",helper.includes("ZeroArmHighSecondChainObstruction.actual196_ten_thirteen_fourteen_impossible\n          k W d hcanon hW h0 h1"));
  check("existing-fourth-cap-call",helper.includes("TenThirteenFiveFourthBound.actual196_ten_thirteen_five_fourth_le_eight\n      k W d hcanon hW h0 h1"));
  check("binary-third-bit-explicit-cases",helper.includes("by_cases hz : b = 0")&&helper.includes("have hb1 : b = 1 := by omega")&&helper.includes("exact False.elim"));
  check("fourth-bit-from-exact-cap",helper.includes("(h3 : columnSum d W 3 = 7+9*c)")&&helper.includes("have hc0 : c = 0 := by omega"));
  const suppliers=[
    ["task14-current-source","task14-current-audit","task14-current-genuine","P196.Actual196NongrowthAdjacency.ZeroArmHighSecondChainObstruction"],
    ["task21-source","task21-audit","task21-genuine","P196.Actual196NongrowthAdjacency.TenThirteenFiveFourthBound"]
  ];
  for(let i=0;i<suppliers.length;i++){const [s,a,g,m]=suppliers[i],sx=extract(text(s),text(a),m),report=json(g),bound=dep.suppliers[i];
    for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("supplier-current-map:"+i+":"+map,eq(sx[map],report[map]));
    check("supplier-exact-consumed-type:"+i,sx.raw_public_types[bound.used_endpoint]===bound.complete_raw_type&&eq(sx.argument_order[bound.used_endpoint],bound.callers)&&bound.callers.length===8);
    check("supplier-exact-source-audit-pins:"+i,H(text(s)).git_blob===bound.source.git_blob&&H(text(a)).git_blob===bound.audit.git_blob);
    check("supplier-genuine-not-native:"+i,report.status==="SOURCE_API_PASS_NATIVE_PENDING"&&bound.status===report.status&&bound.native_accepted===false&&H(text(g)).git_blob===bound.genuine.git_blob);
  }
  check("task14-current-repair-origin",dep.suppliers[0].source_origin==="709d12001c07c661abdf2c8de66489ba1fd8daaa"&&dep.suppliers[0].audit_origin==="52b3f378f8e5dbf507dbbb3ea7f7a0ece4ad601f");
  const sites=text("task21-source").split("\n").map((s,i)=>s.includes("by_contra")?{line:i+1,text:s}:null).filter(Boolean);
  check("task21-four-current-compatibility-sites",eq(sites,dep.suppliers[1].known_compatibility_sites)&&eq(sites.map(s=>s.line),[271,309,347,384])&&dep.suppliers[1].current_compatible_successor_held===false);
  check("task21-original-origin",dep.suppliers[1].source_origin==="a71ec0faa4d563a8025881a135d0abe25ed6022e"&&dep.suppliers[1].audit_origin===dep.suppliers[1].source_origin);
  check("parent-genuine-remains-pending",dep.parent.genuine===null&&dep.parent.status==="SOURCE_AUTHOR_PASS_NATIVE_PENDING");
  check("native-readiness-explicitly-blocked",status.native_readiness==="BLOCKED_BY_KNOWN_SUPPLIER_COMPATIBILITY"&&binding.native_readiness===status.native_readiness&&!status.task21_compatibility_repaired&&!status.fixed_native_scope_changed);
  check("no-new-diagnostic-or-old-replay",status.new_scalar_diagnostics===0&&Object.values(status.actions).every(x=>x===0)&&dep.existing_supplier_proofs_replayed===false);
  check("source-independent-native-distinct",status.independent_review==="PENDING"&&!status.native_verified&&!binding.native_verified);
  const ga=json("actual196-one-six-twelve-correlated-growing-incoming-api"),gx=extract(text("one-six-correlated-source"),text("one-six-correlated-audit"),ga.module),gr=json("one-six-correlated-genuine");
  for(const map of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types"])check("recovered-gap-supplier-map:"+map,eq(gx[map],ga[map])&&eq(gx[map],gr[map]));
  const gn=ga.module+".actual196_one_six_twelve_correlated_growing_incoming",gt=gx.full_public_types[gn];
  check("recovered-terminal-seventeen-parameters",gt.includes("14+2*u+j")&&gt.includes("(j = 1 → b = 0 ∧ v = 0 ∧ t = 1)")&&gx.explicit_argument_counts[gn]===14);
  check("recovered-terminal-full-same-history",gt.includes("Canonical (orbit 196 (k-1)) p (W-1)")&&gt.includes("nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i")&&gt.includes("[1,a,b,v+j,t]"));
  check("recovered-gap-supplier-not-native",gr.status==="SOURCE_API_PASS_NATIVE_PENDING"&&ga.native_acceptance===false&&!source.includes("import "+ga.module));
  const even=json("actual196-ten-thirteen-five-even-four-step-frontier-api"),et=Object.values(even.full_public_types)[0];
  check("even-fourth-interface-not-applied-to-seven",et.includes("(hj : j ≤ 1)")&&et.includes("(h3 : columnSum d W 3 = 2*j)")&&!source.includes("TenThirteenFiveEvenFourStepFrontier"));
  check("authorship-attribution",dep.attribution.root_composition_route===true&&dep.attribution.prior_v1_parent_and_task21_authorship===true);
  return {schema:"p196-one-five-nine-twelve-selection-author-checks-v1",passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,checks,lean_executed:false,diagnostic_reexecuted:false,old_suite_replayed:false,native_acceptance:false,independent_review:false};
}
module.exports={checkSource};
