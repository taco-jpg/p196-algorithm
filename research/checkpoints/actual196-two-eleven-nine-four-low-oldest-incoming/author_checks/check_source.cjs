"use strict";
const C={"origin":"0373452a0b1b48fe3b1378f24a3adc0c10b5c882","module":"P196.Actual196NongrowthAdjacency.TwoElevenNineFourLowOldestIncoming","tree":"383a997c0a7aec99393f00ee10d1058f88922635","subtree":"e5d60b5b64368afff5ab2f9f987bb310cff158b6","parent":"da50e432362b8675427eb4381f9bc3ab27e1e517"};

function checkSource(inputs,{H,extract,declarations}) {
 const checks=[],R=Object.fromEntries(inputs.map(r=>[r.id,r])),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),check=(id,ok)=>checks.push({id,ok:!!ok});
 const text=id=>{if(!R[id])throw Error(id);return R[id].content;},json=id=>JSON.parse(text(id));
 check("unique-full-inputs",Object.keys(R).length===inputs.length);
 for(const r of inputs){const p=H(r.content);check("whole-input:"+r.id,r.complete===true&&p.bytes===r.bytes&&p.sha256===r.sha256&&p.git_blob===r.git_blob&&/^[0-9a-f]{40}$/.test(r.ref));}
 const s=text("current:sources/TwoElevenNineFourLowOldestIncoming.lean.txt"),a=text("current:sources/ImportedAudit.lean.txt"),api=json("current-bound-api"),b=json("current-binding"),dep=json("current:DEPENDENCY_BINDINGS.json"),status=json("current:SOURCE_STATUS.json"),ext=json("current:PARENT_TYPE_EXTENSION.json");
 const ex=extract(s,a,C.module),ds=declarations(s),ep=ex.endpoints[0],raw=ex.raw_public_types[ep];
 const parentApi=json("parent-api"),supplierApi=json("classifier-api"),pe=extract(text("parent-source"),text("parent-audit"),parentApi.module),se=extract(text("classifier-source"),text("classifier-audit"),supplierApi.module),pEp=pe.endpoints[0],sEp=se.endpoints[0],parentRaw=pe.raw_public_types[pEp],supplierRaw=se.raw_public_types[sEp];
 check("one-public-no-reproved-helpers",ds.length===1&&!ds[0].private&&ds[0].name==="actual196_two_eleven_nine_four_low_oldest_incoming");
 check("exact-two-imports",eq(s.split("\n").filter(l=>l.startsWith("import ")),dep.direct_imports.map(n=>"import "+n))&&eq(dep.direct_imports,["P196.Actual196NongrowthAdjacency.TwoElevenNineFourHighSecondReturnFrontier","P196.Actual196NongrowthAdjacency.TenFiveSevenNineIncoming"]));
 check("no-unavailable-tactics",!/\b(?:by_contra|native_decide|sorry|admit|axiom)\b/.test(s));
 check("one-numeric-imported-audit",api.explicit_imported_types===1&&typeof api.explicit_imported_types==="number"&&(a.match(/^example\b/gm)||[]).length===1);
 for(const f of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts","calls"]){check("full-current-api:"+f,eq(api[f],ex[f]));check("full-current-binding:"+f,eq(b[f],ex[f]));check("full-parent-api:"+f,eq(parentApi[f],pe[f]));check("full-classifier-api:"+f,eq(supplierApi[f],se[f]));}
 check("raw-audit-literal",raw===ex.raw_expanded_types[ep]&&ex.full_public_types[ep]===ex.full_expanded_types[ep]);
 check("raw6913-c9",H(raw).bytes===6913&&ex.explicit_argument_counts[ep]===9);
 const args=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 check("exact-nine-caller-order",eq(ex.argument_order[ep],args)&&eq(ex.calls[ep],{name:ep,args}));
 check("both-complete-axiom-prints",eq(s.match(/^#print axioms .+$/gm),["#print axioms "+ep])&&eq(a.match(/^#print axioms .+$/gm),["#print axioms "+ep]));
 check("strict-current-origin-aliases",api.source_origin===C.origin&&api.audit_origin===C.origin&&b.source_origin===C.origin&&b.audit_origin===C.origin&&b.reviewed_commit===C.origin);
 for(const [kind,body] of [["source",s],["audit",a]])check("exact-"+kind+"-object",eq(api[kind],b[kind])&&api[kind].origin===C.origin&&api[kind].path.includes("/sources/")&&eq(H(body),{bytes:api[kind].bytes,sha256:api[kind].sha256,git_blob:api[kind].git_blob}));
 check("actual-tree-parent",b.actual_core_tree===C.tree&&b.actual_core_subtree===C.subtree&&eq(b.sole_parent,[C.parent]));
 check("eight-core-whole-reads",b.all_current_core_files.length===8&&b.full_source_and_audit_read===true&&b.core_leaf_authentication===true);
 for(const x of b.all_current_core_files){const r=inputs.find(r=>r.ref===C.origin&&r.path===x.path);check("actual-core-leaf:"+x.path,!!r&&r.bytes===x.bytes&&r.sha256===x.sha256&&r.git_blob===x.git_blob);}
 check("direct-supplier-source-origins",parentApi.source_origin===dep.parent.source.ref&&parentApi.audit_origin===dep.parent.audit.ref&&supplierApi.source_origin===dep.classifier.source.ref&&supplierApi.audit_origin===dep.classifier.audit.ref);
 for(const [prefix,definition] of [["parent",dep.parent],["classifier",dep.classifier]])for(const kind of ["source","audit","api"]){const r=R[prefix+"-"+kind];check("full-dependency-pin:"+prefix+":"+kind,r.ref===definition[kind].ref&&r.path===definition[kind].path&&r.bytes===definition[kind].bytes&&r.git_blob===definition[kind].git_blob&&r.sha256===definition[kind].sha256);}

 check("actual-whole-parent-type",ext.parent_endpoint===pEp&&ext.parent_raw_type===parentRaw&&ext.child_endpoint===ep&&ext.child_raw_type===raw);
 const at=ext.insert_at_character,added=ext.inserted_text;
 check("exact-forward-type-frame",parentRaw.slice(0,at)+added+parentRaw.slice(at)===raw);
 check("exact-inverse-type-frame",raw.slice(0,at)+raw.slice(at+added.length)===parentRaw&&ext.inverse_exact===true);
 check("full-raw-byte-extension",H(parentRaw).bytes===5765&&H(added).bytes===1148&&H(raw).bytes===6913&&ext.parent_raw_bytes===5765&&ext.inserted_bytes===1148&&ext.child_raw_bytes===6913);
 check("both-old-parentheses-preserved",parentRaw.slice(at)===")) "&&raw.endsWith("))) ")&&ext.original_two_closing_parentheses_preserved===true);
 const start=supplierRaw.indexOf(":\n    (k-1) < k"),full=supplierRaw.slice(start+2).trim(),mapped=full.replace(/\b[A-Za-z_][A-Za-z0-9_]*\b/g,w=>Object.hasOwn(ext.alpha_mapping,w)?ext.alpha_mapping[w]:w);
 check("whole-classifier-conclusion-transport",start>=0&&full===ext.full_supplier_conclusion&&mapped===ext.full_mapped_supplier_conclusion&&added===" ∧\n        (a4 = 0 →\n          "+mapped+")");
 check("exact-clock-alpha-map",ext.alpha_mapping.k==="((((((k-1)-1)-1)-1)-1)-1)"&&ext.alpha_mapping.W==="(M-1)"&&ext.alpha_mapping.d==="r4"&&ext.alpha_mapping.p==="r5");
 check("exact-width-and-bit-alpha-map",eq([ext.alpha_mapping.L,ext.alpha_mapping.a,ext.alpha_mapping.b,ext.alpha_mapping.t],["N","a5","b5","t5"]));
 const tuple=x=>x.split(",").map(x=>x.trim()),obt=[...s.matchAll(/obtain ⟨([\s\S]*?)⟩ :=/g)].map(m=>tuple(m[1])),ref=[...s.matchAll(/refine ⟨([\s\S]*?)⟩/g)].map(m=>tuple(m[1])),outs=[...s.matchAll(/exact ⟨([\s\S]*?)⟩/g)].map(m=>tuple(m[1]));
 const parentOut=[...text("parent-source").matchAll(/exact ⟨([\s\S]*?)⟩/g)].map(m=>tuple(m[1])).at(-1);
 check("actual57-parent-tuple",ext.old_outer_tuple.length===57&&eq(ext.old_outer_tuple,parentOut));
 check("full57-unpack",obt.length===2&&eq(obt[0],ext.old_outer_tuple));
 check("full46-conditional-unpack",ext.old_conditional_tuple.length===46&&eq(obt[1],ext.old_conditional_tuple));
 check("full46-plus-one-reconstruction",ref.length===1&&eq(ref[0],[...ext.old_conditional_tuple,"?_"]));
 check("full57-outer-reconstruction",outs.length===1&&eq(outs[0],[...ext.old_outer_tuple.slice(0,-1),"hreturn'"]));
 check("nested-guard-order",s.indexOf("intro hu1")<s.indexOf(":= hreturn hu1")&&s.indexOf(":= hreturn hu1")<s.indexOf("intro ha40"));
 check("same-row-cells",s.includes("have hcells := hpR4\n    simp only [List.cons.injEq,and_true] at hcells\n    rcases hcells with ⟨hr40,hr41,hr42,hr43⟩"));
 check("only-a4-numeral-specialization",s.includes("have hr41' : columnSum r4 (M-1) 1 = 5")&&s.includes("simpa only [ha40,Nat.mul_zero,Nat.add_zero] using hr41"));
 check("SAME-r4-exact-clock-call",s.includes("TenFiveSevenNineIncoming.actual196_ten_five_seven_nine_growing_incoming\n      ((((((k-1)-1)-1)-1)-1)-1) (M-1) r4 hcR4 hM1ge9 hr40 hr41' hr42 hr43"));
 check("parent-used-on-original-row",s.includes("TwoElevenNineFourHighSecondReturnFrontier.actual196_two_eleven_nine_four_high_second_return_frontier\n      k W d hcanon hW h0 h1 h2 h3"));
 check("no-new-clock-omega",!s.includes("omega"));
 check("all-old-parent-data-literal",raw.slice(0,at)===parentRaw.slice(0,at)&&raw.slice(at+added.length)===parentRaw.slice(at));
 check("both-source-only-suppliers",dep.parent.genuine==="PENDING"&&dep.classifier.genuine==="PENDING"&&!dep.parent.native&&!dep.classifier.native);
 check("Task40-debt-retained",dep.supplier_task40.whole_genuine_held===false&&dep.supplier_task40.later_repair_held===false&&dep.supplier_task40.known_sites.by_contra===7);
 check("historical-Task21-Root-owned",dep.task21.owner==="Root"&&dep.task21.successor_held===false);
 check("both-other-arms-retained",status.outer_u_zero==="retained"&&status.terminal_a4_one==="retained");
 check("source-only-status",status.status==="SOURCE_ONLY_UNCOMPILED"&&status.independent_review==="PENDING"&&!status.native_acceptance&&!b.native_verified);
 check("zero-forbidden-actions",Object.values(status.actions).every(x=>x===0)&&Object.values(b.actions).every(x=>x===0)&&dep.existing_theorems_reproved===false&&dep.scalar_census===0);
 return{schema:"p196-low-oldest-attachment-author-checks-v1",checks,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok).length,native_acceptance:false,lean_executed:false,scalar_census_executed:false,old_suite_replayed:false};
}
module.exports={checkSource};
