"use strict";
function checkIncoming(T,E,H){
 const checks=[],C=(name,pass)=>checks.push({name,pass:pass===true}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),J=k=>JSON.parse(T[k]);
 for(const r of E.references)C("whole input "+r.id,eq(H(T[r.id]),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 const src=T.source,audit=T.audit,api=J("api"),binding=J("binding"),prov=J("provenance"),union=J("provider_union"),supplier=union.providers.find(x=>x.module==="P196.Direct196Nongrowth.FiveSmallIncoming");
 C("actual source core",E.core.sha===api.source_origin_commit&&E.core.sha===api.audit_origin_commit&&binding.source_core===E.core.sha&&binding.source_tree===E.core.tree.sha&&!api.binding_pending);
 for(const role of ["source","audit"]){const leaf=E.source_leaves[role==="source"?0:1].leaf;C("actual "+role+" Git leaf",leaf.sha===H(T[role]).git_blob&&leaf.size===H(T[role]).bytes);C(role+" exact API pin",eq(H(T[role]),api[role+"_pin"]));}
 C("sole accepted import",eq(src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.FiveSmallIncoming"]));
 C("audit sole current import",eq(audit.match(/^import .+$/gm),["import "+api.module]));
 C("accepted supplier body identity",supplier.source.sha256===H(T.supplier).sha256&&supplier.source.git_blob===H(T.supplier).git_blob&&supplier.source.bytes===H(T.supplier).bytes);
 C("accepted supplier immutable receipt",supplier.acceptance.record.commit===prov.accepted_public_supplier.acceptance.record.commit&&supplier.acceptance.record.git_blob===prov.accepted_public_supplier.acceptance.record.git_blob);
 C("reuse accepted public cover once",src.split("Direct196Nongrowth.FiveSmallIncoming.five_small_incoming_cover").length===2&&T.supplier.includes("theorem five_small_incoming_cover"));
 for(const h of E.literal_helpers){C("literal helper source "+h.name,src.includes(h.text));C("literal helper accepted donor "+h.name,T.task19.includes(h.text));const pinned=prov.literal_helpers.find(x=>x.name===h.name);C("literal helper pin "+h.name,eq(H(h.text),{bytes:pinned.bytes,sha256:pinned.sha256,git_blob:pinned.git_blob}));}
 const pub=[...src.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:api.module+"."+m[1],raw:src.slice(m.index+m[0].length,src.indexOf(":=",m.index))}));
 const ex=[...audit.matchAll(/^example\b/gm)].map(m=>({raw:audit.slice(m.index+m[0].length,audit.indexOf(":=",m.index)),body:audit.slice(audit.indexOf(":=",m.index))}));
 C("exact two public endpoints",eq(pub.map(x=>x.name),api.endpoints)&&ex.length===2&&api.explicit_imported_types===2);
 for(let i=0;i<pub.length;i++){const q=pub[i];C("full source raw "+q.name,q.raw===api.raw_public_types[q.name]);C("full audit raw "+q.name,ex[i].raw===api.raw_expanded_types[q.name]);C("complete trimmed type equality "+q.name,q.raw.trim()===ex[i].raw.trim()&&q.raw.trim()===api.full_public_types[q.name]&&q.raw.trim()===api.full_expanded_types[q.name]);C("all explicit arguments "+q.name,api.argument_order[q.name].length===api.explicit_argument_counts[q.name]&&api.explicit_argument_counts[q.name]===[8,9][i]);C("literal imported caller "+q.name,audit.includes("exact "+q.name+" "+api.argument_order[q.name].join(" ")));C("source axiom-print "+q.name,src.split("#print axioms "+q.name).length===2);C("audit axiom-print "+q.name,audit.split("#print axioms "+q.name).length===2);}
 C("all carry correlations retained",src.includes("[2,10,15,4+5*a]")&&src.includes("[0,0,1,1,a]")&&src.includes("[0,1,1,0,0]"));
 C("same canonical predecessor at exact clock",api.full_public_types[api.endpoints[1]].includes("Canonical (orbit 196 (k-1)) p W"));
 C("complete all-column join",api.full_public_types[api.endpoints[1]].includes("(∀ i : Nat, i < W →\n          nextColumns (columnSum p W) W i = columnSum d W i)"));
 C("actual carry chosen for surviving bit",src.includes("refine ⟨hng,hwidth,carry p 4,hl4b,?_,?_,?_⟩"));
 C("growth exclusion derives from public cover",src.includes("rcases hg with ⟨_hg,_hwidth,_hp0,_hl1,hcases⟩")&&src.includes("rcases hcases with hzero | hnine"));
 C("width5/6 reflection and width7 parity",src.includes("ha.2.2.2.1 1")&&src.includes("ha.2.2.2.1 2")&&src.includes("ha.2.2.2.2 3")&&src.includes("(9 : Nat)%2 = 0"));
 C("clock10 uses same predecessor canonical bound",src.includes("canonical_clock_width_upper (k-1) W p hcanP")&&api.full_public_types[api.endpoints[1]].includes("8 ≤ W ∧ 10 ≤ k"));
 C("no extra assumptions or admitted proofs",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(src)&&!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(audit));
 C("new scalar exact recorded supports",eq(E.scalar_support,{third:[[15,1,0]],fourth:[[4,0,0],[9,1,0]]}));
 const scalar=J("scalars");C("scalar evidence only",JSON.stringify(scalar).includes("15")&&E.scalar_diagnostics_previously_computed===true);
 C("uncompiled distinction preserved",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false&&binding.native_acceptance===false&&E.native_acceptance===false);
 return{schema:"p196-five-one-eleven-nine-author-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false};
}module.exports={checkIncoming};