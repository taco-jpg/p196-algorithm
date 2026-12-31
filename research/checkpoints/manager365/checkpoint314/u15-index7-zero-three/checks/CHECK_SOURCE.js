"use strict";
return function check(I,H,S,G) {
 const out=[];const add=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const ids=(a,b)=>!!a&&!!b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const ds=S.scan(I.source),pd=S.scan(I.parent),ports=S.scan(I.parentRaw).find(x=>x.name==="EightFifteenEightPorts");
 const api=JSON.parse(I.api),inv=JSON.parse(I.inverse);
 const ownImport="import P196.Direct196Nongrowth.TwoEntryActualTenEightResidualReturns\n";
 const imported=I.usedSources.filter(s=>/zero-reflected|three-low/.test(s.label)).flatMap(s=>S.scan(s.body).filter(d=>!d.private));
 const qs=s=>[...s.matchAll(/^#print axioms (\S+)/gm)].map(m=>m[1]);
 add("source selected whole identity",ids(H.ident(I.source),api.selected_source));
 add("raw parent source exact",H.ident(I.parentRaw).git_blob==="756988e7c8a31e55ba1504d68dd4301acc6c54d4");
 add("Actual parent source exact",H.ident(I.parent).git_blob==="4754fa4a76c3594be2df8f6a8b6a0196360dc3b1");
 add("inherited211 full audit exact",H.ident(I.parentAudit).git_blob==="24fcd6d03b15ef96425ea00660faa6da37f1fc28");
 add("three direct imports exact",eq([...I.source.matchAll(/^import (\S+)\s*$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.TwoEntryActualTenEightResidualPorts","P196.Direct196Nongrowth.TwoEntryTenOneExitReturnCore","P196.Direct196Nongrowth.TwoEntryTenOneThreeReturnCore"]));
 add("source options unchanged",eq([...I.source.matchAll(/^set_option (.+)$/gm)].map(x=>x[1]),["autoImplicit false","Elab.async false"]));
 add("no sorry/admit/native_decide/new axiom",!/\b(sorry|admit|native_decide)\b/.test(I.source)&&!/^\s*(axiom|opaque)\b/m.test(I.source));
 add("six complete new declarations",ds.length===6&&ds.every(x=>!x.private));
 add("48 new explicit arguments",ds.reduce((n,x)=>n+x.arity,0)===48);
 add("three new predicate bodies",ds.filter(x=>x.kind==="def").length===3);
 for(const d of ds){
  const a=api.public.find(x=>x.qualified===d.qualified);
  add("complete API header "+d.name,!!a&&a.header===d.header);
  add("complete API type/body "+d.name,!!a&&a.type===d.type&&a.body===d.body&&a.declaration===d.declaration);
  add("complete API binders/arguments "+d.name,!!a&&a.binders===d.binders&&a.arity===d.arity&&eq(a.args,d.args));
  add("API exact source owner "+d.name,!!a&&ids(a.source,H.ident(I.source)));
  const section=G.section([d]);
  add("public exact full assertion "+d.name,I.publicAudit.includes(section));
  add("full exact full assertion "+d.name,I.fullAudit.includes(section));
 }
 for(const a of api.used_defining_declarations){
  const s=I.usedSources.find(x=>H.ident(x.body).git_blob===a.source.git_blob),d=s?S.scan(s.body).find(x=>x.qualified===a.qualified):undefined;
  add("used owner exact "+a.name,!!s&&ids(H.ident(s.body),a.source));
  add("used complete header/type "+a.name,!!d&&a.header===d.header&&a.type===d.type);
  add("used full body and arguments "+a.name,!!d&&a.body===d.body&&a.declaration===d.declaration&&eq(a.args,d.args));
 }
 add("six exact reused public records",imported.length===6&&imported.reduce((n,x)=>n+x.arity,0)===48);
 add("public audit reconstructs exactly",I.publicAudit===ownImport+"\n"+G.section(ds));
 add("imported audit reconstructs exactly",I.importedAudit===ownImport+"\n"+G.section(imported));
 add("combined audit reconstructs exactly",I.fullAudit===ownImport+I.parentAudit+"\n\n"+G.section(imported)+"\n"+G.section(ds));
 add("entire parent audit literal",I.fullAudit.includes(I.parentAudit));
 add("223 distinct complete query names",qs(I.fullAudit).length===223&&new Set(qs(I.fullAudit)).size===223);
 add("public query order exact",eq(qs(I.publicAudit),ds.map(d=>d.qualified)));
 add("full inherited and added order exact",eq(qs(I.fullAudit),qs(I.parentAudit).concat(imported.map(d=>d.qualified),ds.map(d=>d.qualified))));
 add("inventory full counts",api.inventory.full.queries===223&&api.inventory.full.args===1722&&api.inventory.full.bodies===121);
 add("true inherited plus explicit argument sum",1626+imported.reduce((n,d)=>n+d.arity,0)+ds.reduce((n,d)=>n+d.arity,0)===1722);
 add("true inherited plus full-body sum",114+imported.filter(d=>d.kind==="def").length+ds.filter(d=>d.kind==="def").length===121);
 for(const [name,body] of [["public",I.publicAudit],["imported",I.importedAudit]]){
  add(name+" own namespaces open before every assertion", (name==="public"?ds:imported).every(d=>body.indexOf("open "+d.namespace)<body.indexOf("#print axioms "+d.qualified)&&body.indexOf("open "+d.namespace)>=0));
 }
 const original=pd.find(x=>x.name==="retain_same_ten_eight_residual"),endpoint=ds.find(x=>x.name==="retain_same_ten_eight_residual_return");
 add("literal original nine inputs",endpoint.binders===original.binders&&endpoint.arity===9&&eq(endpoint.args,original.args));
 add("original nine API exact",api.original_nine.old===original.binders&&api.original_nine.selected===endpoint.binders&&api.original_nine.new_arity===9);
 add("single call to selected original parent",endpoint.body.split("retain_same_ten_eight_residual t P d p g ht old fourth start").length-1===1);
 for(const [n,p,key] of [["TenEightResidualReturnPhaseAt","TenEightResidualPhaseAt","pointwise"],["ActualTenEightResidualReturnHistory","ActualTenEightResidualHistory","endpoint"]]){
  const d=ds.find(x=>x.name===n),old=pd.find(x=>x.name===p),c=inv[key];
  add("literal retained parent body "+n,c.old===old.body&&d.body===c.new_prefix+c.old+"\n"+c.new_tail);
  add("whole old result first "+n,d.body.startsWith(p+" "));
  add("same old explicit parameters "+n,d.binders===old.binders&&eq(d.args,old.args));
 }
 add("exact one-file additive inverse",inv.source.body===I.source&&ids(inv.source.identity,H.ident(I.source))&&inv.operation==="ADD_ONE_NEW_SOURCE_AND_EXACT_AUDITS");
 add("inverse source removal does not edit parent",ids(inv.unchanged_parent.source,H.ident(I.parent))&&ids(inv.unchanged_parent.raw_source,H.ident(I.parentRaw)));
 add("same complete PostReturn assertion retained",I.parentAudit.includes(api.retained_post_return.complete_body_assertion)&&I.fullAudit.includes(api.retained_post_return.complete_body_assertion));
 const core=ds.find(x=>x.name==="eight_low_return_from_ports").body;
 for(const [label,span] of [
  ["room from exact existing system","have lower := system.1\n  have width := system.2.1\n  have room : 8 < W := by omega"],
  ["same physical context","have ctx := system.2.2.1"],
  ["actual h reflected bound","carry_bounded h P ah.2.2.1 (P - 8)"],
  ["actual p reflected bound","carry_bounded p P ap.2.2.1 (P - 8)"],
  ["complete low-exit field","exited.1.1"],
  ["existing zero theorem instantiated at7","zero_back_low_exit_following_nine W P q h p g 7 ctx room (zeroState selected)"],
  ["existing three theorem instantiated at7","three_low_following_return W P q h p g 7 ctx room (threeState selected)"],
  ["same first-return full PostReturn","same_post_return W P q h p g 7 returnIndex ctx first"],
  ["same arbitrary exit full PostReturn","same_post_return W P q h p g (3 + k) returnIndex ctx first"],
  ["original complete five modes","rcases modes with band | six | seven | eight | nine"],
  ["original first-exit alternatives","offsets k hk exited before"],
  ["same physical return shifted only by k4","simpa only [four] using first"]])add("thin proof "+label,core.includes(span));
 add("no new following-column transition proof",!/next_column_no_overflow|next_column_overflow|folded_carry_transition|actual_ng_cell|native_decide/.test(core));
 const enrich=ds.find(x=>x.name==="enrich_same_ten_eight_residual_return").body;
 add("actual uses the same retained system",enrich.includes("have system := (eight q8).1"));
 add("actual uses the same retained q6=8 ports",enrich.includes("have selected := residual q8 u15 q68"));
 add("actual has no new canonical/predecessor",!/canonical_exists|canonical_unique|previous_columns|actual_ten_eighteen/.test(enrich));
 add("actual uses old a/r/u/v/q/h without replacement",enrich.includes("(columnSum a L) (columnSum r M) (columnSum u U)\n      (columnSum v V) (columnSum w W) (columnSum d P) p g"));
 const fieldFn=Function("return ("+I.fieldParser+");")();
 const pattern=(body,needle)=>{const a=body.indexOf("⟨",body.indexOf(needle)),b=body.indexOf("⟩",a);return body.slice(a+1,b).split(",").map(x=>x.trim());};
 add("raw36-field port extraction",fieldFn(ports.body).length===36&&pattern(core,"rcases ports with").length===36);
 add("same87-field pointwise extraction",fieldFn(pd.find(x=>x.name==="TenEightResidualPhaseAt").body).length===87&&pattern(enrich,"rcases history with").length===87);
 add("same35-field endpoint extraction",fieldFn(pd.find(x=>x.name==="ActualTenEightResidualHistory").body).length===35&&pattern(endpoint.body,"rcases selected with").length===35);
 add("complete89-field pointwise result",fieldFn(ds.find(x=>x.name==="TenEightResidualReturnPhaseAt").body).length===89);
 add("complete37-field endpoint result",fieldFn(ds.find(x=>x.name==="ActualTenEightResidualReturnHistory").body).length===37);
 const ctor=(body)=>{const a=body.lastIndexOf("exact ⟨")+7,b=body.indexOf("⟩",a);return body.slice(a,b).split(",").map(x=>x.trim());};
 add("pointwise constructor all old fields in order",eq(ctor(enrich),["retained"].concat(pattern(enrich,"rcases history with"),["returns"])));
 add("endpoint constructor all old fields in order",eq(ctor(endpoint.body),["parent"].concat(pattern(endpoint.body,"rcases selected with"),["enrich"])));
 const data=ds.find(x=>x.name==="EightLowReturnData").body;
 add("q7=8 or q7=7/g7=0 stays conditional",data.includes("((q 7 = 8 ∨ (q 7 = 7 ∧ g 7 = 0)) →"));
 add("q7=7/g7=3 stays conditional",data.includes("((q 7 = 7 ∧ g 7 = 3) →"));
 add("both delayed and immediate return possibilities",data.includes("(returnIndex = 8 ↔ g 8 = 10)")&&data.includes("(returnIndex ≠ 8 → 9 ≤ returnIndex)"));
 add("later first-exit alternatives retained",data.includes("(5 ≤ k ∧ (q 7 = 1 ∨ q 7 = 6 ∨ q 7 = 9 ∨ q 7 = 10))"));
 add("no mixed g1/g2 exclusion",!data.includes("g 7 ≠ 1")&&!data.includes("g 7 ≠ 2"));
 add("not a branch impossibility theorem",!ds.some(d=>d.type.trim()==="False"||d.type.trim()==="¬"));
 return {schema:"p196.q6-eight.index-seven-return.author-checks.v1",status:"SOURCE_ONLY_UNCOMPILED",passed:out.filter(x=>x.pass).length,total:out.length,failed:out.filter(x=>!x.pass),checks:out,native:0};
};