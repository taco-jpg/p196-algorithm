function reviewHighFifteen(inputs, manifest, H, S, P) {
  const checks = [];
  const add = (name, ok) => checks.push({name, ok: !!ok});
  const eq = (name, x, y) => add(name, JSON.stringify(x) === JSON.stringify(y));
  const norm = s => P.mask(s).replace(/exact @/g, "exact ").replace(/\s+/g, " ").trim();
  const trim = s => s.slice(0, P.mask(s).trimEnd().length).trimEnd();
  const idCheck = (label, body, expected) => { const got=H.ident(body); for(const k of ["bytes","sha256","git_blob"])eq(label+":"+k,got[k],expected[k]); };
  for (const item of manifest) {
    if(typeof inputs[item.role] !== "string") throw Error("Missing exact input "+item.role);
    idCheck("input:"+item.role, inputs[item.role], item.identity);
  }
  const M = JSON.parse(inputs.AUTHOR_COMPLETE), receipt=JSON.parse(inputs.AUTHOR_RECEIPT);
  eq("author-record-count",M.records.length,16);
  eq("receipt-record-count",receipt.members.length,16);
  eq("author-complete-join",H.ident(inputs.AUTHOR_COMPLETE),receipt.complete);
  for(const record of M.records) {
    idCheck("author-member:"+record.role,record.body,record.identity);
    eq("author-member-external:"+record.role, record.body, inputs[record.role]);
    const r=receipt.members.find(x=>x.role===record.role);
    add("receipt-member-present:"+record.role,!!r);
    if(r) { eq("receipt-member-id:"+record.role,r.identity,record.identity); eq("receipt-member-path:"+record.role,r.path,record.path); }
  }
  const src=inputs.SOURCE, api=JSON.parse(inputs.API), inverse=JSON.parse(inputs.INVERSE);
  const ds=S.scan(src).map(d=>({...d,body:trim(d.body),declaration:trim(d.declaration)}));
  const pubs=ds.filter(d=>!d.private), own=new Map(ds.map(d=>[d.name,d]));
  const ownNs=ds[0].namespace;
  eq("source-namespace",ownNs,"Direct196Nongrowth.TwoEntryDirectFlatHighFifteenCluster");
  eq("own-declarations",ds.length,16);eq("own-private",ds.filter(d=>d.private).length,10);eq("own-public",pubs.length,6);
  eq("public-args",pubs.reduce((n,d)=>n+d.arity,0),93);
  eq("own-public-defs",pubs.filter(d=>d.kind==="def").length,3);
  eq("imports",src.match(/^import .+$/gm),["import P196.Direct196Nongrowth.TwoEntryDirectFlatHighTransport","import P196.Direct196Nongrowth.TwoEntryReversedClusterCertificate"]);
  eq("options",src.match(/^set_option .+$/gm),["set_option autoImplicit false","set_option Elab.async false"]);
  add("no-bypass-token",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(P.mask(src)));
  add("no-new-variable-command",!/^variable[s]?\b/m.test(P.mask(src)));
  for(const d of ds) {
    const a=api.declarations.find(x=>x.name===d.name);add("own-api-present:"+d.name,!!a);
    if(!a)continue;
    for(const k of ["name","qualified","namespace","private","kind","header","binders","args","arity","type","body","declaration","offset"])eq("own-api:"+d.name+":"+k,d[k],a[k]);
    eq("own-api-owner:"+d.name,a.owner,H.ident(src).git_blob);
    eq("own-literal-span:"+d.name,src.slice(d.offset,d.offset+d.declaration.length),d.declaration);
  }
  const audits={PUBLIC:P.blocks(inputs.PUBLIC),FULL:P.blocks(inputs.FULL),HIGH_FULL:P.blocks(inputs.HIGH_FULL),CLUSTER_FULL:P.blocks(inputs.CLUSTER_FULL)};
  const counts=a=>[a.length,a.reduce((n,d)=>n+d.args.length,0),a.filter(d=>/\b(?:Iff\.)?rfl\b/.test(P.mask(d.proof)) || (d.query==="Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits"&&norm(d.proof)==="constructor · intro h exact ⟨h.width, h.columns, h.carry_bounds, h.digits⟩ · rintro ⟨width, columns, carry_bounds, digits⟩ exact ⟨width, columns, carry_bounds, digits⟩")).length];
  for(const [role,expected]of [["PUBLIC",[6,93,3]],["FULL",[426,4221,242]],["HIGH_FULL",[366,3350,206]],["CLUSTER_FULL",[386,3675,219]]])eq("audit-counts:"+role,counts(audits[role]),expected);
  const full=new Map(audits.FULL.map(a=>[a.query,a]));
  eq("full-query-unique",full.size,426);eq("full-query-inventory",audits.FULL.map(a=>a.query),api.full_query_inventory);
  function compareContract(label,d,a) {
    add(label+":present",!!a);if(!a)return;
    eq(label+":binders",norm(a.binders),norm(d.binders));eq(label+":args",a.args,d.args);
    if(d.kind==="theorem") {eq(label+":type",norm(a.type),norm(d.type));eq(label+":application",norm(a.proof),norm("exact "+d.qualified+" "+d.args.join(" ")));}
    else {const op=d.type==="Prop"?"↔":"=";eq(label+":body",norm(a.type),norm(d.qualified+" "+d.args.join(" ")+" "+op+" ("+d.body+")"));eq(label+":reflexive",norm(a.proof),op==="↔"?"exact Iff.rfl":"exact rfl");}
  }
  for(let i=0;i<pubs.length;i++){
    const d=pubs[i];eq("public-order:"+d.name,audits.PUBLIC[i].query,d.qualified);
    compareContract("public-contract:"+d.name,d,audits.PUBLIC[i]);compareContract("full-own-contract:"+d.name,d,full.get(d.qualified));
    for(const role of ["PUBLIC","FULL"])add("own-namespace-before:"+role+":"+d.name,audits[role].find(a=>a.query===d.qualified).opens.includes(ownNs));
  }
  for(let i=0;i<audits.HIGH_FULL.length;i++){
    const p=audits.HIGH_FULL[i],f=audits.FULL[i];
    eq("high-query:"+i,f.query,p.query);eq("high-block-literal:"+i,f.block,p.block);
  }
  let shared=0,added=0;const highNames=new Set(audits.HIGH_FULL.map(a=>a.query));
  for(let i=0;i<audits.CLUSTER_FULL.length;i++){
    const p=audits.CLUSTER_FULL[i],f=full.get(p.query);add("cluster-query:"+i,!!f);if(f)eq("cluster-block:"+i,norm(f.block),norm(p.block));
    if(highNames.has(p.query))shared++;else added++;
  }
  eq("cluster-shared",shared,332);eq("cluster-added",added,54);
  for(const role of ["PUBLIC","FULL"]){
    add("imports-before-examples:"+role,!/^import\b/m.test(inputs[role].slice(inputs[role].indexOf("example"))));
    add("canonical-carry-owner:"+role,!/\bFoldedDecimal\.carry\b/.test(P.mask(inputs[role])));
  }
  eq("source-forward-construction",inverse.source_parts.join("\n\n")+"\n",src);
  eq("source-reverse-construction",inverse.source_parts.map(p=>src.includes(p)),inverse.source_parts.map(()=>true));
  eq("inverse-source",inverse.source,H.ident(src));eq("inverse-public",inverse.public_audit,H.ident(inputs.PUBLIC));eq("inverse-full",inverse.full_audit,H.ident(inputs.FULL));
  const byPin=new Map(manifest.map(x=>[x.identity.git_blob,inputs[x.role]]));
  for(const c of api.copied_private) {
    const body=byPin.get(c.source.git_blob);add("copy-owner:"+c.name,typeof body==="string");if(!body)continue;
    const candidates=S.scan(body), donor=candidates.find(d=>d.name===c.name);
    add("copy-present:"+c.name,!!donor);if(donor)eq("copy-donor:"+c.name,trim(donor.declaration),c.declaration);
    eq("copy-selected:"+c.name,own.get(c.name).declaration,c.declaration);eq("copy-identity:"+c.name,H.ident(c.declaration),c.identity);
  }
  eq("copy-count",api.copied_private.length,9);
  for(const d of api.used_contracts){
    const source=byPin.get(d.owner);add("used-owner:"+d.qualified,typeof source==="string");if(!source)continue;
    idCheck("used-owner-id:"+d.qualified,source,d.identity);
    eq("used-span:"+d.qualified,source.slice(d.offset,d.offset+d.declaration.length),d.declaration);
    const parsed=S.scan("namespace "+d.namespace+"\n"+d.declaration+"\nend "+d.namespace+"\n")[0];
    for(const k of ["name","qualified","kind","header","binders","type","args","arity"])eq("used-parse:"+d.qualified+":"+k,parsed[k],d[k]);
    eq("used-body:"+d.qualified,trim(parsed.body),d.body);
    compareContract("used-full:"+d.qualified,d,full.get(d.qualified));
  }
  eq("used-count",api.used_contracts.length,29);
  const primitive=api.primitive_carry, foundation=byPin.get(primitive.source.git_blob);
  eq("primitive-carry-span",foundation.slice(primitive.offset_utf16,primitive.end_utf16),primitive.body);
  eq("primitive-carry-hash",H.ident(primitive.body),primitive.identity);
  eq("primitive-carry-namespace",primitive.declared_namespace,"DecimalDigits");
  add("carry-audit-present",full.has("DecimalDigits.carry"));
  const parentDecls=S.scan(inputs.PARENT_SOURCE);
  for(const [newName,oldName]of [["high_ten_with_fifteen_cluster","high_ten_to_existing_exit"],["direct_flat_high_with_fifteen_cluster","direct_flat_high_to_existing_exit"]]){
    const n=own.get(newName),o=parentDecls.find(d=>d.name===oldName);
    eq("adapter-binders:"+newName,n.binders,o.binders);eq("adapter-args:"+newName,n.args,o.args);eq("adapter-count:"+newName,n.arity,22);
    add("adapter-entire-parent-first:"+newName,n.type.startsWith("("+trim(o.type)+") ∧")||norm(n.type).startsWith(norm("("+trim(o.type)+") ∧")));
    add("adapter-original-call:"+newName,n.body.includes(oldName+" W P q h p g u v i j\n    ctx hu hv cu cv uv vq limit room "));
  }
  const local=own.get("high_fifteen_local").body, refine=own.get("refine_high_exit_with_fifteen_cluster").body;
  const assertions=[
    ["keeps-middle",local.includes("have keptMiddle := middle")&&local.includes("⟨keptMiddle, hereCells, nextCells")],
    ["keeps-both-physical-cells",own.get("HighFifteenCellsData").body.includes("H4CellsAt W P q h p g u v s ∧\n  H4CellsAt W P q h p g u v (s + 1)")],
    ["current-room-before-q",local.indexOf("have hereRoom : s < W")<local.indexOf("have qc := actual_growing_cell")],
    ["actual-q-map",local.includes("rw [qh s (by omega), fifteen] at qc")],
    ["actual-h-map",local.includes("rw [hp s (by omega), hl, hb] at hc")],
    ["actual-p-map",local.includes("rw [pg s (by omega), pl, pb] at pc")],
    ["guard-current-band",local.includes("nine_band_step P g (s - 1) ag gend guard (by omega) band")],
    ["same-j-current-strict",local.includes("have lowExit : g j ≤ 4 := exited.1.1.1")&&local.includes("have interior : s < j")],
    ["next-room-after-strict",local.indexOf("have interior : s < j")<local.indexOf("have nextRoom : s + 1 < W")],
    ["next-room-before-cells",local.indexOf("have nextRoom : s + 1 < W")<local.indexOf("have nextCells := physical_cells")],
    ["next-room-before-q",local.indexOf("have nextRoom : s + 1 < W")<local.indexOf("have qc2 := actual_growing_cell")],
    ["guard-following-band",local.includes("nine_band_step P g s ag gend guard (by omega) currentBand")],
    ["current-q-cuts-used-next",local.includes("previous, fifteen, ql1, qb1] at qc2")],
    ["current-h-cuts-used-next",local.includes("hl1, hb1] at hc2")],
    ["current-p-cuts-used-next",local.includes("pl0, pb1, nextNine] at pc2")],
    ["scalar-after-nine-branch",local.indexOf("rcases nextStep with nextBand | nextLow")<local.indexOf("fifteen_nine_ports (q (s + 1))")],
    ["rh-real-uv",local.includes("plAfter, pbAfter, nextCells.2.2.1, Or.inr qCases")],
    ["low-same-exit",local.includes("before (s + 1) (by omega) earlier")&&local.includes("by simpa only [same] using exited")],
    ["supplied-count-binders",refine.includes("intro count positive bounded walk fifteen")],
    ["supplied-walk-last",refine.includes("have last := walk (count - 1) (by omega)")],
    ["same-middle-index",refine.includes("i + 2 * (count - 1) + 1 = s - 1")],
    ["whole-exit-first",refine.includes("have retained := data")&&refine.includes("refine ⟨retained, ?_⟩")],
    ["cluster-single-call",(P.mask(refine).match(/\bcluster_to_classified_terminal\b/g)||[]).length===1],
    ["cluster-exact-same-arguments",refine.includes("ctx hu hv cu cv uv vq (by omega) room (Or.inl reversed) exited nextBefore")],
    ["cluster-whole-record",refine.includes("exact Or.inr ⟨strict, reversed, qValues, resolution⟩")],
    ["no-old-uv-cast",!/\b(?:TenCarryPhaseAt|TenPhaseMiddleAt|FifteenFollowingAt|following_fifteen_uv|fifteen_uv_ports)\b/.test(P.mask(src))],
    ["no-separate-rh-traversal",!/\breversed_h_to_existing_exit\b/.test(P.mask(src))],
    ["no-new-exit-selection",!/\b(?:Nat\.find|Classical\.choose|choose)\b/.test(P.mask(src))],
    ["no-new-actual-wrapper",!/\b(?:Canonical|orbit|Original9|Original17)\b/.test(P.mask(src))]
  ];
  for(const [name,ok]of assertions)add("scope:"+name,ok);
  const highReceipt=JSON.parse(inputs.HIGH_PEER_RECEIPT),clusterReceipt=JSON.parse(inputs.CLUSTER_PEER_RECEIPT);
  eq("high-peer-source",highReceipt.selected_source,H.ident(inputs.PARENT_SOURCE));
  eq("high-peer-status",highReceipt.status,"PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("cluster-peer-source",clusterReceipt.selected.source,H.ident(inputs.CLUSTER_SOURCE));
  eq("cluster-peer-status",clusterReceipt.status,"SEALED_PASS_SOURCE_API_SCOPE_ONLY_UNCOMPILED");
  eq("author-count-observer-initial",JSON.parse(inputs.HISTORY).initial_draft.full,[426,4221,237]);
  const reproduced=JSON.parse(inputs.AUTHOR_REPRODUCED);
  eq("author-reproduced-count",reproduced.counts,{checks:1986,passed:1986,failed:0});
  eq("author-report-byte-exact",inputs.AUTHOR_REPRODUCED,inputs.REPORT);
  const failures=checks.filter(c=>!c.ok);
  return {schema:"p196.independent.high-u-q15.source-checks.v1",status:failures.length?"REVIEW_OBJECTION":"PASS_SOURCE_DATA_ONLY_UNCOMPILED",source:H.ident(src),counts:{checks:checks.length,passed:checks.length-failures.length,failed:failures.length},checks,failures,scope:"Independent exact source, contract, audit, custody 和 source-order checks. Mathematical review is a separate signed artifact; no Lean execution.",execution:{native:0,host:0,provider:0,ref:0,branch:0,enumeration:0}};
}