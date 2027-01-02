function reviewMeasuredRawProjection(api,H) {
  const checks=[], failures=[];
  function ok(topic,label,value){const row={topic,label,passed:!!value};checks.push(row);if(!value)failures.push(row);}
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const idSame=(a,b)=>!!a&&!!b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const identify=(topic,label,entry)=>ok(topic,label,idSame(H.id(entry.full_text),entry.identity));
  const d=api.checker_data,old=d.old.full_text,src=d.selected.full_text,delta=d.delta;
  const strip=s=>{let out="",i=0,depth=0,line=false,string=false;while(i<s.length){let c=s[i],n=s[i+1];if(line){out+=c==="\n"?"\n":" ";if(c==="\n")line=false;i++;continue;}if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i+=2;}else if(c==="-"&&n==="/"){depth--;out+="  ";i+=2;}else{out+=c==="\n"?"\n":" ";i++;}continue;}if(string){out+=c;if(c==="\\"&&i+1<s.length){out+=n;i+=2;continue;}if(c==='"')string=false;i++;continue;}if(c==="-"&&n==="-"){line=true;out+="  ";i+=2;continue;}if(c==="/"&&n==="-"){depth=1;out+="  ";i+=2;continue;}if(c==='"')string=true;out+=c;i++;}return out;};
  const imports=s=>[...strip(s).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const outlines=s=>[...strip(s).matchAll(/^(private\s+)?(?:noncomputable\s+)?(def|theorem|inductive|structure|abbrev)\s+([A-Za-z0-9_'.]+)/gm)].map(m=>({name:m[3],kind:m[2],private:!!m[1]}));
  identify("identities","old source",d.old);identify("identities","selected source",d.selected);
  for(const k of ["author","selected_source","original_source","exact_delta","checker","checks","unchanged_native_qualification_bank","prior_distinct_full_source_peer","mandatory_historical_complete_peer_api"])identify("identities","API "+k,api[k]);
  ok("identity joins","selected API/data",api.selected_source.full_text===src&&idSame(api.selected_source.identity,d.selected.identity));
  ok("identity joins","original API/data",api.original_source.full_text===old&&idSame(api.original_source.identity,d.old.identity));
  ok("identity joins","delta API/data",same(JSON.parse(api.exact_delta.full_text),delta));
  ok("delta","two spans",delta.spans.length===2);
  let fwd=old;
  for(const [i,s] of [...delta.spans.entries()].reverse()){
    ok("delta",`span${i} exact old offset`,old.slice(s.original_start_utf16,s.original_start_utf16+s.before.length)===s.before);
    ok("delta",`span${i} UTF8 offset`,H.id(old.slice(0,s.original_start_utf16)).bytes===s.original_start_utf8);
    ok("delta",`span${i} before hash`,idSame(H.id(s.before),s.before_identity));
    ok("delta",`span${i} after hash`,idSame(H.id(s.after),s.after_identity));
    fwd=fwd.slice(0,s.original_start_utf16)+s.after+fwd.slice(s.original_start_utf16+s.before.length);
  }
  ok("delta","exact forward",fwd===src);
  let inv=src,shift=0;
  const positioned=delta.spans.map(s=>{const p=s.original_start_utf16+shift;shift+=s.after.length-s.before.length;return {...s,selectedOffset:p};});
  for(const s of positioned.reverse()){
    ok("delta",s.label+" selected offset",inv.slice(s.selectedOffset,s.selectedOffset+s.after.length)===s.after);
    inv=inv.slice(0,s.selectedOffset)+s.before+inv.slice(s.selectedOffset+s.after.length);
  }
  ok("delta","exact inverse",inv===old);
  const changed=new Set(["keyed_prefix_projection","counted_prefix_observation_eq"]);
  ok("interfaces","independent original outline",same(outlines(old),d.old_inventory.map(({name,kind,private:p})=>({name,kind,private:p}))));
  ok("interfaces","independent selected outline",same(outlines(src),d.inventory.map(({name,kind,private:p})=>({name,kind,private:p}))));
  ok("interfaces","29 declarations",d.inventory.length===29&&d.old_inventory.length===29);
  for(let i=0;i<d.inventory.length;i++){
    const n=d.inventory[i],o=d.old_inventory[i];
    ok("interfaces",n.name+" exact header",n.name===o.name&&n.kind===o.kind&&n.private===o.private&&n.header===o.header);
    ok("source spans",n.name+" original full declaration",old.slice(o.start_utf16,o.end_utf16).trimEnd()===o.full_declaration.trimEnd());
    ok("source spans",n.name+" selected full declaration",src.slice(n.start_utf16,n.end_utf16).trimEnd()===n.full_declaration.trimEnd());
    if(!changed.has(n.name))ok("unchanged bodies",n.name,o.full_declaration===n.full_declaration);
  }
  ok("interfaces","imports unchanged",same(imports(old),imports(src)));
  ok("interfaces","sole current direct import",same(imports(src),["P196.OriginalCountObserver.CorrelatedPredecessorEquality"]));
  ok("interfaces","options unchanged",same(old.match(/^set_option .+$/gm)||[],src.match(/^set_option .+$/gm)||[]));
  ok("interfaces","four ordered source audits literal",same(old.match(/^#print axioms .+$/gm),src.match(/^#print axioms .+$/gm))&&(src.match(/^#print axioms .+$/gm)||[]).length===4);
  ok("interfaces","external audit reproduces source order",same((d.audit_text.match(/^#print axioms .+$/gm)||[]).map(x=>x.split(".").at(-1)),(src.match(/^#print axioms .+$/gm)||[]).map(x=>x.replace("#print axioms ",""))));
  ok("proof terms","typed keyed center domain",src.includes("change v.center = w.center\n    exact congrArg (fun z : (KeyNode B K → Prop) × Option Nat => z.2) he"));
  ok("proof terms","typed ordinary center domain",src.includes("have hCenter : cv = cw :=\n        congrArg (fun z : (Node B P → Prop) × Option Nat => z.2) he\n      exact Prod.ext rfl hCenter"));
  ok("proof terms","equal exact pair counts retained",src.includes("(hc : v.pairs.length = w.pairs.length)"));
  ok("proof terms","nonempty API retained",src.includes("exact observation_eq_of_prefix_eq A M ⟨a :: rest, cv⟩ ⟨b :: bs, cw⟩"));
  ok("proof terms","no proof escape tokens",!/\b(sorry|admit|native_decide|unsafe)\b/.test(strip(src)));
  const topo=d.graph.topological_modules,pos=new Map(topo.map((m,i)=>[m,i]));
  ok("closure","15 unique current modules",topo.length===15&&new Set(topo).size===15);
  ok("closure","14 qualified prerequisites",d.graph.prerequisite_count===14&&d.graph.accepted_prerequisites.length===14&&d.graph.pending_prerequisites.length===0);
  for(const [m,o] of Object.entries(d.owners)){
    identify("project owners",m,o);
    const node=d.graph.nodes.find(n=>n.module===m);
    ok("closure",m+" graph identity",node&&idSame(node.source,o.identity));
    ok("closure",m+" imports literal",node&&same(imports(o.full_text),node.imports)&&(o.imports===undefined||same(imports(o.full_text),o.imports)));
    for(const p of imports(o.full_text).filter(x=>x.startsWith("P196.")))ok("closure",m+" <- "+p,pos.has(p)&&pos.get(p)<pos.get(m));
  }
  for(const [p,o] of Object.entries(d.standard_owners))identify("standard owners",p,o);
  for(const c of d.captures){
    const o=d.owners[c.module];
    ok("project captures",c.module+"."+c.name+" owner",!!o&&idSame(c.owner_identity,o.identity));
    ok("project captures",c.module+"."+c.name+" complete span",o.full_text.slice(c.start_utf16,c.end_utf16).trimEnd()===c.full_declaration.trimEnd());
    ok("project captures",c.module+"."+c.name+" capture hash",idSame(H.id(c.full_declaration),c.capture_identity));
  }
  for(const c of d.standard_captures){
    const o=d.standard_owners[c.path];
    ok("standard captures",c.name+" owner",!!o&&idSame(c.owner_identity,o.identity));
    if(c.kind==="GENERATED_STRUCTURE_EXTENSION"){
      ok("standard captures",c.name+" exact generating directive",o.full_text.includes(c.exact_generating_directive)&&c.name==="Prod.ext");
      ok("standard captures",c.name+" generating structure owned",Object.values(d.standard_owners).some(v=>idSame(v.identity,c.structure_owner)));
    } else {
      ok("standard captures",c.path+"."+c.name+" complete span",o.full_text.slice(c.start_utf16,c.end_utf16).trimEnd()===c.full_declaration.trimEnd());
      ok("standard captures",c.path+"."+c.name+" capture hash",idSame(H.id(c.full_declaration),c.capture_identity));
    }
  }
  identify("measured evidence","receipt",d.receipt);identify("measured evidence","stdout",d.stdout);
  const r=JSON.parse(d.receipt.full_text);
  ok("measured evidence","old source identity",idSame(r.source,d.old.identity));
  ok("measured evidence","one original invocation",r.invocations===1);
  ok("measured evidence","rejected compile only",r.status==="COMPILE_OR_INLINE_AUDIT_REJECTED"&&Object.keys(r.stages).length===1&&r.stages.compile.exit_code===1);
  ok("measured evidence","full compiler stdout exact",r.stages.compile.stdout===d.stdout.full_text);
  ok("measured evidence","exact two error sites",(d.stdout.full_text.match(/: error:/g)||[]).length===2&&d.stdout.full_text.includes(":297:28: error:")&&d.stdout.full_text.includes(":359:44: error:"));
  ok("measured evidence","original sorryAx probes not acceptance",r.inline_axiom_audit.passed===false&&d.stdout.full_text.includes("sorryAx"));
  const nb=JSON.parse(api.unchanged_native_qualification_bank.full_text),tw=JSON.parse(nb.accepted_original_twelve.full_text);
  identify("native provenance","original twelve complete catalog",nb.accepted_original_twelve);
  ok("native provenance","exact twelve old pairs",tw.accepted_pairs.length===12);
  for(const p of tw.accepted_pairs){
    ok("native provenance",p.module+" exact current source",idSame(p.source,d.owners[p.module].identity));
    ok("native provenance",p.module+" original object/receipt retained",typeof p.object.git_blob==="string"&&typeof p.qualified_receipt.git_blob==="string"&&p.canonical_status.includes("PASS"));
  }
  for(const key of ["weighted_parent_receipt","weighted_child_receipt","weighted_adoption"])identify("native provenance",key,nb.accepted_weighted_and_carry_evidence[key]);
  for(const key of ["weighted_parent_receipt","weighted_child_receipt"]){
    const r=JSON.parse(nb.accepted_weighted_and_carry_evidence[key].full_text);
    ok("native provenance",key+" exact current source",idSame(r.source,d.owners[r.module].identity));
    ok("native provenance",key+" one accepted original",r.invocations===1&&r.status==="PASS_COMPILE_KERNEL_AND_IMPORTED_AXIOMS");
    ok("native provenance",key+" three original zero exits",Object.keys(r.stages).length===3&&Object.values(r.stages).every(s=>s.exit_code===0));
    ok("native provenance",key+" object metadata present",r.object.bytes>0&&/^[0-9a-f]{40}$/.test(r.object.git_blob));
  }
  const subject=d.graph.nodes.find(n=>n.module===d.selected.module);
  ok("scope","selected source remains native pending",subject.native_entries===0&&subject.object===null&&subject.status==="FRESH_MEASURED_REPAIR_NATIVE_PENDING"&&api.native_actions===0);
  ok("scope","prior distinct whole-source peer literal",api.prior_distinct_full_source_peer.identity.git_blob==="a4718c50c7927c9e15136289c7a527c0968f9bca");
  return {schema:"B537_EBC_MEASURED_REPAIR_INDEPENDENT_CHECKS_V1",comparisons:checks.length,topics:[...new Set(checks.map(x=>x.topic))],failures,checks,counts:{declarations:29,unchanged_complete_declarations:27,changed_bodies:2,audits:4,project_owners:15,standard_owners:17,project_captures:67,standard_captures:23,prerequisites:14},qualification:"Static source/API and exact measured-delta review. No compiler, endpoint, binary, ref or source-entry action."};
}
