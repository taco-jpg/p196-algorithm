function declarations(body){
 const m=[...body.matchAll(/^(private )?(theorem|def|abbrev) ([A-Za-z0-9_]+)/gm)];
 return m.map((x,i)=>{let s=body.slice(x.index,i+1<m.length?m[i+1].index:body.length);
 s=s.split(/\n(?:\/--|\/-!|end |#print )/)[0].trimEnd();
 return {name:x[3],private:!!x[1],kind:x[2],text:s};});
}
function extract(body,audit,moduleName){
 const out={endpoints:[],full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{},argument_order:{},explicit_argument_counts:{},calls:{}};
 const publicMatches=[...body.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)];
 const examples=[...audit.matchAll(/^example\b/gm)];
 if(publicMatches.length!==examples.length)throw Error("Public/example count mismatch");
 publicMatches.forEach((m,i)=>{
  const name=moduleName+"."+m[1],raw=body.slice(m.index+m[0].length,body.indexOf(":=",m.index));
  const em=examples[i],eraw=audit.slice(em.index+em[0].length,audit.indexOf(":=",em.index));
  const eb=audit.slice(audit.indexOf(":=",em.index),i+1<examples.length?examples[i+1].index:audit.indexOf("#print",em.index));
  const call=eb.match(/\bexact\s+([A-Za-z0-9_.]+)\s+([^\n]+)/);
  const args=[...raw.matchAll(/\(([A-Za-z0-9_ ]+)\s*:/g)].flatMap(v=>v[1].trim().split(/\s+/));
  out.endpoints.push(name);out.raw_public_types[name]=raw;out.raw_expanded_types[name]=eraw;
  out.full_public_types[name]=raw.trim();out.full_expanded_types[name]=eraw.trim();
  out.argument_order[name]=args;out.explicit_argument_counts[name]=args.length;
  out.calls[name]=call?{name:call[1],args:call[2].trim().split(/\s+/)}:null;
 });return out;
}

function run(records,H){
 const by=Object.fromEntries(records.map(r=>[r.role,r])),checks=[];
 const ck=(id,ok)=>checks.push({id,ok:!!ok});
 const body=k=>{if(!by[k]?.complete)throw Error("Missing whole input "+k);return by[k].content;};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const r of records)ck("input-pin:"+r.role,eq(H(r.content),r.pin));
 const src=body("source"),aud=body("audit"),api=JSON.parse(body("api")),dep=JSON.parse(body("dependencies")),prov=JSON.parse(body("provenance")),status=JSON.parse(body("status")),ex=extract(src,aud,api.module),ds=declarations(src);
 ck("two-complete-public-types",ex.endpoints.length===2&&api.explicit_imported_types===2);
 const binding=JSON.parse(body("binding"));
 ck("actual-source-origin",api.source_origin===by.source.ref&&api.source.commit===by.source.ref&&binding.source_origin===by.source.ref);
 ck("actual-audit-origin",api.audit_origin===by.audit.ref&&api.audit.commit===by.audit.ref&&binding.audit_origin===by.audit.ref);
 ck("actual-source-audit-bindings",eq(binding.source,api.source)&&eq(binding.audit,api.audit));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("actual-bound-map:"+k,eq(binding[k],api[k]));
 ck("actual-seven-whole-core-files",binding.core_whole_readbacks.length===7&&binding.core_whole_readbacks.every(r=>r.whole_read===true&&r.ref===by.source.ref));
 ck("actual-bound-supplier-status",binding.dependency_preflight===status.dependency_preflight&&eq(binding.supplier_obligations,status.supplier_obligations));

 ck("source-pin",api.source.bytes===H(src).bytes&&api.source.git_blob===H(src).git_blob&&api.source.sha256===H(src).sha256);
 ck("audit-pin",api.audit.bytes===H(aud).bytes&&api.audit.git_blob===H(aud).git_blob&&api.audit.sha256===H(aud).sha256);
 for(const k of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("current-map:"+k,eq(ex[k],api[k]));
 const callers=["k","W","d","hcanon","hW","h0","h1","h2","h3"];
 for(const n of ex.endpoints){
  ck("complete-raw-audit:"+n,ex.raw_public_types[n]===ex.raw_expanded_types[n]);
  ck("exact-nine-callers:"+n,ex.explicit_argument_counts[n]===9&&eq(ex.argument_order[n],callers)&&ex.calls[n].name===n&&eq(ex.calls[n].args,callers));
  ck("source-print:"+n,src.split("#print axioms "+n+"\n").length===2);
  ck("audit-print:"+n,aud.split("#print axioms "+n+"\n").length===2);
 }
 ck("complete-parent-prefix",ex.raw_public_types[ex.endpoints[1]].startsWith(ex.raw_public_types[ex.endpoints[0]]));
 ck("no-admission",!/(?:^|\s)(?:sorry|admit|axiom|constant)\b/m.test(src));
 ck("no-unavailable-tactics",!/\b(?:by_contra|norm_num|native_decide)\b/.test(src));
 ck("three-exact-imports",eq(src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),dep.direct_imports)&&dep.direct_imports.length===3);
 const dd=declarations(body("task44-source"));
 ck("twenty-whole-donors",prov.literal_helpers.length===20);
 for(const p of prov.literal_helpers){const d=dd.find(x=>x.name===p.name),c=ds.find(x=>x.name===p.name);ck("literal-donor:"+p.name,!!d&&!!c&&d.text===c.text&&eq(H(c.text),p.pin)&&p.whole_declaration_literal===true);}
 const clock=ds.find(x=>x.name==="positive_pred_strict"),oldClock=declarations(body("fcc-source")).find(x=>x.name==="positive_pred_strict");
 ck("clock-helper-literal",clock.text===oldClock.text&&eq(H(clock.text),prov.clock_helper.pin));
 ck("six-new-private-bodies",prov.new_private_declarations.length===6);
 for(const p of prov.new_private_declarations)ck("new-private-pin:"+p.name,eq(H(ds.find(x=>x.name===p.name).text),p.pin));
 for(const p of prov.new_public_declarations)ck("new-public-pin:"+p.name,eq(H(ds.find(x=>x.name===p.name).text),p.pin));
 ck("no-scalar-or-old-suite-execution",prov.scalar_diagnostics_executed===0&&prov.old_suites_replayed===false);
 ck("prepublication-cleanup-disclosed",prov.prepublication_correction.published_old_version===false&&!src.includes(prov.prepublication_correction.old)&&src.includes(prov.prepublication_correction.new));
 const d=dep.consumed[0],ss=body("task37-source"),aa=body("task37-audit"),rr=JSON.parse(body("task37-review")),tt=extract(ss,aa,d.module);
 ck("one-existing-public-supplier",dep.consumed.length===1&&d.endpoint.endsWith(".actual196_one_five_ten_fourteen_incoming"));
 ck("supplier-source-pin",d.source.git_blob===H(ss).git_blob&&d.source.bytes===H(ss).bytes&&rr.source.git_blob===d.source.git_blob&&rr.source.commit===d.source.commit);
 ck("supplier-audit-pin",d.audit.git_blob===H(aa).git_blob&&d.audit.bytes===H(aa).bytes&&rr.audit.git_blob===d.audit.git_blob&&rr.audit.commit===d.audit.commit);
 ck("supplier-review-pin",d.genuine.git_blob===H(body("task37-review")).git_blob&&d.genuine.bytes===H(body("task37-review")).bytes);
 for(const [k,v]of [["raw_public_types","raw_public_type"],["full_public_types","full_public_type"],["raw_expanded_types","raw_expanded_type"],["full_expanded_types","full_expanded_type"]])ck("supplier-type:"+k,tt[k][d.endpoint]===d[v]&&rr[k][d.endpoint]===d[v]);
 ck("supplier-nine-callers",d.argument_order.length===9&&eq(tt.argument_order[d.endpoint],d.argument_order));
 ck("supplier-not-native",d.native_acceptance===false&&d.supplier_suite_replayed===false&&dep.no_hidden_dependency_repair===true);
 const actualSites=ss.split("\n").map((text,i)=>({line:i+1,text})).filter(x=>/\bby_contra\b/.test(x.text));
 ck("all-four-supplier-sites",actualSites.length===4&&eq(actualSites,dep.compatibility_obligations.by_contra_sites)&&eq(actualSites,status.supplier_obligations.by_contra_sites));
 ck("unsplit-supplier-scalar-exact",declarations(ss).find(x=>x.name==="two_eleven_growing_second_scalar").text===dep.compatibility_obligations.unsplit_scalar.declaration);
 ck("supplier-blocked-status-explicit",status.dependency_preflight==="BLOCKED_PENDING_TASK37_COMPATIBILITY_REPAIR"&&api.native_acceptance===false);
 ck("minimal-unaccepted-import-order",eq(dep.transitive_unaccepted_import_order,[d.module,api.module]));
 const grow=ds.find(x=>x.name==="ten_four_seven_seventeen_forces_nongrowing").text;
 ck("direct-G-is-considered",grow.includes("by_cases hng : carry p L = 0")&&grow.includes("have hg : carry p L = 1"));
 ck("direct-G-third-relation",grow.includes("growing_ten_four_seven_third_scalar"));
 ck("direct-G-fourth-upper",grow.includes("have hright : (2+9*a+b)%10 ≤ 3")&&grow.includes("Nat.mod_lt (p 3+a)"));
 ck("let-carry-named-cases",grow.includes("rcases haCases with ha0 | ha1")&&grow.includes("rw [ha0]")&&grow.includes("rw [ha1]"));
 ck("no-post-fixed-rw-tactic",!grow.includes("rw [hp1,hl1]\n      omega"));
 ck("same-three-ng-profiles",src.includes("[5,2,3,18]")&&src.includes("[2,11,1,9]")&&src.includes("[1,5,10,14]"));
 ck("all-terminal-bits-retained",ex.raw_public_types[ex.endpoints[1]].includes("a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1")&&src.includes("[10,4+9*a,6+9*b,8+9*c]"));
 ck("old-terminal-guard-retained",ex.raw_public_types[ex.endpoints[1]].includes("(W = 8 → c = 0)"));
 ck("same-terminal-overlap",ex.raw_public_types[ex.endpoints[1]].includes("(W = 9 → t = c)"));
 ck("four-full-column-joins",ex.raw_public_types[ex.endpoints[1]].split("nextColumns").length-1===4);
 ck("same-four-canonical-predecessors",ex.raw_public_types[ex.endpoints[1]].split("Canonical (orbit 196").length-1===5);
 ck("pure-strict-clock-applications",src.includes("positive_pred_strict (k-1) hkP")&&src.includes("positive_pred_strict ((k-1)-1) hkQ"));
 ck("existing-Task37-same-R-call",src.includes("TenFourEightOneReturnFrontier.actual196_one_five_ten_fourteen_incoming\n      (((k-1)-1)-1) W r hcanR hW"));
 ck("first-interface-forced-NG",ex.raw_public_types[ex.endpoints[0]].includes("carry (columnSum p W) W = 0"));
 return {schema:"p196-author-source-checks-v1",status:checks.every(c=>c.ok)?"AUTHOR_SOURCE_API_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:checks.filter(c=>c.ok).length,failed:checks.filter(c=>!c.ok).length,checks,known_supplier_compatibility_obligations:true,native_acceptance:false,lean_executed:false,old_suites_replayed:false,scalar_diagnostics_executed:0};
}
module.exports={run};
