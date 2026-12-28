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

function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function run(records,H){
 const by=Object.fromEntries(records.map(r=>[r.role,r]));
 const out=[];
 const ck=(id,ok,detail)=>out.push({id,ok:!!ok,...(detail===undefined?{}:{detail})});
 const body=k=>{if(!by[k]||typeof by[k].content!=="string")throw Error("Missing complete input "+k);return by[k].content;};
 for(const r of records)ck("input:"+r.role,same(H(r.content),r.pin));
 const src=body("source"),aud=body("audit"),api=JSON.parse(body("api")),dep=JSON.parse(body("dependencies")),pr=JSON.parse(body("provenance")),dg=JSON.parse(body("diagnostic"));
 const e=extract(src,aud,api.module),ds=declarations(src);
 ck("two-full-public-types",e.endpoints.length===2);
 ck("numeric-imported-count",api.explicit_imported_types===2);
 ck("source-origin-is-current-string",typeof api.source_origin==="string"&&api.source_origin===by.source.ref&&api.source.commit===by.source.ref);
 ck("audit-origin-is-current-string",typeof api.audit_origin==="string"&&api.audit_origin===by.audit.ref&&api.audit.commit===by.audit.ref);
 const bind=JSON.parse(body("binding"));
 ck("actual-bound-core",bind.source_core===by.source.ref&&bind.source_origin===by.source.ref&&bind.audit_origin===by.audit.ref);
 ck("actual-bound-source-audit",same(bind.source,api.source)&&same(bind.audit,api.audit));
 for(const k of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("actual-bound-map:"+k,same(bind[k],api[k]));
 ck("actual-bound-eight-whole-files",bind.core_whole_readbacks.length===8&&bind.core_whole_readbacks.every(r=>r.whole_read===true&&r.ref===by.source.ref));
 ck("actual-bound-native-pending",bind.native_acceptance===false&&bind.independent_review==="PENDING");

 ck("source-only",api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_acceptance===false);
 ck("current-source-pin",same(H(src),{bytes:api.source.bytes,sha256:api.source.sha256,git_blob:api.source.git_blob}));
 ck("current-audit-pin",same(H(aud),{bytes:api.audit.bytes,sha256:api.audit.sha256,git_blob:api.audit.git_blob}));
 for(const key of ["endpoints","full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck("exact-map:"+key,same(e[key],api[key]));
 const args=["k","W","d","j","hj","hcanon","hW","h0","h1","h2","h3"];
 for(const n of e.endpoints){
  ck("whole-type:"+n,e.raw_public_types[n]===e.raw_expanded_types[n]);
  ck("callers:"+n,same(e.argument_order[n],args)&&e.explicit_argument_counts[n]===11);
  ck("imported-call:"+n,e.calls[n]?.name===n&&same(e.calls[n]?.args,args));
  ck("source-axioms:"+n,src.split("#print axioms "+n+"\n").length===2);
  ck("audit-axioms:"+n,aud.split("#print axioms "+n+"\n").length===2);
 }
 const [first,second]=e.endpoints;
 ck("full-parent-literal-prefix",e.raw_public_types[second].startsWith(e.raw_public_types[first]));
 ck("parent-extension-nonempty",e.raw_public_types[second].length>e.raw_public_types[first].length);
 ck("no-admission",!/(?:^|\s)(?:sorry|admit|axiom|constant)\b/m.test(src));
 ck("compatibility-no-unavailable-tactic",!/\bby_contra\b|\bnorm_num\b/.test(src));
 ck("no-native-decide",!src.includes("native_decide"));
 ck("four-direct-imports",same(src.split("\n").filter(l=>l.startsWith("import ")).map(l=>l.slice(7)),dep.direct_imports)&&dep.direct_imports.length===4);
 ck("two-consumed-interfaces",dep.consumed.length===2);
 ck("three-unaccepted-topological-modules",same(dep.transitive_unaccepted_import_order,["P196.Actual196NongrowthAdjacency.TenFourSevenNineReturnFrontier","P196.Actual196NongrowthAdjacency.TenThirteenSixFifteenTerminalCut",api.module]));
 const donorDecls=declarations(body("task44-source"));
 ck("literal-helper-count",pr.literal_helpers.length===22);
 for(const h of pr.literal_helpers){
  const original=donorDecls.find(d=>d.name===h.name),current=ds.find(d=>d.name===h.name);
  ck("literal-donor:"+h.name,!!original&&!!current&&original.text===current.text&&h.whole_declaration_literal===true&&same(H(current.text),h.pin));
 }
 ck("new-private-count",pr.new_private_declarations.length===7);
 for(const h of pr.new_private_declarations)ck("new-private-pin:"+h.name,same(H(ds.find(d=>d.name===h.name).text),h.pin));
 for(const h of pr.new_public_declarations)ck("new-public-pin:"+h.name,same(H(ds.find(d=>d.name===h.name).text),h.pin));
 for(const d of dep.consumed){
  const s=body(d.role+"-source"),a=body(d.role+"-audit"),r=JSON.parse(body(d.role+"-review")),x=extract(s,a,d.module);
  ck("supplier-source-pin:"+d.role,same(H(s),{bytes:d.source.bytes,sha256:d.source.sha256,git_blob:d.source.git_blob}));
  ck("supplier-audit-pin:"+d.role,same(H(a),{bytes:d.audit.bytes,sha256:d.audit.sha256,git_blob:d.audit.git_blob}));
  ck("supplier-review-pin:"+d.role,same(H(body(d.role+"-review")),{bytes:d.genuine.bytes,sha256:d.genuine.sha256,git_blob:d.genuine.git_blob}));
  ck("supplier-current-status:"+d.role,r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&d.native_acceptance===false);
  ck("supplier-source-origin:"+d.role,r.source.commit===d.source.commit&&r.source.path===d.source.path&&r.source.git_blob===d.source.git_blob);
  ck("supplier-audit-origin:"+d.role,r.audit.commit===d.audit.commit&&r.audit.path===d.audit.path&&r.audit.git_blob===d.audit.git_blob);
  for(const [k,v]of [["raw_public_types","raw_public_type"],["full_public_types","full_public_type"],["raw_expanded_types","raw_expanded_type"],["full_expanded_types","full_expanded_type"]]){
   ck("supplier-type:"+d.role+":"+k,x[k][d.endpoint]===d[v]&&r[k][d.endpoint]===d[v]);
  }
  ck("supplier-callers:"+d.role,same(x.argument_order[d.endpoint],d.argument_order));
  ck("supplier-not-replayed:"+d.role,d.supplier_suite_replayed===false);
 }
 ck("bounded-diagnostic-only",dg.status==="SCALAR_DIAGNOSTIC_ONLY_NOT_LEAN"&&dg.replayed===false);
 ck("two-new-scalar-samples",dg.ng.tested===152&&dg.growing.tested===304&&dg.ng.rows.length===2&&dg.growing.rows.length===13&&dg.ng.failures.length===0&&dg.growing.failures.length===0);
 ck("fourth11-x9-retained",dg.growing.rows.some(r=>r.x===9&&r.j===1&&r.a===0&&r.b===0&&r.t===0));
 ck("ng-j-ports",src.includes("[0,0,0,1,j]")&&src.includes("[0,1,0,0,j]"));
 ck("growing-j1-port",src.includes("(j = 1 → a ≤ b ∧ t ≤ b)"));
 ck("growing-width7-ports",src.includes("(L = 7 → b = j ∧ t = a)"));
 ck("growing-width8-port",src.includes("(L = 8 → t = b)"));
 ck("nongrowing-width9-port",src.includes("(W = 9 → t = c)"));
 ck("same-three-ng-profiles",src.includes("[5,2,3,14+j]")&&src.includes("[2,11,1,7]")&&src.includes("[1,5,10,13]"));
 ck("old-low-second-family",src.includes("[10,4,6+9*b,7+9*c]"));
 ck("full-oldest-low-high",src.includes("[0,1,0,b,c]")&&src.includes("[1,0,b,c,t]"));
 ck("full-join-count",e.raw_public_types[second].split("nextColumns").length-1===4);
 ck("four-canonical-witnesses",e.raw_public_types[second].split("Canonical (orbit 196").length-1===5);
 ck("strict-clock-helper",src.includes("positive_pred_strict (k-1) hkP")&&src.includes("positive_pred_strict ((k-1)-1) hkQ"));
 ck("named-let-preservation",!src.includes("rcases")||!/(?:rcases\s+(?:h[abct]Cases).*with rfl)/.test(ds.find(d=>d.name==="incoming_ten_four_seven_eight_eleven_growing_profile").text));
 ck("new-selector-uses-task49",src.includes("TenThirteenSixFifteenTerminalCut.actual196_ten_thirteen_six_fifteen_family_impossible"));
 ck("same-R-task44-e1",src.includes("(((k-1)-1)-1) W r 1 (by decide) hcanR hW"));
 ck("branch-qualified-return",e.raw_public_types[second].includes("(carry (columnSum p L) L = 0 →"));
 ck("no-fourth17-claim",!src.includes("columnSum d W 3 = 17"));
 return {schema:"p196-author-source-checks-v1",status:out.every(x=>x.ok)?"AUTHOR_SOURCE_API_CHECKS_PASS_NATIVE_PENDING":"FAIL",passed:out.filter(x=>x.ok).length,failed:out.filter(x=>!x.ok).length,checks:out,native_acceptance:false,lean_executed:false,old_suites_replayed:false};
}
module.exports={run};
