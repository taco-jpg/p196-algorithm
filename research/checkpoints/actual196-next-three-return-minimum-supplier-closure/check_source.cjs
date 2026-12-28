module.exports = function checkClosure(I,H){
 const checks=[],ck=(id,p)=>checks.push({id,pass:!!p}),canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const modules=new Map(I.modules.map(m=>[m.module,m])),old=new Set(I.base_provider_union.providers.map(p=>p.module)),targets=I.closure.requested_targets,needed=new Set();
 for(const r of I.references)ck("pin/"+r.role,eq(H(r.text),{bytes:r.bytes,sha256:r.sha256,git_blob:r.git_blob}));
 ck("base/129",old.size===129&&I.base_provider_union.providers.length===129);
 function visit(m,stack=new Set()){if(old.has(m))return;if(stack.has(m))throw Error("cycle");if(!modules.has(m))throw Error("unbound supplier:"+m);if(needed.has(m))return;stack.add(m);for(const dep of modules.get(m).imports.filter(x=>x.startsWith("P196.")))visit(dep,stack);stack.delete(m);needed.add(m);}
 for(const m of targets)visit(m);
 ck("minimal/seven",needed.size===7&&eq([...needed].sort(),I.closure.source_addition_order.slice().sort()));
 ck("minimal/four-suppliers",eq([...needed].filter(m=>!targets.includes(m)).sort(),I.closure.missing_suppliers.slice().sort())&&I.closure.missing_supplier_count===4);
 const seen=new Set(old),edges=I.base_provider_union.providers.flatMap(p=>p.imports.filter(x=>x.startsWith("P196.")).map(x=>[x,p.module]));let endpointCount=0,sites=0;
 for(const m of I.modules){
  const id=m.short;ck(id+"/absent-old",!old.has(m.module));ck(id+"/source",eq(H(m.source_text),m.source_pin));ck(id+"/audit",eq(H(m.audit_text),m.audit_pin));
  const imports=m.source_text.split("\n").map(x=>x.trim()).filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
  ck(id+"/imports",eq(imports,m.imports)&&new Set(imports).size===imports.length);
  ck(id+"/topology",imports.filter(x=>x.startsWith("P196.")).every(x=>seen.has(x)));seen.add(m.module);for(const dep of imports.filter(x=>x.startsWith("P196.")))edges.push([dep,m.module]);
  const eps=Object.keys(m.api.full_public_types).sort();ck(id+"/endpoints",eps.length===m.full_endpoint_count);
  for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck(id+"/map/"+k,eq(Object.keys(m.api[k]).sort(),eps));
  ck(id+"/source-prints",(m.source_text.match(/^#print axioms /gm)||[]).length===eps.length);ck(id+"/audit-prints",(m.audit_text.match(/^#print axioms /gm)||[]).length===eps.length);
  ck(id+"/genuine-status",m.genuine.status==="SOURCE_API_PASS_NATIVE_PENDING"&&m.genuine.native_acceptance===false&&m.genuine.checks_failed===0);
  ck(id+"/genuine-source",(m.genuine.source_origin_commit||m.genuine.source_origin||m.genuine.reviewed_commit)===m.source_origin);
  ck(id+"/genuine-audit",(m.genuine.audit_origin_commit||m.genuine.audit_origin||m.genuine.reviewed_commit)===m.audit_origin);
  for(const k of["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","argument_order","explicit_argument_counts"])ck(id+"/genuine-map/"+k,eq(m.genuine[k],m.api[k]));
  const positions=m.source_text.split("\n").map((text,i)=>({line:i+1,text})).filter(x=>/\bby_contra\b/.test(x.text));
  ck(id+"/known-sites",eq(positions,m.by_contra_sites));sites+=positions.length;endpointCount+=eps.length;
 }
 ck("graph/136-nodes",seen.size===136&&I.closure.prospective_node_count===136);ck("graph/267-edges",edges.length===267&&I.closure.prospective_p196_edge_count===267);ck("graph/closed",edges.every(([a,b])=>seen.has(a)&&seen.has(b)));
 ck("scope/21-endpoints",endpointCount===21&&I.closure.total_source_endpoint_count===21);
 ck("scope/10-sites",sites===10&&I.obligations.total_sites===10);
 ck("scope/no-native-authorization",I.closure.no_native_cohort_authorized_by_this_map===true);
 return{schema:"p196-minimum-supplier-closure-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,mathematical_review_reexecutions:0,scalar_census_executions:0,native_processes:0,original_parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0};
};
