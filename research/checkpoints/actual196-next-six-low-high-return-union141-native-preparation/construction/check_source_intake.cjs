"use strict";
const {H}=require("./hash_runtime.cjs");
const eq=(a,b)=>JSON.stringify(a,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v)===JSON.stringify(b,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
module.exports=function checkCurrentSourceIntake(x){
 const checks=[],add=(id,ok)=>checks.push({id,ok:!!ok});
 add("fixed-two-targets",x.targets.length===2);
 add("fixed-three-endpoints",x.targets.reduce((n,t)=>n+t.endpoints.length,0)===3);
 add("inventory-counts",x.inventory.new_module_count===2&&x.inventory.new_endpoint_count===3);
 add("inventory-order",eq(x.inventory.modules.map(t=>t.module),x.targets.map(t=>t.module)));
 add("allowlist-schema",x.allowlist.schema==="p196-next-two-source-review-schema-allowlist-v1");
 add("contract-allowlist-exact",x.sourceContract.includes('schemas["schema"] == "p196-next-two-source-review-schema-allowlist-v1"'));
 add("standard-only",eq(x.allowlist.allowed,["p196-independent-source-api-review-v1"]));
 add("selected-not-accepted",x.targets.every(t=>!x.acceptedModules.includes(t.module)));
 x.targets.forEach((t,index)=>{
  const b=x.bodies[index],api=JSON.parse(b.api),g=JSON.parse(b.review),types=x.inventory.modules[index],tag=t.module.split(".").pop();
  add(tag+":body-module",b.module===t.module);
  for(const role of ["source","audit"]){
   const pin=H(b[role]);for(const key of ["bytes","sha256","git_blob"])add(tag+":"+role+":"+key,pin[key]===t[role+"_"+key]);
   for(const [name,obj]of [["api",api],["genuine",g]]){
    const e=obj[role];add(tag+":"+name+":"+role+":path",e.path===t[role+"_origin_path"]);
    add(tag+":"+name+":"+role+":pin",["bytes","sha256","git_blob"].every(k=>e[k]===pin[k]));
    const aliases=[role+"_origin",role+"_origin_commit",role+"_snapshot"].filter(k=>k in obj).map(k=>obj[k]);if("commit"in e)aliases.push(e.commit);
    add(tag+":"+name+":"+role+":origin",aliases.length>0&&aliases.every(v=>typeof v==="string"&&v===t[role+"_origin_commit"]));
   }
  }
  add(tag+":review-current-pin",eq(H(b.review),{bytes:t.original_source_review.bytes,sha256:t.original_source_review.sha256,git_blob:t.original_source_review.git_blob}));
  add(tag+":review-current-snapshot",g.reviewed_commit===t.review_snapshot_commit&&x.allowlist.reviewed_snapshot_commit_per_module[t.module]===g.reviewed_commit);
  add(tag+":review-status",g.status==="SOURCE_API_PASS_NATIVE_PENDING"&&g.checks_failed===0&&g.native_acceptance===false);
  add(tag+":review-standard",g.schema===t.source_review_schema&&g.schema===x.allowlist.per_module[t.module]);
  add(tag+":review-blockers",Array.isArray(g.blockers)&&g.blockers.length===0);
  add(tag+":review-endpoints",eq(g.endpoints,t.endpoints));
  add(tag+":numeric-imported-types",Number.isInteger(g.explicit_imported_types)&&g.explicit_imported_types===t.endpoints.length);
  add(tag+":explicit-representation",t.source_review_representation==="standard-endpoint-maps-trimmed"&&x.allowlist.representation_per_module[t.module]===t.source_review_representation);
  const matches=[...b.source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)],examples=[...b.audit.matchAll(/^example\b/gm)];
  add(tag+":exact-public-and-audit-count",matches.length===t.endpoints.length&&examples.length===t.endpoints.length);
  const raw={},expanded={};
  for(let i=0;i<matches.length;i++){const m=matches[i],name=t.module+"."+m[1],end=b.source.indexOf(":=",m.index+m[0].length);raw[name]=b.source.slice(m.index+m[0].length,end);}
  for(let i=0;i<examples.length;i++){const m=examples[i],end=b.audit.indexOf(":=",m.index+m[0].length);expanded[t.endpoints[i]]=b.audit.slice(m.index+m[0].length,end);}
  add(tag+":public-endpoint-order",eq(Object.keys(raw),t.endpoints));
  add(tag+":raw-audit-equality",eq(raw,expanded));
  const full=Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,v.trim()]));
  for(const [key,want]of [["raw_public_types",raw],["raw_expanded_types",expanded],["full_public_types",full],["full_expanded_types",full]]){
   for(const [label,obj]of [["api",api],["genuine",g],["inventory",types]])add(tag+":"+label+":"+key,eq(obj[key],want));
  }
  for(const ep of t.endpoints){
   const args=t.argument_order[ep],count=t.explicit_argument_counts[ep];
   add(tag+":"+ep+":nine-explicit-args",count===9&&args.length===9);
   const i=t.endpoints.indexOf(ep),start=b.audit.indexOf(":=",examples[i].index)+2,end=i+1<examples.length?examples[i+1].index:b.audit.indexOf("#print",start),call=b.audit.slice(start,end).trim().replace(/\s+/g," "),expected=ep+" "+args.join(" ");
   add(tag+":"+ep+":audit-caller",call===expected||call==="by exact "+expected);
   for(const [label,obj]of [["api",api],["genuine",g],["inventory",types]]){
    const vector=obj.argument_order[ep];
    add(tag+":"+label+":"+ep+":caller",eq(typeof vector==="string"?vector.split(" "):vector,args)&&obj.explicit_argument_counts[ep]===count);
   }
  }
  add(tag+":imports",eq([...b.source.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),t.imports));
  for(const role of ["source","audit"])add(tag+":"+role+":axiom-print-order",eq([...b[role].matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),t.endpoints));
  add(tag+":source-copy-unedited",t.source_or_audit_edited===false);
 });
 return{schema:"p196-next-two-return-frontier-current-source-intake-checks-v1",checks_passed:checks.filter(c=>c.ok).length,checks_failed:checks.filter(c=>!c.ok).length,checks};
};
