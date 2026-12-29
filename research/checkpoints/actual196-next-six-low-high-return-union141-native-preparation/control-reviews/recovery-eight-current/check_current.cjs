"use strict";
const {H}=require("./hash_runtime.cjs");
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const parse=s=>JSON.parse(s);
const sameKeys=(a,b)=>eq(Object.keys(a).sort(),Object.keys(b).sort());
function pinEqual(a,b){return a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===(b.git_blob||b.git_blob_sha1);}
function canonical(v){if(v===null||typeof v!=="object")return JSON.stringify(v);if(Array.isArray(v))return "["+v.map(canonical).join(",")+"]";return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+canonical(v[k])).join(",")+"}";}
function ascii(v){return canonical(v).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function assignment(s,name){const m=new RegExp("^"+name+"\\s*=\\s*","m").exec(s);if(!m)throw Error("missing "+name);let start=m.index+m[0].length,end=start,q=false,esc=false;const stack=[];for(;end<s.length;end++){const ch=s[end];if(q){if(esc)esc=false;else if(ch==="\\")esc=true;else if(ch==='"')q=false;continue;}if(ch==='"'){q=true;continue;}if(ch==="["||ch==="{")stack.push(ch);else if(ch==="]"||ch==="}"){const x=stack.pop();if((x==="[")!==(ch==="]"))throw Error("mismatched literal");if(!stack.length){end++;break;}}}const text=s.slice(start,end);return{start,end,text,value:parse(text)};}
function publicTypes(module,source){const out={};for(const m of source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=m.index+m[0].length,end=source.indexOf(":=",start);if(end<0)throw Error("missing theorem body");out[module+"."+m[1]]=source.slice(start,end);}return out;}
function auditTypes(endpoints,audit){const xs=[...audit.matchAll(/^example\b/gm)];if(xs.length!==endpoints.length)throw Error("wrong audit count");return Object.fromEntries(xs.map((m,i)=>{const start=m.index+m[0].length,end=audit.indexOf(":=",start);return[endpoints[i],audit.slice(start,end)];}));}
function ordered(v,names){return Array.isArray(v)?v:names.map(n=>v[n]);}
function nameCommands(s){return [...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);}
function normalizedArgs(v){return typeof v==="string"?v.trim().split(/\s+/):v;}
function forward(old,frames){let s=old;for(const f of frames){if(s.slice(f.start_utf16,f.start_utf16+f.old.length)!==f.old)throw Error("forward frame "+f.label);s=s.slice(0,f.start_utf16)+f.new+s.slice(f.start_utf16+f.old.length);}return s;}
function inverse(now,frames){let s=now;for(const f of frames.slice().reverse()){if(s.slice(f.start_utf16,f.start_utf16+f.new.length)!==f.new)throw Error("inverse frame "+f.label);s=s.slice(0,f.start_utf16)+f.old+s.slice(f.start_utf16+f.new.length);}return s;}
function verifyTargets(input,C){
 const F=input.files,scope=parse(F["scope.json"]),union=parse(input.baseline.union141),project=parse(F["PROJECT_CLOSURE.json"]),allow=parse(F["SOURCE_REVIEW_SCHEMA_ALLOWLIST.json"]),inventory=parse(F["FULL_TYPE_INVENTORY.json"]);
 const expected=["TwoEightFourSixteenThirdLowerBounds","TenTwoSevenSixteenIncomingCover","NineTwelveFourThirteenIncomingCover","TenTwoSevenSixteenActualGrowingSelection","NineTwelveFourThirteenGrowingSelection","NineSevenSixteenLargeFourthReturnFrontier","OneSixFourteenNineReturnFrontier","TwoEightHighThirdIncoming"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 C("scope exact ordered8/19/24",eq(scope.targets.map(t=>t.module),expected)&&scope.new_module_count===8&&scope.new_endpoint_count===19&&scope.new_native_stages===24&&scope.targets.reduce((s,t)=>s+t.endpoints.length,0)===19);
 C("literal141 selected context",scope.old_module_count===141&&scope.provider_union_count===141&&scope.portable_provider_ready_count===141&&F["PROVIDER_UNION141.json"]===input.baseline.union141);
 const accepted3=["NineFifteenOneTenIncoming","NineSevenTwelveSmallFourthObstruction","NineFifteenOneTenGrowingSelection"].map(n=>"P196.Actual196NongrowthAdjacency."+n);
 C("accepted3 excluded from targets and imports",scope.targets.every(t=>!accepted3.includes(t.module)&&t.imports.every(m=>!accepted3.includes(m))));
 C("scope unarmed",scope.status==="PREPARED"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null));
 C("helper schema stays literal next-six",allow.schema==="p196-next-six-source-review-schema-allowlist-v1"&&F["source_review_contract.py"]===input.baseline.source_review_helper);
 C("allowlist exactly8 current modules",["per_module","representation_per_module","reviewed_snapshot_commit_per_module","explicit_imported_types_representation_per_module"].every(k=>sameKeys(allow[k],Object.fromEntries(expected.map(m=>[m,true])))));
 C("complete endpoint inventory8/19",inventory.new_module_count===8&&inventory.new_endpoint_count===19&&inventory.modules.length===8);
 const seen=new Set(union.order),graph={};let sourceBytes=0,auditBytes=0;
 for(const [i,t]of scope.targets.entries()){
   const label="target"+i+"/"+t.module.split(".").at(-1),name=t.module.split(".").at(-1),source=F["sources/"+name+".lean.txt"],audit=F["sources/ImportedAudit-"+name+".lean.txt"],reviewText=F[t.original_source_review.local_file],r=parse(reviewText),api=parse(F["source-api/"+name+"/API_BINDINGS.json"]),ir=inventory.modules[i];
   const sh=H(source),ah=H(audit),rh=H(reviewText),publicRaw=publicTypes(t.module,source),auditRaw=auditTypes(t.endpoints,audit);
   sourceBytes+=sh.bytes;auditBytes+=ah.bytes;
   C(label+" complete source identity",sh.bytes===t.source_bytes&&sh.sha256===t.source_sha256&&sh.git_blob===t.source_git_blob&&pinEqual(sh,r.source)&&source===input.origins["target"+i+"/source"].content);
   C(label+" complete audit identity",ah.bytes===t.audit_bytes&&ah.sha256===t.audit_sha256&&ah.git_blob===t.audit_git_blob&&pinEqual(ah,r.audit)&&audit===input.origins["target"+i+"/audit"].content);
   C(label+" genuine identity",pinEqual(rh,t.original_source_review)&&reviewText===input.origins["target"+i+"/review"].content);
   C(label+" genuine current source status",r.schema==="p196-independent-source-api-review-v1"&&r.status==="SOURCE_API_PASS_NATIVE_PENDING"&&r.native_acceptance===false&&r.checks_failed===0&&eq(r.blockers,[])&&r.full_expanded_audit_matches_public_type_byte_for_byte===true);
   C(label+" exact endpoints and snapshot",r.module===t.module&&eq(r.endpoints,t.endpoints)&&r.reviewed_commit===t.review_snapshot_commit&&r.reviewed_commit===t.source_origin_commit);
   for(const role of ["source","audit"]){const p=r[role],aliases=[r[role+"_origin_commit"],r[role+"_origin"],r[role+"_snapshot"],p.commit].filter(x=>x!==undefined);C(label+" "+role+" all origin aliases",aliases.length>0&&aliases.every(x=>x===t[role+"_origin_commit"])&&p.path===t[role+"_origin_path"]&&input.origins["target"+i+"/"+role].origin.commit===t[role+"_origin_commit"]&&input.origins["target"+i+"/"+role].origin.path===t[role+"_origin_path"]);}
   C(label+" origin review address",input.origins["target"+i+"/review"].origin.commit===t.original_source_review.commit&&input.origins["target"+i+"/review"].origin.path===t.original_source_review.path);
   C(label+" full declared public coverage",eq(Object.keys(publicRaw),t.endpoints));
   C(label+" full source/audit types",t.endpoints.every(e=>publicRaw[e].trim()===auditRaw[e].trim()));
   for(const [key,raw,trim]of [["raw_public_types",publicRaw,false],["raw_expanded_types",auditRaw,false],["full_public_types",publicRaw,true],["full_expanded_types",auditRaw,true]])C(label+" "+key,eq(ordered(r[key],t.endpoints),t.endpoints.map(e=>trim?raw[e].trim():raw[e]))&&eq(api[key],r[key])&&eq(ir[key],r[key]));
   C(label+" caller vectors",t.endpoints.every(e=>eq(t.argument_order[e],normalizedArgs(r.argument_order[e]))&&t.explicit_argument_counts[e]===t.argument_order[e].length&&r.explicit_argument_counts[e]===t.explicit_argument_counts[e]));
   C(label+" exact audit applications",t.endpoints.every(e=>{const rx=new RegExp("\\b"+e.replace(/\./g,"\\.")+"\\s+"+t.argument_order[e].join("\\s+")+"\\b");return rx.test(audit);}));
   const sc=nameCommands(source),ac=nameCommands(audit);
   C(label+" complete axiom commands",eq(sc,t.source_axiom_commands)&&eq(ac,t.audit_axiom_commands)&&eq(sc.map(n=>t.endpoints.includes(n)?n:t.module+"."+n),t.endpoints)&&eq(ac,t.endpoints));
   const imports=[...source.matchAll(/^import (.+)$/gm)].map(m=>m[1]);C(label+" exact imports and dependency order",eq(imports,t.imports)&&imports.filter(m=>m.startsWith("P196.")).every(m=>seen.has(m)));
   graph[t.module]=imports.filter(m=>m.startsWith("P196."));seen.add(t.module);
   C(label+" schema map and imported count",allow.per_module[t.module]===r.schema&&allow.representation_per_module[t.module]==="standard-endpoint-maps-trimmed"&&allow.reviewed_snapshot_commit_per_module[t.module]===r.reviewed_commit&&t.explicit_imported_types===t.endpoints.length&&((r.explicit_imported_types===t.endpoints.length&&typeof r.explicit_imported_types==="number")||(r.explicit_imported_types===true&&r.full_type_count===t.endpoints.length)));
   C(label+" source API identity",api.module===t.module&&eq(api.endpoints,t.endpoints)&&pinEqual(api.source,sh)&&pinEqual(api.audit,ah)&&pinEqual(api.review,rh));
 }
 C("all source bytes189217 and audit bytes41277",sourceBytes===189217&&auditBytes===41277);
 C("project exact149 ordered modules",eq(project.project_order,union.order.concat(expected))&&seen.size===149);
 C("project exact new edges",Object.entries(graph).every(([m,es])=>eq(project.project_edges[m],es)));
 const before=parse(input.baseline.project);C("all old dependency edges literal",union.order.every(m=>eq(project.project_edges[m],before.project_edges[m])));
 C("all141 original provider rows literal",eq(project.old_modules,before.old_modules));
 return {module_count:8,endpoint_count:19,stages:24,source_bytes:sourceBytes,audit_bytes:auditBytes,new_edges:graph,project_edges:Object.values(project.project_edges).reduce((s,v)=>s+v.length,0)};
}
module.exports={verifyTargets,H,eq,parse,assignment,forward,inverse,ascii,pinEqual,canonical};
