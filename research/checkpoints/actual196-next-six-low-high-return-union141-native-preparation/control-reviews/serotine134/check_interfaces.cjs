"use strict";
const U=require("./review_utils.cjs");
function checkInterfaces(I){
 const F=I.files,Q=[],c=(n,p)=>Q.push({name:n,pass:p===true}),eq=(n,a,b)=>c(n,U.same(a,b)),J=p=>JSON.parse(F[p]),rel=p=>p.startsWith(I.prefix+"/")?p.slice(I.prefix.length+1):p;
 const S=J("scope.json"),T=J("FULL_TYPE_INVENTORY.json"),M=J("CORE_MANIFEST.json"),code=F["prepare_next_history_gate.py"];
 eq("target-descriptor",U.H(JSON.stringify(U.canon(S.targets))).sha256,code.match(/TARGET_DESCRIPTOR_SHA="([0-9a-f]+)"/)?.[1]);eq("selected-module-constant",U.jsonAssignment(code,"EXPECTED_MODULES"),S.targets.map(x=>x.module));eq("selected-endpoint-constant",U.jsonAssignment(code,"EXPECTED_ENDPOINTS"),S.targets.flatMap(x=>x.endpoints));
 for(const [r,p]of Object.entries(M.roles))c("role/"+r,U.pin(F[rel(p.path)],p));eq("role-count",Object.keys(M.roles).length,102);
 const pins=U.jsonAssignment(code,"INPUT_PINS");eq("input-pin-map",pins,M.input_pins);eq("input-pin-count",Object.keys(pins).length,99);for(const [p,h]of Object.entries(pins))c("input/"+p,U.pin(F[p],h));
 eq("control-copy-paths",U.jsonAssignment(code,"CONTROL_FILES"),M.control_files);eq("executable-copy-paths",U.jsonAssignment(code,"EXECUTABLE_INPUT_FILES"),M.executable_input_files);eq("copy-counts",[M.control_files.length,M.executable_input_files.length],[132,123]);for(const p of M.control_files)c("whole-control-file/"+p,typeof F[p]==="string");
 for(const mod of T.modules){
 const t=S.targets.find(x=>x.module===mod.module),s=F[rel(t.source_path)],a=F[rel(t.audit_path)],g=JSON.parse(F[t.original_source_review.local_file]);
 c(mod.module+"/source",U.pin(s,{bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob}));c(mod.module+"/audit",U.pin(a,{bytes:t.audit_bytes,sha256:t.audit_sha256,git_blob:t.audit_git_blob}));c(mod.module+"/genuine",U.pin(F[t.original_source_review.local_file],t.original_source_review));
 eq(mod.module+"/genuine-status",[g.schema,g.status,g.native_acceptance,g.checks_failed],["p196-independent-source-api-review-v1","SOURCE_API_PASS_NATIVE_PENDING",false,0]);eq(mod.module+"/snapshot",g.reviewed_commit,t.review_snapshot_commit);eq(mod.module+"/endpoints",g.endpoints,mod.endpoints);eq(mod.module+"/imports",[...s.matchAll(/^import ([^\s]+)$/gm)].map(x=>x[1]),t.imports);
 for(const key of ["full_public_types","full_expanded_types","raw_public_types","raw_expanded_types","explicit_argument_counts"])eq(mod.module+"/"+key,g[key],mod[key]);
 for(const role of ["source","audit"]){for(const key of [role+"_origin_commit",role+"_snapshot",role+"_origin"])if(key in g)eq(mod.module+"/"+key,g[key],t[role+"_origin_commit"]);const e=g[role];eq(mod.module+"/"+role+"-path",e.path,t[role+"_origin_path"]);for(const k of ["git_blob","git_blob_sha1"])if(k in e)eq(mod.module+"/"+role+"-"+k,e[k],t[role+"_git_blob"]);}
 for(const ep of mod.endpoints){eq(ep+"/raw-source",U.sourceRaw(s,ep),mod.raw_public_types[ep]);c(ep+"/raw-audit",a.includes("example"+mod.raw_expanded_types[ep]+":="));eq(ep+"/full-type",mod.raw_public_types[ep].trim(),mod.raw_expanded_types[ep].trim());eq(ep+"/caller-order",t.argument_order[ep],mod.argument_order[ep]);eq(ep+"/caller-count",mod.argument_order[ep].length,mod.explicit_argument_counts[ep]);}
 eq(mod.module+"/numeric-imported-count",g.explicit_imported_types,mod.endpoints.length);
 }
 return Q;
}
module.exports={checkInterfaces};
