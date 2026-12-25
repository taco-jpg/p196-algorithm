function buildIndexRetryMetadata(cfg,r,old,U,G){
 const clone=x=>JSON.parse(JSON.stringify(x)),sort=x=>Array.isArray(x)?x.map(sort):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sort(x[k])])):x;
 const canonical=x=>JSON.stringify(sort(x)).replace(/[\u0080-\uffff]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"));
 const pin=t=>{const b=U.utf8encode(t);return{bytes:b.length,sha256:U.sha256(b),git_blob:G(b,U)};};
 const source=r.repair_source,audit=r.repair_audit,review=r.repair_compatible_review,d=review.data;
 if(d.reviewed_commit!==cfg.source_commit||d.schema!=="p196-independent-source-api-review-v1"||d.status!=="SOURCE_API_PASS_NATIVE_PENDING"||d.native_acceptance!==false||d.checks_failed!==0||d.blockers.length!==0||d.full_expanded_audit_matches_public_type_byte_for_byte!==true)throw Error("review required fields");
 for(const role of ["source","audit"]){const a=r["repair_"+role],p=d[role];if(p.commit!==a.commit||p.path!==a.path||p.bytes!==a.pin.bytes||p.sha256!==a.pin.sha256||p.git_blob_sha1!==a.pin.git_blob||p.git_blob!==p.git_blob_sha1)throw Error("review pin "+role);}
 const scope=clone(r.baseline_scope.data),t=scope.targets[0],localBefore=canonical(scope.targets[1]);
 for(const role of ["source","audit"]){const a=r["repair_"+role];t[role+"_origin_commit"]=a.commit;t[role+"_origin_path"]=a.path;t[role+"_bytes"]=a.pin.bytes;t[role+"_sha256"]=a.pin.sha256;t[role+"_git_blob"]=a.pin.git_blob;}
 t.original_source_review={commit:review.commit,path:review.path,local_file:"reviews/NineTailObstruction.NATIVE_REVIEW.json",...review.pin};
 if(canonical(scope.targets[1])!==localBefore)throw Error("local target changed");
 if(canonical(d.endpoints)!==canonical(t.endpoints)||d.module!==t.module)throw Error("endpoint change");
 const pub={},expanded={};
 for(const match of source.content.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)){const start=match.index+match[0].length;pub[t.module+"."+match[1]]=source.content.slice(start,source.content.indexOf(":=",start)).trim();}
 const es=[...audit.content.matchAll(/^example\b/gm)];if(es.length!==3)throw Error("audit count");es.forEach((x,i)=>{const st=x.index+x[0].length;expanded[t.endpoints[i]]=audit.content.slice(st,audit.content.indexOf(":=",st)).trim();});
 if(canonical(pub)!==canonical(expanded)||canonical(pub)!==canonical(d.full_public_types)||canonical(expanded)!==canonical(d.full_expanded_types))throw Error("full type mismatch");
 for(const [name,type]of Object.entries(pub))if(old.typeInventory.types[name]!==type)throw Error("old public type changed");
 if(audit.content!==old.records.obstruction_audit.content)throw Error("audit changed");
 const compatible=clone(d);delete compatible.full_expanded_audit_matches_public_type_byte_for_byte;delete compatible.source.git_blob_sha1;delete compatible.audit.git_blob_sha1;
 if(JSON.stringify(compatible,null,2)+"\n"!==r.repair_review.content)throw Error("genuine report three-alias inverse");
 Object.assign(scope,{status:"UNFROZEN",source_commit:null,activation_base:null,root_control_review:null,independent_control_review:null});
 const descriptor=U.sha256(U.utf8encode(canonical(scope.targets)));
 const api=clone(old.api);api.status="REPAIRED_SOURCE_REVIEW_BOUND_NATIVE_PENDING";api.targets=clone(scope.targets);api.original_source_reviews[0]={commit:r.repair_review.commit,path:r.repair_review.path,...r.repair_review.pin};api.native_review_metadata_adapters[0]={...t.original_source_review,qualification:"Genuine reviewer-published metadata-only three-alias compatibility successor; original report retained separately."};api.normalization.fixed_source_sha256=source.pin.sha256;api.repair_provenance={paired_source:cfg.source_commit,genuine_review:r.repair_review.commit,genuine_compatibility_review:review.commit,prior_source:r.baseline_scope.data.targets[0].source_origin_commit,prior_full_review:old.records.obstruction_original_review.commit,prior_metadata_adapter_file:"ONE_COLUMN_REVIEW_METADATA_ADAPTER.json",prior_adapter_status:"HISTORICAL_PRIOR_186879_ONLY",proof_local_inserted_bytes:78,source_type_changes:0,audit_changes:0};
 return{scope,targets:scope.targets,descriptor,sourceAPI:api,texts:{scope:JSON.stringify(scope,null,2)+"\n",source_api:JSON.stringify(api,null,2)+"\n"},pins:{scope:pin(JSON.stringify(scope,null,2)+"\n"),source_api:pin(JSON.stringify(api,null,2)+"\n")},modules:scope.targets.map(x=>x.module),endpoints:scope.targets.flatMap(x=>x.endpoints),sourcePublicTypes:pub,sourceExpandedTypes:expanded};
}
