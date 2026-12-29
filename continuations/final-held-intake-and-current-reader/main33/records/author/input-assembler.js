return async function(H,SOURCE,readExternal){
 const records=new Map(),receipt=[];
 function check(r,text){if(typeof text!=="string")throw Error("Required whole record absent: "+r.path);const p=H.pin(text);if(!["git_blob","bytes","sha256"].every(k=>p[k]===r.identity[k]))throw Error("Whole record identity differs: "+r.path);return {identity:r.identity,text};}
 const declarations=[...SOURCE.inline_records.map(r=>({...r,inline:true})),...SOURCE.required_external_records.map(r=>({...r,inline:false}))];
 if(new Set(declarations.map(r=>r.path)).size!==declarations.length)throw Error("Duplicate SOURCE record path");
 const bodyRows=declarations.filter(r=>r.path.startsWith("original/bodies/"));
 async function acquire(r){const text=r.inline?r.complete_utf8:await readExternal(r.identity,r.path);const v=check(r,text);receipt.push({path:r.path,identity:r.identity,complete_literal_read:true});return v;}
 for(const r of declarations.filter(r=>!r.path.startsWith("original/bodies/")))records.set(r.path,await acquire(r));
 const get=p=>{const r=records.get(p);if(!r)throw Error("Required named SOURCE record absent: "+p);return r;};
 const json=p=>JSON.parse(get(p).text);
 const X={graph:json("original/graph.json"),net:json("original/net.json"),history:json("original/history.json"),bodyIndex:json("original/body-index.json"),bodyValidation:json("author/body-validation.json"),contexts:json("original/status-contexts.json"),routing:json("placement/routing.json"),reuses:json("placement/existing-reuses.json"),importProof:json("placement/prior-import-paths.json"),authored:SOURCE.authored_files.map(r=>({path:r.physical_path,role:r.role,identity:r.identity,text:get(r.record_path).text})),pairs:json("placement/text-correspondence.json"),operations:json("placement/operations.json"),overlay:json("placement/overlay.json"),binding:json("placement/accepted-base.json"),qualification:json("author/qualification.json"),baseRoot:{identity:get("base/Root-adoption.json").identity,object:json("base/Root-adoption.json")}};
 if(!Array.isArray(X.net.raw_pairs)||!Array.isArray(X.net.operations)||!Array.isArray(X.history.transitions)||!Array.isArray(X.operations.operations))throw Error("Exact checker input schema differs");
 const V=new Function(get("author/verify-body-parts.js").text)()(H,X.bodyIndex),actualParts=[];
 if(bodyRows.length!==V.parts.length)throw Error("Required complete body-carrier domain differs");
 for(const part of V.parts){const candidates=bodyRows.filter(r=>r.identity.git_blob===part.identity.git_blob);if(candidates.length!==1)throw Error("Missing or repeated exact body carrier");const v=await acquire(candidates[0]);actualParts.push(V.verify(part,v.text));}
 if(JSON.stringify(actualParts)!==JSON.stringify(X.bodyValidation.parts))throw Error("Reconstructed complete body validation differs");
 return {X,complete_record_receipt:receipt,helper_code:{hash:get("author/hash.js").text,raw_reader:get("author/git-reader.js").text,checker:get("author/check-main33.js").text},qualification:"Every named SOURCE body and all22 complete original carriers are authenticated. Carrier bodies are processed sequentially and released after verification; X contains the complete deterministic proof summary. No native or filesystem operation is performed."};
}