return function(H,SOURCE,externalByGit){
 const records=new Map();
 function add(r,text){if(typeof text!=="string")throw Error("Required complete record absent: "+r.path);const p=H.pin(text);if(!["git_blob","bytes","sha256"].every(k=>p[k]===r.identity[k]))throw Error("Complete record identity differs: "+r.path);if(records.has(r.path))throw Error("Duplicate record path");records.set(r.path,{identity:r.identity,text});}
 for(const r of SOURCE.inline_records)add(r,r.complete_utf8);
 for(const r of SOURCE.required_external_records){const t=externalByGit instanceof Map?externalByGit.get(r.identity.git_blob):externalByGit[r.identity.git_blob];add(r,t);}
 const get=p=>{if(!records.has(p))throw Error("Missing named input "+p);return records.get(p);};
 const json=p=>JSON.parse(get(p).text),historyIndex=json("original/history-index.json");
 const byGit=new Map([...records.values()].map(r=>[r.identity.git_blob,r]));
 const X={graph:json("original/graph.json"),net:json("original/net.json").complete_net_delta,historyIndex,historyParts:historyIndex.parts.map(p=>{const r=byGit.get(p.identity.git_blob);if(!r)throw Error("Missing complete history part");return r;}),bodyIndex:json("original/body-index.json"),routing:json("placement/routing.json"),contexts:json("original/status-contexts.json"),authored:SOURCE.authored_files.map(f=>({path:f.physical_path,role:f.role,identity:f.identity,text:get(f.record_path).text})),pairs:json("placement/text-correspondence.json"),operations:json("placement/operations.json"),overlay:json("placement/overlay.json"),binding:json("placement/accepted-base.json"),qualification:json("author/draft-qualification.json")};
 for(const p of X.bodyIndex.parts){if(!byGit.has(p.identity.git_blob))throw Error("Required complete original body part absent");}
 return {X,complete_records:records,helper_code:{hash:get("author/hash.js").text,raw_reader:get("author/git-reader.js").text,checker:get("author/check-main32.js").text},qualification:"The required original-body parts are authenticated complete records. The static author checker reuses the prior whole-payload custody and does not silently claim a second payload pass or archive-member extraction."};
};