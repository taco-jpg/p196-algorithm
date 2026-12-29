function setup228Controls(current225, source228, peer228, H) {
 const json=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x)),pin=H.fingerprint;
 const files={},module="OneEightLow111SmallSurvivorSuccessor",parent="OneEightLow111FifteenSixReduction";
 for(const [path,raw] of Object.entries(current225))if(path.startsWith("reference/baseline223/")||path.startsWith("accepted208/")||path.startsWith("accepted221/")||path.startsWith("accepted223/"))files[path]=raw;
 for(const path of ["STANDARD_LIBRARY_PINS.json","PUBLIC_EVIDENCE_EXPORT.py","reference/SHARED_LEAF_FAILURE_EXCERPT.py","reference/approved_helper/ROOT_INDEPENDENT_HELPER_REVIEW.json","reference/HASH_HELPERS.js","METADATA_INVERSE_REFERENCE.js","ROOT_CURRENT_ACTOR_REQUIREMENT.json"])files[path]=current225[path];
 files["source/"+module+".lean.txt"]=source228["source/"+module+".lean"];
 files["source/"+module+"Audit.lean.txt"]=source228["source/"+module+"Audit.lean"];
 files["reference/source_author/SOURCE_HANDOFF.json"]=source228["SOURCE_HANDOFF.json"];
 files["reference/source_peer/INDEPENDENT_SOURCE_REVIEW.json"]=peer228.main;
 files["reference/source_peer/PEER_COMPLETE.json"]=peer228.descriptor;
 files["reference/source_peer/PEER_READBACK.json"]=peer228.readback;
 const oldIds=JSON.parse(current225["reference/baseline223/ACCEPTED_OBJECT_IDENTITIES_50.json"]);
 const currentIds=JSON.parse(current225["ACCEPTED_OBJECT_IDENTITIES_52.json"]);
 const providerId=currentIds.objects.find(x=>x.module===parent);
 const ids={schema:"p196-sole228-exact51-accepted-object-identities-v1",status:"DISABLED_REMOTE_PROVIDER_IDENTITY_MAP",complete:true,original50_custody:pin(current225["reference/baseline223/ACCEPTED_OBJECT_IDENTITIES_50.json"]),original50_records_unchanged:true,original48_custody:oldIds.original48_custody,original48_records_unchanged:true,objects:[...oldIds.objects,providerId],unresolved:[],qualification:"All50 original baseline rows remain exact; only the original admitted221 provider is appended. Actual223 is the execution baseline and is not selected as a mathematical provider. No fresh physical presence is claimed."};
 files["ACCEPTED_OBJECT_IDENTITIES_51.json"]=json(ids);
 const selected=[...JSON.parse(current225["reference/baseline223/SOURCE_IMPORT_CLOSURE.json"]).topological_order,parent];
 const row=JSON.parse(current225["CLOSED_ACCEPTED_OBJECT_MANIFEST.json"]).objects.find(x=>x.module===parent);
 const name="same_small_low110_surviving_next_support",ns="P196.Research."+module;
 const sp=pin(files["source/"+module+".lean.txt"]),ap=pin(files["source/"+module+"Audit.lean.txt"]);
 const target={module,source_origin_handoff:pin(files["reference/source_author/SOURCE_HANDOFF.json"]).git_blob_sha1,source_origin_commit:"36b4b27b2f40efb6d56457af30a1cc42d42477f9",source_review_commit:"1a97aa2b26cb323c0e1037a4689d147890cb4e11",source_review_blob:pin(peer228.main).git_blob_sha1,source_peer_descriptor:pin(peer228.descriptor).git_blob_sha1,source_peer_readback:pin(peer228.readback).git_blob_sha1,source_review_scope:"Root-authored17/full17; Cap116/18 genuine source review reused. No original26 consumer or canonical corridor return claim.",source_pin:[sp.bytes,sp.sha256],source_git_sha1:sp.git_blob_sha1,source_imports:[parent],source_commands:["#check "+name,"#print axioms "+name],source_queries:[["check",ns+"."+name],["axioms",ns+"."+name]],audit_pin:[ap.bytes,ap.sha256],audit_git_sha1:ap.git_blob_sha1,audit_imports:[module],audit_commands:["#check literal_"+name,"#print axioms literal_"+name],audit_queries:[["check",ns+"Audit.literal_"+name],["axioms",ns+"Audit.literal_"+name]],literal_declarations:1};
 return{files,module,parent,target,selected,providerRow:row,providerId};
}
