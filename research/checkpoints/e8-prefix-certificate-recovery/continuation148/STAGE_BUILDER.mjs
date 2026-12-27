function(){
 const cp="research/checkpoints/e8-prefix-certificate-recovery/continuation148",E=new Map(),groups=[];
 function add(path,x,group){const p=x.pin||x,e={path,git_blob:p.git_blob||p.sha,sha256:p.sha256,bytes:p.bytes,type:"blob",mode:"100644",group};if(E.has(path)&&E.get(path).git_blob!==e.git_blob)throw Error("collision "+path);if(!e.git_blob||!Number.isInteger(e.bytes))throw Error("missing pin "+path);E.set(path,e);}
 function unit(key,field,custody,base,manifestName="MANIFEST.json",custodyName="CUSTODY.json"){const m=load(key);for(const x of m[field])add(x.path,x,key);add(base+"/"+manifestName,load(key+"Pin"),key);add(base+"/"+custodyName,load(custody+"Pin"),key);groups.push({key,payloads:m[field].length,manifest:load(key+"Pin"),custody:load(custody+"Pin")});}
 const ma=load("MarginThreeAuthorManifest"),mab="research/checkpoints/e8-margin-three-seam-ports-source-v1";
 for(const x of ma.complete_candidate_additions){add(x.path,x,"margin_author");for(const p of x.additional_paths||[])add(p,x,"margin_author");}
 const mas=new Set(ma.complete_candidate_additions.map(x=>x.pin.git_blob));
 for(const x of ma.payloads)if(!mas.has(x.pin.git_blob))add(mab+"/author-evidence/"+x.role+".json",x,"margin_author");
 add(mab+"/FULL_READBACK_MANIFEST.json",load("MarginThreeAuthorManifestPin"),"margin_author");add(mab+"/REPOSITORY_CUSTODY.json",load("MarginThreeAuthorCustodyPin"),"margin_author");
 unit("MarginThreePeerManifest","payloads","MarginThreePeerCustody",mab+"/independent-source-review");
 unit("LeftNativePeerManifest","payloads","LeftNativePeerCustody","research/checkpoints/e8-left-seam-heads-crop623-native01-independent-review-v1","PEER_MANIFEST.json","PEER_CUSTODY.json");
 for(const e of load("FifthNewHandoff").complete_published_additions)add(e.path,e,"fifth_author");
 add("research/checkpoints/e8-phase-nine-fifth-predecessor-bound-source-v1/HANDOFF.json",load("FifthNewHandoffPin"),"fifth_author");
 unit("RootFifthPeerManifest","artifacts","RootFifthPeerCustody","research/checkpoints/e8-phase-nine-fifth-predecessor-bound-source-v1/root-review");
 const repair="research/checkpoints/e8-postseven-private-projection-repair-source-v1";
 for(const [name,key] of [["EightBulkPostSevenPrefixRestrictions.lean","PostSevenProjectionRepairSource"],["SOURCE_API.json","PostSevenProjectionRepairAPICorrected"],["EXACT_DELTA.json","PostSevenProjectionRepairDelta"],["UNIT.json","PostSevenProjectionRepairCorrectedUnit"],["ACTUAL_FAILURE.json","ThreeNative02FailureBinding"],["FAILED_BUILD.log","ThreeNative02ExactFailedBuildLog"],["history/FIRST_METADATA_API.json","PostSevenProjectionRepairAPI"],["history/FIRST_METADATA_UNIT.json","PostSevenProjectionRepairSourceUnit"]])add(repair+"/"+name,load(key+"Pin"),"projection_repair");
 const rp=load("PostSevenRepairPeerManifest");
 for(const x of rp.primary)add(repair+"/independent-source-review/"+x.role+(x.role==="peer_verifier"?".mjs":".json"),x,"projection_peer");
 const prim=new Set(rp.primary.map(x=>x.pin.git_blob));
 for(const x of rp.unique_payloads)if(!prim.has(x.pin.git_blob))add(repair+"/independent-source-review/context/"+x.pin.git_blob+".txt",x,"projection_peer_context");
 add(repair+"/independent-source-review/MANIFEST.json",load("PostSevenRepairPeerManifestPin"),"projection_peer");add(repair+"/independent-source-review/CUSTODY.json",load("PostSevenRepairPeerCustodyPin"),"projection_peer");
 const keys=["Root147Publication","Root147WholeEvidence","Root147Recovery","Root147AutomationReceipt","Root147LiveSnapshot","ThreeNative02Terminal","ThreeNative02OriginalLogGuard","ThreeNative02OriginalLogAPI","ThreeNative02OriginalLogRAW","ThreeNative02ExactFailedBuildLog","ThreeNative02FailureBinding","LeftNativeApproval","LeftNativeRefGuard","LeftNativeRefIntent","LeftNativeWhole","LeftNativeActivation","LeftNativeAuditQualification","LeftNativeQualificationCustody","PrefixNativeAuthorPacket"];
 for(const k of keys)add(cp+"/evidence/"+k+(k.endsWith("RAW")||k.endsWith("BuildLog")?".log":k==="Root147LiveSnapshot"?".md":".json"),load(k+"Pin"),"post147_evidence");
 add(cp+"/STAGE_BUILDER.mjs",load("Root148StageBuilderPin"),"recovery");
 return {schema:"p196.e8.continuation148.physical-inventory.v1",checkpoint:cp,parent:"3097a0f6ebec3bbe40757d7925af75cf35fb0d34",parent_tree:"f78ac1c8ffbc4f4bb4c6f181b9670b3e8c535f5c",ordinary_entries:[...E.values()].sort((a,b)=>a.path.localeCompare(b.path)),groups,original_subtrees:[],original_tree_entries:[],new_original_files:0,total_tracked_original_files:15983,new_accepted_modules:0,new_accepted_endpoints:0,opaque_body_reads:0,P196_status:"UNDECIDED"};
}