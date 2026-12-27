function(){
 const cp="research/checkpoints/e8-prefix-certificate-recovery/continuation145",entries=new Map(),groups=[];
 const add=(path,p,group)=>{if(!p||!p.git_blob||!Number.isInteger(p.bytes))throw Error("missing pin "+path);const e={path,type:"blob",mode:"100644",git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes,group};if(entries.has(path)&&entries.get(path).git_blob!==e.git_blob)throw Error("path collision "+path);entries.set(path,e);};
 const unit=(key,field,base,custodyKey,manifestFile="MANIFEST.json",custodyFile="CUSTODY.json")=>{const m=load(key),xs=m[field];if(!Array.isArray(xs))throw Error("unit "+key);let count=0;for(const x of xs){const path=x.path.startsWith("research/")||x.path.startsWith(".github/")?x.path:base+"/"+x.path;add(path,x.pin||x,key);count++;}add(base+"/"+manifestFile,load(key+"Pin"),key);if(custodyKey)add(base+"/"+custodyFile,load(custodyKey+"Pin"),key);groups.push({key,base,primary_payload_count:count,manifest:load(key+"Pin"),custody:custodyKey?load(custodyKey+"Pin"):null});};
 unit("FourEdgeCollectorRootManifest","artifacts",load("FourEdgeCollectorRootManifest").checkpoint,"FourEdgeCollectorRootCustody");
 unit("ThreeCollectorManifest","payloads","research/checkpoints/e8-seven-fifteen-three-crop623-source02-first-collector01","ThreeCollectorCustody");
 unit("ThreeCollectorRootManifest","artifacts",load("ThreeCollectorRootManifest").checkpoint,"ThreeCollectorRootCustody");
 unit("ThreeActualAdmissionManifest","artifacts",load("ThreeActualAdmissionManifest").checkpoint,"ThreeActualAdmissionCustody");
 unit("HeadFiveAuthorInventory","payloads","research/checkpoints/e8-margin-three-head-five-source-v1/closure","HeadFiveAuthorCustody","INVENTORY.json");
 unit("HeadFiveGenuineManifest","payloads",load("HeadFiveGenuineManifest").checkpoint_path,"HeadFiveGenuineCustody");
 unit("PrefixClockAuthorManifest","payloads","research/checkpoints/e8-prefix-clock-crop623-source-prepare01","PrefixClockAuthorCustody");
 unit("PrefixClockGenuineInventory","payloads",load("PrefixClockGenuinePublication").cp,"PrefixClockGenuineCustody","INVENTORY.json");
 unit("LeftActualPeerManifest","primary_payloads","research/checkpoints/e8-left-seam-heads-crop623-source01-actual-admission/peer","LeftActualPeerCustody");
 add("research/checkpoints/e8-left-seam-heads-crop623-source01-actual-admission/ROOT_ADMISSION.json",load("LeftRootActualAdmissionPin"),"LeftRootActualAdmission");
 unit("FourEdgeActualAdmissionManifest","artifacts",load("FourEdgeActualAdmissionManifest").checkpoint,"FourEdgeActualAdmissionCustody");
 unit("SixthResultCollectorManifest","payloads","research/checkpoints/e8-sixth03-carry624-native01-first-result-collector01","SixthResultCollectorCustody");
 unit("SixthResultCollectorRootManifest","artifacts",load("SixthResultCollectorRootManifest").checkpoint,"SixthResultCollectorRootCustody");
 const additional=[...load("Root145AdditionalControlList"),...load("Root145OriginalEvidenceList"),...["SixthResultCollectorAuthorPublication","SixthResultCollectorApproval","SixthResultCollectorArchiveGuard","SixthResultCollectorIntent","SixthResultCollectorActivationWholeEvidence","SixthResultCollectorReservation","SixthResultCollectorActivation"].map(k=>[k,load(k+"Pin").git_blob])];
 for(const[k]of additional)add(cp+"/evidence/"+k+(k.endsWith("RAW")?".log":".json"),load(k+"Pin"),"post144-evidence");
 add(cp+"/uncompiled-source/EightBulkMarginThreeSmallEvenHeads.lean",load("EvenSmallHeadsDraftSourcePin"),"unclosed-draft");
 for(const[k,file]of [["RootRecoveryUtilitiesSource","utilities.mjs"],["RootGitObjectIntegrityUtilitiesSource","git_identity.mjs"],["RootCompleteAdditiveTreeFunction","complete_tree.mjs"],["RootFetchPinnedTextFunction","fetch_text.mjs"],["CreateVerifiedTextBlobFunction","save_text.mjs"],["RootUpdateLiveFunction","update_live.mjs"],["Root145StageBuilder","stage_builder.mjs"]])add(cp+"/recovery/"+file,load(k+"Pin"),"recovery");
 const originals=[
 {kind:"CORRECTED_THREE_SOURCE02_ORIGINALS",...load("ThreeRootActualAdmission").original_subtree,publication:load("ThreeCollectorOriginalPublicationPin"),whole:load("ThreeCollectorOriginalWholePin"),producer:{head:"36c79e8c496859a7fda01c6bc4045f50c01db018",run:52172749602,job:161331470890},collector:{head:"b20dd3e2633b5d787016ccfb7824b9fbfba977d8",run:52176379094,job:161343270125},original_archives_consumed:true,source_admission:load("ThreeRootActualAdmissionPin")},
 {kind:"FOUR_EDGE_ON_CROP623_INTAKE624_ORIGINALS",...load("FourEdgeActualRootAdmission").original_subtree,publication:load("FourEdgeCollectorOriginalPublicationPin"),whole:load("FourEdgeCollectorOriginalWholePin"),producer:{head:"34366a32808be1ea14271829882a93a09d7a5c8a",run:52169743216,job:161321810141},collector:{head:"0d8286cbc483ddc8fa53a50931f532b0d6cdbd36",run:52176050270,job:161342216438},original_archives_consumed:true,actual_input_admission:load("FourEdgeActualRootAdmissionPin")}
 ];
 const out={schema:"p196.e8.continuation145.physical-inventory.v1",checkpoint:cp,parent:"6ca7d4e1003efd05a0d60fa03aa8aa226d6a71c9",parent_tree:"e7c2184158eef671033e37d5e663c777ba98c601",ordinary_entries:[...entries.values()].sort((a,b)=>a.path.localeCompare(b.path)),groups,original_subtrees:originals,original_tree_entries:originals.map(o=>({path:o.path,type:"tree",mode:"040000",sha:o.sha,files:o.files,original_audit:o.whole})),new_accepted_modules:0,new_accepted_endpoints:0,new_accepted_maps:["FourEdge-on-Crop623-624"],P196_status:"UNDECIDED",opaque_bodies_read:0};
 store("Root145Inventory",out);return out;
}
