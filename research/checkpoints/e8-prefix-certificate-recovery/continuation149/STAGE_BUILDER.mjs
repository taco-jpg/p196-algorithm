function(){
 const s=JSON.parse(load("Root149DraftBeforeResetText")),cp=s.checkpoint,E=new Map(s.ordinary_entries.map(x=>[x.path,x]));
 function add(path,x,group){const p=x.pin||x;if(!p?.git_blob||!Number.isInteger(p.bytes))throw Error("pin "+path);const e={path,git_blob:p.git_blob,sha256:p.sha256,bytes:p.bytes,type:"blob",mode:"100644",group,opaque:false};if(E.has(path)&&E.get(path).git_blob!==p.git_blob&&path!==cp+"/STAGE_BUILDER.mjs")throw Error("path conflict "+path);E.set(path,e);}
 for(const x of load("FifthPrepareGenuinePublication").files)add(x.path,x,"fifth_preparer_genuine");
 add("research/checkpoints/e8-phase-nine-fifth-carry624-source-prepare01/independent-control-review/HANDOFF.json",load("FifthPrepareGenuineHandoffPin"),"fifth_preparer_genuine");
 const lm=load("LeftResultCollectorGenuineManifest"),lookup=new Map(lm.artifacts.map(x=>[x.git_blob,x]));
 for(const k of["LeftResultCollectorGenuineManifest","LeftResultCollectorGenuineCustody"])lookup.set(load(k+"Pin").git_blob,load(k+"Pin"));
 for(const x of load("LeftResultCollectorGenuineHandoff").complete_peer_entries)add(x.path,lookup.get(x.sha),"left_collector_genuine");
 add("research/checkpoints/e8-left-native01-first-result-collector-independent-review/HANDOFF.json",load("LeftResultCollectorGenuineHandoffPin"),"left_collector_genuine");
 for(const k of["RootPost148Increment2","RootPostResetAutomationReceipt","RootPrefixNativeLogResetCustody","RootPrefixNativeTerminal","RootPrefixNativeOriginalLogGuard","RootFifthPrepareApproval","RootFifthPrepareActivation","RootLeftCollectorApproval","RootLeftCollectorActivation","ThreeNative02OriginalBinding","ThreeNative02OriginalWholeManifest"])
  add(cp+"/evidence/"+k+".json",load(k+"Pin"),"post_reset_closed_evidence");
 for(const [name,obj]of[["FifthPrepareGuard",load("RootFifthPrepareActivation").guard],["FifthPrepareIntent",load("RootFifthPrepareActivation").intent],["FifthPrepareFreshWhole",load("RootFifthPrepareApproval").fresh_whole],["LeftCollectorGuard",load("RootLeftCollectorActivation").guard],["LeftCollectorIntent",load("RootLeftCollectorActivation").intent],["LeftCollectorFreshWhole",load("RootLeftCollectorApproval").root_fresh_whole]])
  add(cp+"/evidence/"+name+".json",obj,"activation_evidence");
 const b=load("ThreeNative02OriginalBinding");
 for(const [name,obj]of[["COLLECTOR_TERMINAL",b.collector.terminal],["COLLECTOR_LOG_GUARD",b.collector.log_guard],["COLLECTOR_ORIGINAL_LOG_API",b.collector.log_API],["COLLECTOR_ORIGINAL_LOG_RAW",b.collector.log_RAW],["ORIGINAL_PUBLICATION",b.publication],["ARCHIVE_IDENTITY_CHECKS",b.archive_identity_checks]])
  add(cp+"/three_native02_originals/"+name+(name.endsWith("RAW")?".log":".json"),obj,"complete_original_custody");
 for(const x of load("ThreeNative02OriginalWholeManifest").parts)add(cp+"/three_native02_originals/whole/part-"+String(x.index).padStart(3,"0")+".jsonpart",x,"complete_original_whole");
 add(cp+"/history/UNPUBLISHED_DRAFT_INVENTORY.json",load("Root149DraftBeforeResetPin"),"reset_recovery_history");
 add(cp+"/STAGE_BUILDER.mjs",load("Root149StageBuilderPin"),"recovery");
 for(const x of load("FoundationPrefixGenuinePublication").files)add(x.path,x,"foundation_genuine");
 const fp="research/checkpoints/e8-seven-fifteen-three-crop623-native02-first-result-collector01/independent-foundation-prefix-review-v1";
 add(fp+"/FINAL_CUSTODY.json",load("FoundationPrefixGenuineCustodyPin"),"foundation_genuine");add(fp+"/HANDOFF.json",load("FoundationPrefixGenuineHandoffPin"),"foundation_genuine");add(fp+"/FULL_PUBLICATION.json",load("FoundationPrefixGenuinePublicationPin"),"foundation_genuine");add(fp+"/ROOT_ACCEPTANCE.json",load("RootFoundationAcceptancePin"),"foundation_root");
 s.ordinary_entries=[...E.values()].sort((a,b)=>a.path.localeCompare(b.path));
 const o=b.subtree,audit={parts_manifest:load("ThreeNative02OriginalWholeManifestPin"),binding:load("ThreeNative02OriginalBindingPin"),checks:33199,nodes:275,files:1992};
 s.original_subtrees.push({...o,type:"tree",mode:"040000",original_audit:audit,classification:"NEW_CLOSED_COMPLETE_ORIGINAL_COHORT"});
 s.original_tree_entries.push({path:o.path,sha:o.sha,type:"tree",mode:"040000",original_audit:audit});
 s.new_original_files=1992;s.total_tracked_original_files=17975;s.new_accepted_modules=1;s.new_accepted_endpoints=1;
 s.groups.push({role:"fifth_preparer_genuine",manifest:load("FifthPrepareGenuineManifestPin"),custody:load("FifthPrepareGenuineCustodyPin")},{role:"left_collector_genuine",manifest:load("LeftResultCollectorGenuineManifestPin"),custody:load("LeftResultCollectorGenuineCustodyPin")});
 s.supersedes_unpublished_inventory=load("Root149DraftBeforeResetPin");s.shared_reset_custody=load("RootPrefixNativeLogResetCustodyPin");return s;
}
