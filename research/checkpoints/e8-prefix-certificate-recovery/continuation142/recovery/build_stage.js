function(){
 const cp="research/checkpoints/e8-prefix-certificate-recovery/continuation142";
 const originals=[{path:load("ThreeActualRoot").original_prefix,type:"tree",mode:"040000",sha:load("ThreeActualRoot").complete_original_subtree,files:425,original_audit:load("ThreeActualRoot").complete_original_tree},load("Boundary03FourAdmission").original_subtree];
 const map=new Map(),groups=[],covered=[],pool=new Map();
 const specs=[
 ["ThreeNativeManifest","research/checkpoints/e8-seven-fifteen-three-crop623-native01","ThreeNativeCustody"],
 ["ThreeCollectorPeerCustody","research/checkpoints/e8-seven-fifteen-three-crop623-source01-first-collector01/independent-control-review",null],
 ["BoundaryResultCollectorCustody","research/checkpoints/e8-boundary-six-crop623-native03-first-collector01",null],
 ["BoundaryResultCollectorPeerManifest","research/checkpoints/e8-boundary-six-crop623-native03-first-collector01/independent-review-v1","BoundaryResultCollectorPeerCustody"],
 ["Left03RepairManifest","research/checkpoints/e8-phase-two-six-left-boundary-ports-nil-repair02","Left03RepairCustody"],
 ["Late377AuthorManifest","research/checkpoints/e8-late-first-cycle-profile-source-v1","Late377AuthorCustody"],
 ["Late377PeerManifest","research/checkpoints/e8-late-first-cycle-profile-source-v1/independent-review","Late377PeerCustody"],
 ["MarginThreeAuthorManifest","research/checkpoints/e8-margin-three-seam-ports-source-v1","MarginThreeAuthorCustody"],
 ["OddThreeAuthorManifest","research/checkpoints/e8-margin-three-head-three-odd-exclusion-source-v1","OddThreeAuthorCustody"],
 ["CompositionPeerManifest","research/checkpoints/e8-margin-two-composition-chain-independent-review-v1/author-readback",null],
 ["CompositionPeerCustody","research/checkpoints/e8-margin-two-composition-chain-independent-review-v1",null],
 ["SevenPrefixPeerManifest","research/checkpoints/e8-four-head-prefix-clock-residual-source-v1/independent-review","SevenPrefixPeerCustody"],
 ["MarginTwoFinalPeerManifest","research/checkpoints/e8-five-fourteen-clock-margin-two-source-v1/independent_frontier","MarginTwoFinalPeerCustody"],
 ["Sixth02DirectCustody","research/checkpoints/e8-sixth03-carry624-source-prepare02",null],
 ["Sixth02DirectPeerManifest","research/checkpoints/e8-sixth03-carry624-source-prepare02/independent-review","Sixth02DirectPeerCustody"]
 ];
 const arr=m=>m.primary_payloads||m.payloads||m.artifacts||m.records||m.files;
 const sha=p=>p?.git_blob||p?.git_blob_sha||p?.sha;
 for(const [key] of specs){const m=load(key);if(!m||!Array.isArray(arr(m)))throw Error("Manifest absent "+key);for(const a of arr(m)){const p=a.pin||a;if(sha(p)&&p.sha256&&typeof p.bytes==="number")pool.set(sha(p),{git_blob:sha(p),sha256:p.sha256,bytes:p.bytes});}}
 function seed(v){if(!v||typeof v!=="object")return;if(sha(v)&&v.sha256&&typeof v.bytes==="number")pool.set(sha(v),{git_blob:sha(v),sha256:v.sha256,bytes:v.bytes});for(const x of Object.values(v))if(x&&typeof x==="object")seed(x);}
 for(const [k,,ck] of specs){seed(load(k));seed(load(k+"Pin"));if(ck)seed(load(ck+"Pin"));}
 for(const k of ["BoundaryResultCollectorRootApproval","BoundaryResultCollectorRootApprovalPin","BoundaryResultCollectorAuthorPin","BoundaryResultCollectorWholePin","BoundaryResultCollectorCustodyPin","BoundaryResultCollectorPeerManifestPin","BoundaryResultCollectorPeerCustodyPin"])seed(load(k));
 function add(path,p,group,role){
  if(!path||!p)throw Error("Missing path or pin "+group);
  if(path.startsWith("lean/"))throw Error("Active Lean path "+path);
  const sp=sha(p),pin=p.sha256&&typeof p.bytes==="number"?{git_blob:sp,sha256:p.sha256,bytes:p.bytes}:pool.get(sp);
  if(!pin||!sp||!pin.sha256||typeof pin.bytes!=="number")throw Error("Incomplete pin "+path+" "+sp);
  if(originals.some(o=>path.startsWith(o.path+"/"))){covered.push({group,path,pin,reason:"Exact original subtree covers this payload."});return;}
  const e={path,...pin,type:"blob",mode:"100644",group,...(role?{role}:{})};
  if(map.has(path)){if(map.get(path).git_blob!==sp)throw Error("Conflicting staged path "+path);return;}
  map.set(path,e);
 }
 for(const [key,base,ck] of specs){
  const before=map.size,m=load(key),a=arr(m),adds=m.complete_candidate_additions||m.candidate_additions||[];
  for(const r of adds){const p=r.pin||r;if(r.path)add(r.path,p,key,r.role);for(const q of r.additional_paths||[])add(typeof q==="string"?q:q.path,p,key,r.role);}
  for(let i=0;i<a.length;i++){
   const r=a[i],p=r.pin||r,paths=[];
   if(r.path)paths.push(r.path.includes("/")?r.path:base+"/"+r.path);
   if(r.name)paths.push(base+"/"+r.name);
   for(const b of r.bindings||[])if(b.path)paths.push(b.path);
   for(const q of r.additional_paths||[])paths.push(typeof q==="string"?q:q.path);
   if(paths.length)for(const path of paths)add(path,p,key,r.role);
   else if(![...map.values()].some(x=>x.git_blob===sha(p))){
    const role=(r.role||"payload").replace(/[^a-zA-Z0-9_-]/g,"_");
    add(base+"/custody/"+String(i).padStart(3,"0")+"_"+role+".json",p,key,r.role);
   }
  }
  add(base+"/REPOSITORY_MANIFEST_"+load(key+"Pin").git_blob.slice(0,12)+".json",load(key+"Pin"),key);
  if(ck){if(!load(ck+"Pin"))throw Error("Missing custody "+ck);add(base+"/REPOSITORY_CUSTODY_"+load(ck+"Pin").git_blob.slice(0,12)+".json",load(ck+"Pin"),key);}
  groups.push({group:key,added:map.size-before,manifest:load(key+"Pin"),custody:ck?load(ck+"Pin"):null});
 }
 const opaque=load("ThreeNativeManifest").opaque_existing_blob_alias;
 add(opaque.path,opaque.pin,"Native3 exact existing source-bundle alias","OPAQUE_EXISTING_ALIAS_BODY_NOT_READ");
 for(const k of ["BoundaryResultCollectorActivationEntries","Sixth02DirectActivationEntries"]){for(const r of load(k)||[])add(r.path,r,k);}
 const extras=[
 ["continuity/ROOT141_PUBLICATION.json","Root141Publication"],
 ["boundary03-native/TERMINAL.json","BoundaryNativeTerminal"],["boundary03-native/ORIGINAL_OWN_LOG_GUARD.json","BoundaryNativeOriginalLogGuard"],["boundary03-native/ORIGINAL_OWN_LOG_API.json","BoundaryNativeOriginalLogApi"],["boundary03-native/ORIGINAL_OWN_LOG.log","BoundaryNativeOriginalLogRaw"],
 ["boundary03-first-collector/ROOT_APPROVAL.json","BoundaryResultCollectorRootApproval"],["boundary03-first-collector/ACTIVATION.json","BoundaryResultCollectorActivation"],["boundary03-first-collector/TERMINAL.json","BoundaryResultCollectorTerminal"],["boundary03-first-collector/ORIGINAL_OWN_LOG_GUARD.json","BoundaryResultCollectorOriginalLogGuard"],["boundary03-first-collector/ORIGINAL_OWN_LOG_API.json","BoundaryResultCollectorOriginalLogApi"],["boundary03-first-collector/ORIGINAL_OWN_LOG.log","BoundaryResultCollectorOriginalLogRaw"],["boundary03-first-collector/ORIGINAL_PUBLICATION.json","BoundaryResultPublication"],["boundary03-first-collector/COMPLETE_ORIGINAL_TREE.json","BoundaryResultWholeClosed"],
 ["four-edge-accepted/ROOT_ADMISSION.json","Boundary03FourAdmission"],["four-edge-accepted/SEMANTIC_CHECKS.json","Boundary03FourSemantic"],
 ["left-repair/ROOT_SOURCE_REVIEW.json","Left03RootSourceReview"],
 ["three-first-collector/ROOT_APPROVAL.json","ThreeCollectorRootApproval"],["three-first-collector/TERMINAL.json","ThreeCollectorTerminal"],["three-first-collector/ORIGINAL_OWN_LOG_GUARD.json","ThreeCollectorOriginalLogGuard"],["three-first-collector/ORIGINAL_OWN_LOG_API.json","ThreeCollectorOriginalLogApi"],["three-first-collector/ORIGINAL_OWN_LOG.log","ThreeCollectorOriginalLogRaw"],
 ["three-actual-source/ROOT_ADMISSION.json","ThreeActualRoot"],["three-actual-source/COMPLETE_ORIGINAL_TREE.json","ThreeActualWhole"],["three-actual-source/SEMANTIC_CHECKS.json","ThreeActualSemantic"],["three-actual-source/ORIGINAL_PUBLICATION.json","ThreeActualPublication"],
 ["sixth-source01/ROOT_CONTROL_REVIEW.json","Sixth03RootControlReview"],["sixth-source01/ROOT_COMPLETE_TREE.json","Sixth03RootWhole"],["sixth-source01/ROOT_APPROVAL.json","Sixth03RootApproval"],["sixth-source01/ACTIVATION.json","Sixth03Activation"],["sixth-source01/TERMINAL.json","Sixth03Terminal"],["sixth-source01/ARTIFACTS_UNREQUESTED.json","Sixth03TerminalArtifacts"],["sixth-source01/ORIGINAL_OWN_LOG_GUARD.json","Sixth03OriginalLogGuard"],["sixth-source01/ORIGINAL_OWN_LOG_API.json","Sixth03OriginalLogApi"],["sixth-source01/ORIGINAL_OWN_LOG.log","Sixth03OriginalLogRaw"],
 ["sixth-source02/ROOT_APPROVAL.json","Sixth02DirectRootApproval"],["sixth-source02/ACTIVATION.json","Sixth02DirectActivation"],["sixth-source02/ACTIVATION_COMPLETE_TREE.json","Sixth02DirectActivationWhole"],["sixth-source02/EXACT_PREFIX_DIAGNOSIS.json","Sixth02PrefixDiagnosis"]
 ];
 for(const [n,k] of extras){if(!load(k+"Pin"))throw Error("Missing extra "+k);add(cp+"/"+n,load(k+"Pin"),"Exact current runtime and proof evidence");}
 for(const part of load("BoundaryResultWholeCheckParts"))add(cp+"/boundary03-first-collector/complete-checks/PART_"+String(part.index).padStart(2,"0")+".json",part.pin,"All33345 original-tree checks");
 const draft=load("Sixth02Custody");
 for(const r of draft.records.filter(x=>!x.role?.includes("ALIAS")))add(cp+"/history/superseded-materializer-draft/"+r.path,r,"Superseded unactivated draft complete text");
 add(cp+"/history/superseded-materializer-draft/REPOSITORY_CUSTODY.json",load("Sixth02CustodyPin"),"Superseded unactivated draft complete text");
 const stage={checkpoint:cp,parent:"ddf78117964a78dfb728b24e33d0ad6da7df9122",parent_tree:"1afee388860b60209d973eb77b6a49698998d799",ordinary_entries:[...map.values()],groups,original_subtrees:originals,covered_by_original_subtrees:covered,unverified_large_whole_blob_excluded:load("BoundaryResultWholeUnverifiedLargePin"),accepted_modules:1,accepted_endpoints:2,p196_status:"UNDECIDED"};
 store("Root142Stage",stage);return stage;
}
