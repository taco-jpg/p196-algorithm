return function(H,load){
 const ROOT="research/orbit196/nongrowth-windows/source-history/first-hit-and-growing-carries";
 const originalPrefix="research/checkpoints/2fda-native-symbolic/checkpoint161_continuation/";
 const state=load("Main33:body-custody:state"),extras=load("Main33:history:extra-complete").records;
 const logical=JSON.parse(load("Main33:context:389c1963540995d5c2821cce01a0c098fadfb632").text);
 const physical=load("Main33:physical-artifacts");
 const artifacts=new Map(physical.map(r=>[r.pin.blob,r]));
 const modulePaths={
  Sources4:"one-zero/source-and-port-constructions/source-inversions.lean.txt",
  Ports4:"one-zero/source-and-port-constructions/correlated-ports.lean.txt",
  GrowingSource2:"one-zero/growing-source/source.lean.txt",
  CarryFrame2:"one-zero/carry-frame/source.lean.txt",
  NineNinePredecessors5:"first-hit/nine-nine-predecessors/source.lean.txt",
  NineZeroExclusion5:"first-hit/nine-zero-exclusions/source.lean.txt",
  NineNineEleven10:"p-zero/nine-nine-eleven/source.lean.txt",
  FiveFiveThree17:"p-zero/five-five-three/source.lean.txt"
 };
 const special=new Map(logical.raw_source_object_pairs.map(r=>[r.source.blob,modulePaths[r.label]]));
 special.set("5fedf7022a0d8b21b2595dcd94a3d7082549b755","one-zero/growing-history/pending/source.lean.txt");
 function slug(x){return x.replace(/intermediate349/g,"intermediate-repair").replace(/author4/g,"author").replace(/RootAuthorReproduction/g,"IndependentReproduction").replace(/RootPeer/g,"IndependentPeer").replace(/root_repair/g,"validation_repair").replace(/root_linter_delta/g,"validation_delta").replace(/([a-z0-9])([A-Z])/g,"$1-$2").replace(/_/g,"-").replace(/[^A-Za-z0-9.\/-]+/g,"-").replace(/-+/g,"-").replace(/^-|-$/g,"").toLowerCase().replace(/root-/g,"independent-");}
 function rolePath(role){
  const rules=[
   [/^CP161CapCurrentAuthorIndex(?::(.*))?$/,"p-zero/nine-nine-eleven/author","index"],
   [/^CP161CapCurrentPeerIndex(?::(.*))?$/,"p-zero/nine-nine-eleven/peer","index"],
   [/^CP161CapCurrentAuthor(.*)$/,"p-zero/nine-nine-eleven/author","record"],
   [/^CP161CapCurrentPeer(.*)$/,"p-zero/nine-nine-eleven/peer","record"],
   [/^CP161CapPublicRecovery(.*)$/,"p-zero/nine-nine-eleven/recovery","record"],
   [/^Cap(.*)$/,"p-zero/nine-nine-eleven/native","record"],
   [/^CP161CarryFrameIndex(?::(.*))?$/,"one-zero/carry-frame/author","index"],
   [/^CP161CarryFrame(.*)$/,"one-zero/carry-frame","record"],
   [/^CP161LostGrowing(.*)$/,"one-zero/growing-source/recovery","record"],
   [/^CP161GrowingCache(.*)$/,"one-zero/growing-source/cache","record"],
   [/^CP161ConstructionSources4(.*)$/,"one-zero/source-and-port-constructions/sources","record"],
   [/^CP161ConstructionPorts4(.*)$/,"one-zero/source-and-port-constructions/ports","record"],
   [/^CP161Sources4OriginalNative(?::(.*))?$/,"one-zero/source-and-port-constructions/sources/native","gate"],
   [/^CP161Ports4OriginalNative(?::(.*))?$/,"one-zero/source-and-port-constructions/ports/native","gate"],
   [/^CP161ConstructionPartial(.*)$/,"one-zero/source-and-port-constructions/partial","record"],
   [/^ConstructionPartial:(.*)$/,"one-zero/source-and-port-constructions/partial","record"],
   [/^CP161CorrectedHostControlIndex(?::(.*))?$/,"recovery/host-controls","index"],
   [/^CP161CorrectedHostControl(.*)$/,"recovery/host-controls","record"],
   [/^CP161OrbitRootPeer(.*)$/,"first-hit/nine-nine-predecessors/peer","record"],
   [/^OrbitRootPeer:(.*)$/,"first-hit/nine-nine-predecessors/peer","record"],
   [/^OrbitAuthor:(.*)$/,"first-hit/nine-nine-predecessors/author","record"],
   [/^OrbitNineNine5(.*)$/,"first-hit/nine-nine-predecessors/native","record"],
   [/^CP161Orbit(.*)$/,"first-hit/nine-nine-predecessors/author","record"],
   [/^CP161NineZero(.*)$/,"first-hit/nine-zero-exclusions/recovery","record"],
   [/^NineZeroNative:(.*)$/,"first-hit/nine-zero-exclusions/native","record"],
   [/^NineZeroArchive:(.*)$/,"first-hit/nine-zero-exclusions/transport","record"],
   [/^CP162FiveFiveThree(.*)$/,"p-zero/five-five-three","record"],
   [/^CP161StableActual3(.*)$/,"one-zero/growing-history/pending","record"],
   [/^StableActual3:(.*)$/,"one-zero/growing-history/pending","record"]
  ];
  const fixed={
   ConstructionRecoverySelection85:"recovery/dependencies/recovery-selection",
   LIVE87:"recovery/dependencies/current-state",
   LIVE87PointerVerification:"recovery/dependencies/current-pointer-verification",
   RecoveryStorageRelocation:"recovery/dependencies/storage-relocation",
   RecoveryMissingRawSearch:"recovery/dependencies/missing-raw-object-search",
   RecoveryFull132Materialization:"recovery/dependencies/complete-materialization"
  };
  if(fixed[role])return fixed[role];
  for(const [re,dir,fallback] of rules){const m=role.match(re);if(m){const tail=(m[1]||fallback).replace(/:/g,"/").replace(/\.(json|py|js|cjs|lean|txt|log|b64)$/,"");return dir+"/"+slug(tail);}}
  throw Error("Unclassified semantic role: "+role);
 }
 function suffix(path){if(path.endsWith(".lean.txt"))return ".lean.txt";if(/\.py$/.test(path))return ".py.original";if(/\.js$/.test(path))return ".js.original";if(/\.b64$/.test(path))return ".b64";if(/\.log$/.test(path))return ".log";if(/\.json$/.test(path))return ".json";throw Error("Unsupported artifact extension: "+path);}
 const rows=[];
 for(const r of state.records){
  let relative,roles=[],classification;
  const art=artifacts.get(r.identity.git_blob);
  if(art){roles=art.roles;relative=special.get(r.identity.git_blob)||rolePath(roles[0])+suffix(r.path);classification=r.path.endsWith(".lean.txt")?"historical-nonactive-lean-source":/\.(py|js)$/.test(r.path)?"inert-historical-executable":r.path.endsWith(".b64")?"opaque-literal-object-transport":"historical-evidence";}
  else if(r.path.startsWith(".github/")){
   relative=r.path.endsWith(".py")?"publication/controls/publish-original-checkpoint.py.original":"publication/controls/publication-workflow.yml.original";roles=["original-one-shot-publication-control"];classification="inert-original-publication-control";
  }else{
   const rel=r.path.slice(originalPrefix.length);
   if(rel.startsWith("repair001/"))relative="publication/extension-repair/"+rel.slice("repair001/".length);
   else relative="publication/current/"+(rel==="README.md"?"README.original.md":rel);
   roles=["original-publication-metadata"];classification=rel.startsWith("repair001/")?"historical-publication-repair":"original-publication-metadata";
  }
  rows.push({original_path:r.path,selected_origin:{commit:"9b8209e865bf78c5108dc6fa548de3c27adde983",tree:"1f15282c23b54a91e2e8f1825774d720199ef54e",path:r.path},mode:r.mode,identity:r.identity,canonical_path:ROOT+"/"+relative,roles,classification,whole_body_part:{kind:"current",index:r.part_index},unchanged_bytes:true});
 }
 for(const r of extras){
  const rel=r.original_path.startsWith(".github/")?"publication/controls/publish-before-path-repair.py.original":"publication/initial-preparation/"+(r.original_path.endsWith("/README.md")?"README.original.md":r.original_path.split("/").at(-1));
  const selectedCommit="54a827c2180ebecb8e590a7bcbd2303abd243d6d";
  const version=load("Main33:history").typed_versions.find(x=>x.path===r.original_path&&x.identity.git_blob===r.identity.git_blob);
  if(!version?.occurrences.some(x=>x.commit===selectedCommit))throw Error("Historical context cut does not contain the exact version");
  const c=load("Main33:history:commits").find(x=>x.sha===selectedCommit);
  rows.push({original_path:r.original_path,selected_origin:{commit:selectedCommit,tree:c.tree,path:r.original_path},mode:r.mode,identity:r.identity,canonical_path:ROOT+"/"+rel,roles:["superseded-original-version"],classification:r.original_path.startsWith(".github/")?"inert-original-publication-control":"superseded-original-metadata",whole_body_part:{kind:"historical",index:0},unchanged_bytes:true});
 }
 const destinations=new Set();for(const r of rows){if(destinations.has(r.canonical_path))throw Error("Destination collision: "+r.canonical_path);destinations.add(r.canonical_path);}
 const history=load("Main33:history").typed_versions.filter(x=>!x.path.startsWith("docs/"));
 for(const r of rows)r.original_versions=history.filter(x=>x.identity.git_blob===r.identity.git_blob&&x.mode===r.mode);
 const known=new Set(rows.map(x=>x.identity.git_blob));if(history.some(x=>!known.has(x.identity.git_blob)))throw Error("Unpreserved original body");
 return {schema:"main33-subject-routing-v1",subject_root:ROOT,rows,original_role_aliases:logical.roles,existing_reuses:load("Main33:reuses").rows,selected_modules:logical.raw_source_object_pairs.map(m=>({...m,canonical_source:rows.find(r=>r.identity.git_blob===m.source.blob).canonical_path,current_native_acceptance:null})),referenced_only:logical.referenced_only,counts:{literal_rows:rows.length,current_tip_rows:state.records.length,older_version_rows:extras.length,original_path_versions:history.length,role_aliases:logical.roles.length,reuses:load("Main33:reuses").rows.length},qualifications:["All original source and evidence bodies remain literal; original names and namespaces are retained inside those bodies.","Published native statuses are historical records only. This migration runs no Lean, Python, object decoding or replay.","The two one-shot publication controls and all archived Python/JavaScript helpers have inert names outside live workflow/tool roots.","Every original path version is retained through this map and the required original-tip parent. The five generated documentation paths remain in original history and are deferred for current regeneration."]};
}