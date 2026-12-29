return function(H,load){
 const ROOT=load("Main34:subject-root"),G=JSON.parse(load("Main34:history").text),N=JSON.parse(load("Main34:net").text);
 const V=load("Main34:history-validation-current"),state=load("Main34:body-custody-state");
 if(state.cursor!==load("Main34:nongenerated-domain").length||state.failures.some(r=>!r.resolution?.all_identity_fields_match))throw Error("Whole original custody must close first");
 const identities=new Map(state.records.concat(state.reused).map(r=>[r.identity.git_blob,r.identity]));
 const analysis=new Map(state.records.map(r=>[r.identity.git_blob,r.analysis]));
 const reuse=new Map(load("Main34:existing-reuses").map(r=>[r.identity.git_blob,r]));
 const A=JSON.parse(load("Main34:body:cedd1a163bf88592703ad9896823cceebe5473a7").text);
 const AI=JSON.parse(load("Main34:body:8ef0cdd65e716b81cf88c24dea0c9d41f8d68af0").text);
 const J=JSON.parse(load("Main34:body:7394a776f0330b9e7b5116d1cc16158e8c4fa722").text);
 const labels=new Map(AI.artifacts.map(r=>[r.pin.blob,r.labels]));
 const headRows=N.net_delta.operations.filter(r=>!r.path.startsWith("docs/")),headBy=new Map();
 for(const r of headRows){const k=r.after.mode+"\0"+r.after.sha;if(!headBy.has(k))headBy.set(k,[]);headBy.get(k).push(r.path);}
 const sourceInfo=new Map();
 for(const r of J.parents){const b=r.source?.blob||r.source?.git_blob;if(b)sourceInfo.set(b,{module:r.module,key:null,status:"original-configuration-parent-reference"});}
 for(const r of J.targets){const b=r.source?.blob||r.source?.git_blob;if(b)sourceInfo.set(b,{module:r.module,key:r.key,status:"latest-original-candidate-unverified-until-original-results"});}
 for(const r of A.accepted)sourceInfo.set(r.source.blob,{module:r.module,key:r.key,status:r.historical_cache_recovery?"original-historical-cache-recovery-through007":"original-frozen-acceptance-through007",exports:r.public_export_count});
 function slug(x){return x.replace(/([a-z0-9])([A-Z])/g,"$1-$2").replace(/[_ ]+/g,"-").replace(/[^A-Za-z0-9.-]/g,"-").replace(/-+/g,"-").replace(/^[-.]+|[-.]+$/g,"").toLowerCase().replace(/checkpoint162/g,"checkpoint").replace(/2fda/g,"research").replace(/agent-?\d+/g,"author");}
 function family(key,module=""){
  if(module.includes("Actual196BandOccurrence.")){const k=module.split("Actual196BandOccurrence.")[1];return "finite-occurrences/"+slug(k);}
  if(module.includes("Actual196TwoFourteenPZeroAOne"))return "p-zero/"+slug(module.split("Actual196TwoFourteenPZeroAOne")[1]);
  if(module.includes("Actual196TwoFourteenOuterOneZeroFiveFamily"))return "one-zero/"+slug(module.split("Actual196TwoFourteenOuterOneZeroFiveFamily")[1]);
  if(module.includes("Actual196OneGrowthFirstHitEighteenNine"))return "first-hit/eighteen-nine-ancestry";
  if(module.includes("Actual196FourteenEFamily"))return "orbit-bands/fourteen-e-family";
  if(module.includes("Actual196Band"))return "orbit-bands/"+slug(module.split("Actual196Band")[1]);
  const k=key.toLowerCase();
  if(k.startsWith("occurrence-"))return "finite-occurrences/"+slug(k.slice(11));
  if(k==="finite-first-pair")return "finite-occurrences/observed-band";
  if(k.startsWith("construction-"))return "one-zero/"+slug(k.slice(13));
  if(k==="orbit-eighteen-nine")return "first-hit/eighteen-nine-ancestry";
  if(k==="orbit-e-family")return "orbit-bands/fourteen-e-family";
  if(k.startsWith("orbit-band-"))return "orbit-bands/"+slug(k.slice(11));
  if(k.startsWith("cap-band-"))return "p-zero/band-"+slug(k.slice(9));
  if(k.startsWith("cap-"))return "p-zero/"+slug(k.slice(4));
  if(k.startsWith("band-"))return "orbit-bands/"+slug(k.slice(5));
  return null;
 }
 function inert(name){return /\.(py|sh|js|yml|yaml)$/.test(name)?name+".original":name;}
 function cleanRelative(path){return path.split("/").map(p=>slug(p)).join("/");}
 function route(v,path,isHead,last){
  const sha=v.git_blob,info=sourceInfo.get(sha),ll=labels.get(sha)||[];
  if(reuse.has(sha))return {canonical_path:reuse.get(sha).canonical_path,classification:"exact-existing-canonical-reuse",rule:"Three accepted Main33 complete bodies and current typed paths reused literally."};
  if(info&&v.path_versions.some(r=>/\.lean(?:\.txt)?$/.test(r.path))){const f=family(info.key||"",info.module)||"source-snapshots/"+slug(info.module.replace(/^P196\./,""));return {canonical_path:ROOT+"/"+f+"/source-"+sha.slice(0,12)+".lean.txt",classification:"archived-mathematical-source",rule:"Exact original module identity and explicit mathematical family; hash suffix distinguishes complete source versions.",module:info.module,original_scope:info.status};}
  const special={
   "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/MANIFEST.json":"publication/frozen-manifest.json",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/README.md":"publication/frozen-original-guide.md",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/native-acceptance.json":"publication/acceptance-through007.json",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/original-artifacts.json":"publication/original-artifacts.json",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/author-artifacts/INDEX.json":"publication/author-artifact-index.json",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_native/README.md":"native-history/latest-original-guide.md",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_native/native162-inputs.json":"native-history/configuration/current-inputs.json",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_native/native162_driver.py":"native-history/configuration/native-driver.py.original",
   "research/checkpoints/2fda-native-symbolic/checkpoint162_native/runtime_bootstrap.py":"native-history/configuration/runtime-bootstrap.py.original",
   ".github/scripts/publish-2fda-checkpoint162.py":"publication/controls/publish-checkpoint.py.original",
   ".github/workflows/2fda-checkpoint162-native.yml":"publication/controls/native-workflow.yml.original",
   ".github/workflows/research-2fda-checkpoint162-publication.yml":"publication/controls/publication-workflow.yml.original"
  };
  if(special[path]){const dest=special[path];return {canonical_path:ROOT+"/"+(isHead?dest:"publication/historical-versions/transition-"+String(last).padStart(2,"0")+"/"+dest.replaceAll("/","--")),classification:/\.original$/.test(dest)?"inert-original-control":"historical-metadata",rule:isHead?"Explicit original metadata/control role.":"Distinct earlier complete body retained with its exact chronological occurrence."};}
  const label=ll.slice().sort()[0];
  if(label){const [group,...role]=label.split("/"),f=family(group)||"author-evidence";const extension=path.endsWith(".lean.txt")?".lean.txt":path.endsWith(".log")?".log":path.endsWith(".js")?".js.original":".json";return {canonical_path:ROOT+"/"+f+"/author/"+slug(role.join("-")||"record")+"-"+sha.slice(0,12)+extension,classification:path.endsWith(".lean.txt")?"archived-mathematical-source":path.endsWith(".js")?"inert-original-reproduction":"historical-author-evidence",rule:"Complete original artifact labels select mathematical family and record role; all alternative labels remain in origin map."};}
  const p1="research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/",p2="research/checkpoints/2fda-native-symbolic/checkpoint162_native/";
  let relative=path.startsWith(p1)?path.slice(p1.length):path.startsWith(p2)?path.slice(p2.length):path;
  let m=relative.match(/^(?:native-originals\/)?(attempt\d+)\/(?:full-originals\/)?([^/]+)\/(.+)$/);
  if(m){const f=family(m[2]);if(f)return {canonical_path:ROOT+"/"+f+"/original-runs/"+m[1]+"/"+cleanRelative(inert(m[3])),classification:/\.lean\.txt$/.test(path)?"archived-native-audit-source":/\.(py|sh|js|yml|yaml)$/.test(path)?"inert-original-native-control":"original-native-evidence",rule:"Original named target and attempt retain complete source/log/audit/failure bytes."};}
  m=relative.match(/^(attempt\d+)\/(.+)$/);
  if(m){const base=m[2],stems=[...A.accepted.map(r=>r.key),...J.targets.map(r=>r.key)].sort((a,b)=>b.length-a.length);const target=stems.find(k=>base.startsWith(k+"-")||base.startsWith(k+"."));if(target){const f=family(target);if(f)return {canonical_path:ROOT+"/"+f+"/original-runs/"+m[1]+"/"+cleanRelative(inert(base.slice(target.length).replace(/^[.-]/,"")||"record")),classification:base.includes(".olean.")?"opaque-original-object-transport":"original-native-evidence",rule:"Longest exact target-key prefix selects mathematical native record family."};}
   return {canonical_path:ROOT+"/native-history/"+m[1]+"/"+cleanRelative(inert(base)),classification:/\.lean\.txt$/.test(path)?"archived-mathematical-source":/\.(py|sh|js|yml|yaml)$/.test(path)?"inert-original-native-control":"original-native-evidence",rule:"Unsplit shared native attempt metadata remains complete under historical attempt."};}
  if(relative.startsWith("native-originals/"))return {canonical_path:ROOT+"/native-history/"+cleanRelative(inert(relative.slice(17))),classification:"original-native-evidence",rule:"Shared complete original native metadata; no canonical-native credit."};
  if(relative.startsWith("accepted-objects/")){const name=relative.slice(17),key=name.split(".")[0],f=family(key)||"native-history/accepted-objects";return {canonical_path:ROOT+"/"+f+"/object-transports/"+cleanRelative(name),classification:"opaque-original-object-transport",rule:"Exact encoded object transport; no decoding or imported proof acceptance."};}
  if(relative.startsWith("sources/"))return {canonical_path:ROOT+"/source-snapshots/"+cleanRelative(relative.slice(8)),classification:"archived-mathematical-source",rule:"Complete historical source with original namespace; no active Lean path."};
  if(relative.startsWith("publisher-preparation/"))return {canonical_path:ROOT+"/publication/preparation/"+cleanRelative(inert(relative.slice(22))),classification:"historical-publication-preparation",rule:"Original publication preparation evidence retained literally."};
  if(relative.startsWith("publication-originals/"))return {canonical_path:ROOT+"/publication/original-gates/"+cleanRelative(inert(relative.slice(22))),classification:"historical-publication-gate",rule:"Original seven-gate publication evidence; no current canonical gate acceptance."};
  return {canonical_path:ROOT+"/publication/other-originals/"+cleanRelative(inert(relative)),classification:"historical-evidence",rule:"Complete original record retained under the same mathematical archive; exact source path is explicit."};
 }
 const rows=[],destinations=new Map();
 for(const v of V.nongenerated_bodies){
  const id=identities.get(v.git_blob);if(!id||id.bytes!==v.bytes)throw Error("Authenticated original identity absent "+v.git_blob);
  const headPaths=(headBy.get(v.mode+"\0"+v.git_blob)||[]).slice();
  const priority=p=>p.startsWith(".github/")?0:/\/(?:README\.md|MANIFEST\.json|native-acceptance\.json|original-artifacts\.json|native162-inputs\.json|native162_driver\.py|runtime_bootstrap\.py|author-artifacts\/INDEX\.json)$/.test(p)?1:p.includes("/sources/")?2:p.includes("/candidates/")?3:p.includes("/author-artifacts/")?5:4;
  headPaths.sort((a,b)=>priority(a)-priority(b)||a.localeCompare(b));
  const latest=v.path_versions.flatMap(x=>x.occurrences.map(o=>({...o,path:x.path}))).sort((a,b)=>b.transition-a.transition||a.path.localeCompare(b.path))[0];
  const path=headPaths[0]||latest.path,isHead=headPaths.length>0,last=latest.transition;
  const q=route(v,path,isHead,last);
  if(destinations.has(q.canonical_path)&&destinations.get(q.canonical_path)!==v.git_blob){const dot=q.canonical_path.lastIndexOf("."),slash=q.canonical_path.lastIndexOf("/");q.canonical_path=dot>slash?q.canonical_path.slice(0,dot)+"-variant-"+v.git_blob.slice(0,12)+q.canonical_path.slice(dot):q.canonical_path+"-variant-"+v.git_blob.slice(0,12);q.collision_qualification="Distinct complete bodies at one semantic record name retain separate content-derived suffixes.";}
  if(destinations.has(q.canonical_path))throw Error("Canonical collision "+q.canonical_path);destinations.set(q.canonical_path,v.git_blob);
  if(!q.canonical_path.startsWith(ROOT+"/")&&!reuse.has(v.git_blob))throw Error("Out-of-scope route");
  if(/\/(?:2fda|checkpoint162[^/]*|agent\d+)(?:\/|$)/i.test(q.canonical_path))throw Error("Owner-labelled route");
  if(/\.(?:py|sh|js|yml|yaml|lean)$/.test(q.canonical_path))throw Error("Executable original must be inert "+q.canonical_path);
  const origin=isHead?{commit:G.head_commit,tree:N.head_tree,path}:{commit:latest.commit,tree:latest.tree,path};
  rows.push({identity:id,mode:v.mode,canonical_path:q.canonical_path,selected_origin:origin,original_path_versions:v.path_versions,head_original_paths:headPaths,original_labels:labels.get(v.git_blob)||[],classification:q.classification,routing_rule:q.rule,...(q.module?{module:q.module,original_scope:q.original_scope}:{}),reuse:reuse.has(v.git_blob),unchanged_complete_bytes:true,body_custody:reuse.has(v.git_blob)?{kind:"accepted-Main33-reuse",source:load("Main34:Main33-SOURCE").identity}:{kind:"complete-current-body-part",part_index:state.records.find(r=>r.identity.git_blob===v.git_blob).part_index},analysis:analysis.get(v.git_blob)||null,...(q.collision_qualification?{collision_qualification:q.collision_qualification}:{})});
 }
 rows.sort((a,b)=>a.canonical_path.localeCompare(b.canonical_path));
 const mapping=new Map(rows.map(r=>[r.identity.git_blob,r]));
 const accepted=A.accepted.map(r=>({original:r,canonical_source:mapping.get(r.source.blob)?.canonical_path||null,canonical_result:mapping.get(r.original_result.blob)?.canonical_path||null,canonical_transport:mapping.get(r.exact_object_transport.blob)?.canonical_path||null}));
 if(accepted.some(r=>!r.canonical_source||!r.canonical_result||!r.canonical_transport))throw Error("Frozen acceptance mapping incomplete");
 const candidates=J.targets.map(r=>({key:r.key,module:r.module,source:r.source,canonical_source:mapping.get(r.source.blob)?.canonical_path||null,status:J.status}));
 if(candidates.some(r=>!r.canonical_source))throw Error("Current candidate mapping incomplete");
 const originalContexts=[...new Set(rows.filter(r=>!r.reuse).map(r=>r.selected_origin.commit))].sort();
 return {schema:"p196.Main34.mathematical-subject-routing.v1",subject_root:ROOT,base:{commit:"4b98d64a776f183dc4d5737efcc03f1ccb3879ac",tree:"3b6878010e113f8b23eadbc424a224c77b3b8995"},original_base:G.base_commit,original_head:G.head_commit,original_head_tree:N.head_tree,rows,frozen_original_acceptance:accepted,latest_original_candidates:candidates,generated_document_disposition:V.generated_document_versions.map(r=>({...r,disposition:"Original Git ancestry and complete typed version record retained; canonical generated documents are not overwritten. Final canonical regeneration remains separate.",payload_whole_read_here:false})),selected_physical_origin_contexts:originalContexts,counts:{literal_bodies:rows.length,new_literal_additions:rows.filter(r=>!r.reuse).length,exact_existing_reuses:rows.filter(r=>r.reuse).length,all_original_path_versions:V.counts.nongenerated_versions,current_original_nongenerated_paths:headRows.length,current_research_paths:810,source_contexts:originalContexts.length,maximum_canonical_path_bytes:Math.max(...rows.map(r=>H.utf8(r.canonical_path).length)),distinct_original_bytes:rows.reduce((s,r)=>s+r.identity.bytes,0)},qualifications:["Frozen original acceptance through007 is distinct from later008–010 native history and current source candidates.","All source statements, proof bytes, namespaces, failures and original status fields remain unchanged.","All3 original active .github files and historical executable snapshots are archived inert; current .github, lean and tools roots remain unchanged.","Full original path-context reconstruction follows the complete alias table; no complete runnable recursive environment or new native proof acceptance is claimed.","Final accounting/context/materialization fit, actual candidate and controls remain unbound."],actual_candidate:null,final_accounting:null,authority:null};
};