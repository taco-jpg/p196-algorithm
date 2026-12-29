return function buildRouting(H,G,prior,sourceInfo,analysis,A,J,existing){
 const ROOT=prior.subject_root,priorBy=new Map(prior.rows.map(x=>[x.identity.git_blob,x])),headBy=new Map(),commitTree=new Map(G.commits.map(x=>{const d=JSON.parse(x.complete_provider_utf8);return[d.sha,d.tree.sha]}));
 for(const op of G.net.operations){if(op.path.startsWith("docs/"))continue;const k=op.after.sha;if(!headBy.has(k))headBy.set(k,[]);headBy.get(k).push(op.path);}
 const slug=x=>String(x).replace(/([a-z0-9])([A-Z])/g,"$1-$2").replace(/[_ ]+/g,"-").replace(/[^A-Za-z0-9.-]/g,"-").replace(/-+/g,"-").replace(/^[-.]+|[-.]+$/g,"").toLowerCase().replace(/checkpoint162/g,"checkpoint").replace(/native162/g,"native").replace(/2fda/g,"research").replace(/agent-?\d+/g,"author");
 const clean=x=>x.split("/").map(slug).join("/"),inert=x=>/\.(py|sh|js|yml|yaml)$/.test(x)?x+".original":x,keyModule=new Map();
 for(const v of Object.values(sourceInfo)){if(v.key&&v.module){if(keyModule.has(v.key)&&keyModule.get(v.key)!==v.module)throw Error("ambiguous target module");keyModule.set(v.key,v.module);}}
 function family(key="",module=""){
  if(!module&&key)module=keyModule.get(key)||"";
  if(module.includes("Actual196BandOccurrence."))return"finite-occurrences/"+slug(module.split("Actual196BandOccurrence.")[1]);
  if(module.includes("Actual196TwoFourteenPZeroAOne"))return"p-zero/"+slug(module.split("Actual196TwoFourteenPZeroAOne")[1]);
  if(module.includes("Actual196TwoFourteenOuterOneZeroFiveFamily"))return"one-zero/"+slug(module.split("Actual196TwoFourteenOuterOneZeroFiveFamily")[1]);
  if(module.includes("Actual196TwoFourteenOuterOneZero"))return"one-zero/"+slug(module.split("Actual196TwoFourteenOuterOneZero")[1]);
  if(module.includes("Actual196FourteenEZeroOriginal"))return"orbit-bands/original-e-zero-"+slug(module.split("Actual196FourteenEZeroOriginal")[1]);
  if(module.includes("Actual196FourteenEZeroTerminal"))return"orbit-bands/terminal-e-zero-"+slug(module.split("Actual196FourteenEZeroTerminal")[1]);
  if(module.includes("Actual196FourteenEOneOriginal"))return"orbit-bands/original-e-one-"+slug(module.split("Actual196FourteenEOneOriginal")[1]);
  if(module.includes("Actual196FourteenEFamily"))return"orbit-bands/fourteen-e-family";
  if(module.includes("Actual196Band"))return"orbit-bands/"+slug(module.split("Actual196Band")[1]);
  if(module.includes("Actual196OneGrowthFirstHitEighteenNine"))return"first-hit/eighteen-nine-ancestry";
  if(module.includes("Actual196SixteenTenSevenObstruction"))return"shared-carry-compatibility/sixteen-ten-seven";
  if(module.includes("Actual196EightZero"))return"shared-carry-compatibility/eight-zero";
  const k=key.toLowerCase();
  if(k==="cap-original-bone-ezero-bridge")return"p-zero/original-b-one-e-zero-bridge";
  if(k.startsWith("occurrence-"))return"finite-occurrences/"+slug(k.slice(11));
  if(k.startsWith("construction-"))return"one-zero/"+slug(k.slice(13));
  if(k.startsWith("shared-"))return"shared-carry-compatibility/"+slug(k.slice(7));
  if(k.startsWith("orbit-band-"))return"orbit-bands/"+slug(k.slice(11));
  if(k.startsWith("orbit-"))return"orbit-bands/"+slug(k.slice(6));
  if(k.startsWith("cap-band-"))return"p-zero/band-"+slug(k.slice(9));
  if(k.startsWith("cap-"))return"p-zero/"+slug(k.slice(4));
  if(k.startsWith("band-"))return"orbit-bands/"+slug(k.slice(5));return null;
 }
 function inferredFamily(v){
  const info=sourceInfo[v.identity.git_blob],a=analysis[v.identity.git_blob]||{},top=a.top||{},module=info?.module||top.module||a.imports?.[0]||"";let f=family(info?.key||"",module);if(f)return f;
  const schema=(top.schema||"").toLowerCase(),t=(top.title||top.mathematical_scope||top.scope||"").toLowerCase();
  if(schema.includes("direct-bzero"))return"orbit-bands/original-b-zero-exclusion";
  if(schema.includes("ezerooriginal")||schema.includes("ezero-original"))return"orbit-bands/original-e-zero-fifths";
  if(schema.includes("ezeroterminal")||schema.includes("terminal-fifths"))return"orbit-bands/terminal-e-zero-fifths";
  if(schema.includes("ezerofifths"))return"orbit-bands/original-e-zero-fifths";
  if(schema.includes("original-r0")||schema.includes("original-b1-r0")||schema.includes("original-exclusion"))return"orbit-bands/original-e-zero-exclusion";
  if(schema.includes("original-b1-r1"))return"orbit-bands/original-e-one-fifths";
  if(schema.includes("b1-e-bridge")||schema.includes("b1_e_bridge")||schema.includes("bone-ezero"))return"p-zero/original-b-one-e-zero-bridge";
  if(schema.includes("r6.minimal"))return"shared-carry-compatibility/sixteen-ten-seven";
  if(schema.includes("ten-nine-eleven"))return"one-zero/ten-nine-eleven";
  if(schema.includes("five-family-four-four-ten"))return"one-zero/four-four-ten";
  if(schema.includes("new-same-history")&&t.includes("ninetenone"))return"one-zero/nine-ten-one";
  if(schema.includes("ten-zero-two"))return"one-zero/ten-zero-two";
  if(schema.includes("native013"))return"native-history/source-repairs/attempt013";
  if(v.identity.git_blob==="57ee77d2dbc4418fce6e998f874f7207660df9bf")return"native-history/exact-commit-deduplication";return null;
 }
 const specials={
 "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/MANIFEST.json":"publication/through-015/manifest.json",
 "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/README.md":"publication/through-015/original-guide.md",
 "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/native-acceptance.json":"publication/through-015/acceptance.json",
 "research/checkpoints/2fda-native-symbolic/checkpoint162_continuation/original-artifacts.json":"publication/through-015/original-artifacts.json",
 "research/checkpoints/2fda-native-symbolic/checkpoint162_native/native162-inputs.json":"native-history/configuration/attempt017-inputs.json",
 "research/checkpoints/2fda-native-symbolic/checkpoint162_native/native162_dedup.py":"native-history/configuration/exact-commit-dedup.py.original",
 ".github/scripts/publish-2fda-checkpoint162.py":"publication/continuation-controls/publish-checkpoint.py.original",
 ".github/workflows/2fda-checkpoint162-native.yml":"publication/continuation-controls/native-workflow.yml.original",
 ".github/workflows/research-2fda-checkpoint162-publication.yml":"publication/continuation-controls/publication-workflow.yml.original"};
 function latest(v){return v.roles.flatMap(r=>r.commits.map(c=>({path:r.path,commit:c,ordinal:G.chronological.findIndex(s=>s.after_commit===c)}))).sort((a,b)=>b.ordinal-a.ordinal||a.path.localeCompare(b.path))[0];}
 function choose(v){
  const old=priorBy.get(v.identity.git_blob);if(v.custody.kind==="accepted-Main34-complete-body-reuse"){if(!old)throw Error("prior canonical identity missing");return{canonical_path:old.canonical_path,classification:"exact-existing-Main34-reuse",rule:"Exact accepted Main34 body and canonical typed path retained."};}
  const heads=(headBy.get(v.identity.git_blob)||[]).slice(),rank=p=>p.startsWith(".github/")?0:specials[p]?1:/\/(?:sources|accepted-sources|candidates)\//.test(p)?2:p.includes("/author-artifacts/")?5:3;
  heads.sort((a,b)=>rank(a)-rank(b)||a.localeCompare(b));const last=latest(v),path=heads[0]||last.path,atHead=heads.length>0,info=sourceInfo[v.identity.git_blob],an=analysis[v.identity.git_blob]||{};let q;
  if(path.includes("/global-incoming/"))q={rel:"first-hit/global-incoming/"+clean(inert(path.split("/global-incoming/")[1])),classification:"source-only-global-composition-history",rule:"Original first-hit global composition remains source-only; complete provider capsule retained."};
  else if(info&&v.roles.some(r=>/\.lean(?:\.txt)?$/.test(r.path))){const f=family(info.key||"",info.module)||"source-snapshots/"+slug(info.module.replace(/^P196\./,""));q={rel:f+"/source-"+v.identity.git_blob.slice(0,12)+".lean.txt",classification:"archived-mathematical-source",rule:"Complete exact original source identity; module and target key select mathematical family.",module:info.module};}
  else if(specials[path])q={rel:atHead?specials[path]:"publication/continuation-versions/transition-"+String(last.ordinal+1).padStart(2,"0")+"/"+specials[path].replaceAll("/","--"),classification:/\.original$/.test(specials[path])?"inert-original-control":"historical-publication-or-native-metadata",rule:atHead?"Exact selected original metadata/control role, separate from the frozen through007 record.":"Distinct earlier original control/metadata version retained whole."};
  else{
   const relative=path.replace(/^research\/checkpoints\/2fda-native-symbolic\/checkpoint162_(?:native|continuation)\//,""),topic=inferredFamily(v);
   if(/^(?:author-artifacts\/|attempt\d+\/author-intakes\/)/.test(relative)){const f=topic||"native-history/source-intakes",schema=an.top?.schema?slug(an.top.schema):/\.lean\.txt$/.test(path)?"type-and-axiom-audit":"source-record";q={rel:f+"/author/"+schema+"-"+v.identity.git_blob.slice(0,12)+(/\.lean\.txt$/.test(path)?".lean.txt":".json"),classification:/\.lean\.txt$/.test(path)?"archived-type-and-axiom-audit":"historical-author-source-record",rule:"Exact complete original module/schema/intake scope selects the subject; all original labels and statuses remain unchanged."};}
   else if(relative.startsWith("global-incoming/"))q={rel:"first-hit/global-incoming/"+clean(inert(relative.slice(16))),classification:"source-only-global-composition-history",rule:"Original first-hit global composition remains source-only; complete provider capsule retained."};
   else if(relative.startsWith("history/"))q={rel:"publication/acceptance-history/"+clean(inert(relative.slice(8))),classification:"historical-acceptance-and-publication-version",rule:"Original historical acceptance/readme/receipt version preserved separately."};
   else if(/^publication\d+\//.test(relative)||relative.startsWith("publication-success"))q={rel:"publication/"+clean(inert(relative)),classification:"original-publication-evidence",rule:"Exact original publication outcome and link-repair history; no current gate credit."};
   else if(relative.startsWith("unexpected-duplicate"))q={rel:"native-history/"+clean(inert(relative)),classification:"zero-credit-duplicate-execution-evidence",rule:"The original incident and changed original members remain explicit with zero new mathematical credit."};
   else{
    const m=relative.match(/^(attempt\d+)\/(?:full-originals\/)?([^/]+)\/(.+)$/),m2=relative.match(/^(attempt\d+)\/(?:accepted-sources|accepted-results|accepted-objects)\/(.+)$/);
    if(m2){const name=m2[2],key=name.replace(/\.olean\.gz\.b64\.txt$|\.lean\.txt$|\.json$/,""),f=family(key);if(f)q={rel:f+"/original-runs/"+m2[1]+"/"+clean(name),classification:name.includes(".olean.")?"opaque-original-object-transport":"original-native-source-or-result",rule:"Original exact accepted-target key and attempt preserve source/result/encoded object without new acceptance."};}
    if(!q&&m&&family(m[2]))q={rel:family(m[2])+"/original-runs/"+m[1]+"/"+clean(inert(m[3])),classification:m[3].includes(".olean.")?"opaque-original-object-transport":/\.lean\.txt$/.test(path)?"archived-native-source-or-audit":"original-native-evidence",rule:"Exact original target and attempt connect complete source, logs, audits, errors and results."};
    if(!q){const m3=relative.match(/^(attempt\d+)\/(.+)$/);if(m3)q={rel:"native-history/"+m3[1]+"/"+clean(inert(m3[2])),classification:/\.lean\.txt$/.test(path)?"archived-candidate-source":m3[2].includes(".olean.")?"opaque-original-object-transport":/\.(py|sh|js|yml|yaml)$/.test(path)?"inert-native-control":"shared-original-attempt-evidence",rule:"Shared original attempt configuration/failure/guard record stays whole; target-specific records route separately when an exact key exists."};else if(topic)q={rel:topic+"/author/"+clean(inert(relative)),classification:"original-subject-intake",rule:"Complete original schema/module selects mathematical scope."};else q={rel:"native-history/continuation-status/"+clean(inert(relative)),classification:"original-continuation-status",rule:"Shared original status snapshot retained as historical, not a canonical acceptance or backlog."};}
   }
  }
  return{canonical_path:ROOT+"/"+q.rel,classification:q.classification,rule:q.rule,...(q.module?{module:q.module}:{}),selected_origin:{commit:atHead?G.scope.original_head:last.commit,tree:atHead?G.scope.original_head_tree:commitTree.get(last.commit),path},head_original_paths:heads};
 }
 const used=new Map(existing.map(x=>[x.path,x])),rows=[];
 for(const v of G.body_custody.slice().sort((a,b)=>a.identity.git_blob.localeCompare(b.identity.git_blob))){
  const q=choose(v),reuse=v.custody.kind==="accepted-Main34-complete-body-reuse";
  if(reuse){const found=used.get(q.canonical_path);if(!found||found.sha!==v.identity.git_blob||found.mode!==v.mode||found.bytes!==v.identity.bytes)throw Error("typed reuse "+q.canonical_path);}
  else{if(used.has(q.canonical_path)){q.canonical_path=q.canonical_path.replace(/(\.[^/.]+)?$/,(_,s)=>"-variant-"+v.identity.git_blob.slice(0,12)+(s||""));q.variant_qualification="A distinct preserved body occupies the unsuffixed path; this exact continuation has its own identity suffix.";}if(used.has(q.canonical_path))throw Error("route collision");used.set(q.canonical_path,{sha:v.identity.git_blob,bytes:v.identity.bytes,mode:v.mode});}
  if(!reuse&&!q.canonical_path.startsWith(ROOT+"/")||/\/(?:2fda|checkpoint162[^/]*|agent\d+)(?:\/|$)/i.test(q.canonical_path)||/\.(?:py|sh|js|yml|yaml|lean)$/.test(q.canonical_path))throw Error("inert subject scope");
  const head=(headBy.get(v.identity.git_blob)||[])[0],last=latest(v),origin=q.selected_origin||(head?{commit:G.scope.original_head,tree:G.scope.original_head_tree,path:head}:{commit:last.commit,tree:commitTree.get(last.commit),path:last.path});
  rows.push({identity:v.identity,mode:v.mode,canonical_path:q.canonical_path,selected_origin:origin,original_path_versions:v.roles,classification:q.classification,routing_rule:q.rule,reuse,unchanged_complete_bytes:true,body_custody:v.custody,head_original_paths:q.head_original_paths||(headBy.get(v.identity.git_blob)||[]),...(q.module?{module:q.module}:{}),...(q.variant_qualification?{variant_qualification:q.variant_qualification}:{})});
 }
 rows.sort((a,b)=>a.canonical_path.localeCompare(b.canonical_path));const combined=new Map(prior.rows.map(x=>[x.identity.git_blob,x]));for(const r of rows)combined.set(r.identity.git_blob,r);
 const lookup=p=>combined.get(p?.blob||p?.git_blob)?.canonical_path||null;
 const accepted=A.accepted.map(r=>({key:r.key,module:r.module,attempt:r.attempt,status:r.status,exports:r.public_export_count,historical_cache_recovery:r.historical_cache_recovery===true,canonical_source:lookup(r.source),canonical_result:lookup(r.original_result),canonical_object_transport:lookup(r.exact_object_transport),original_source:r.source,original_result:r.original_result,original_object_transport:r.exact_object_transport}));
 const candidates=J.targets.map(r=>({key:r.key,module:r.module,source:r.source,canonical_source:lookup(r.source),status:J.status,new_mathematical_endpoint_count:r.new_mathematical_endpoint_count??null}));
 if(accepted.some(r=>!r.canonical_source||!r.canonical_result||!r.canonical_object_transport)||candidates.some(r=>!r.canonical_source))throw Error("complete original semantic join missing");
 return{schema:"p196.Main35.mathematical-subject-continuation-routing.v2",subject_root:ROOT,base:{commit:G.scope.canonical_base,tree:G.scope.canonical_tree},original_base:G.scope.original_base,original_head:G.scope.original_head,original_head_tree:G.scope.original_head_tree,rows,original_acceptance_through015:accepted,latest_original_candidates:candidates,prior_frozen_acceptance_boundary:"Main34 frozen through007 table and later008–010 historical scope remain unchanged.",original_count_conflict:{commit_message:{checked_pairs:63,newly_checked_exports:313},complete_manifest_and_acceptance:{accepted_pairs:A.accepted_pair_count,accepted_exports:A.accepted_export_count,newly_checked_modules:A.newly_checked_modules,newly_checked_export_entries:A.newly_checked_export_entries},resolution:"No source correction or new native acceptance; preserve both original assertions and disclose the conflict."},generated_document_disposition:G.generated_document_versions,selected_physical_origin_contexts:[...new Set(rows.filter(r=>!r.reuse).map(r=>r.selected_origin.commit))].sort(),counts:{literal_unique_bodies:rows.length,new_literal_additions:rows.filter(r=>!r.reuse).length,exact_existing_reuses:rows.filter(r=>r.reuse).length,unique_original_bytes:rows.reduce((a,r)=>a+r.identity.bytes,0),new_literal_bytes:rows.filter(r=>!r.reuse).reduce((a,r)=>a+r.identity.bytes,0),all_nongenerated_path_versions:G.original_versions.filter(r=>!r.path.startsWith("docs/")).length},qualification:["All original statements, proof bytes, imports, namespaces, results, logs and statuses remain literal.","Original through015 claims are historical; pending017 and failed014/016 variants remain separate.","No active Lean/tools/registry/workflow is changed; original executables are archived inert.","Exact source context/path aliases remain reconstructable, without a recursively runnable-environment claim.","Historical generated docs remain in original Git ancestry; final current regeneration is separate."],actual_candidate:null,Root_adoption:null,final_accounting:null,authority:null,native_acceptance:null};
};