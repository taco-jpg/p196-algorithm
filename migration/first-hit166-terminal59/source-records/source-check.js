return async function verify(H,sourceRaw,readExternal,onProgress){
 const S=JSON.parse(sourceRaw),records=new Map(S.records.map(r=>[r.role,r])),checks=[],readLog=[],cached=new Map,seenReads=new Set,validatedIdentities=new Map;
 const ck=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);},sameId=(a,b)=>a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("unique-source-roles",records.size===S.records.length);
 const partRoles=new Set(S.multipart_groups.flatMap(g=>g.fragments.map(f=>f.role)));
 async function acquire(role){
  const r=records.get(role);if(!r)throw Error("missing SOURCE role/"+role);
  if(cached.has(role))return cached.get(role);
  const work=(async()=>{
   let raw;
   if(r.storage==="inline")raw=r.inline_utf8;
   else if(r.storage==="derived-concat"){const g=S.multipart_groups.find(g=>g.role===role);ck("complete-multipart-manifest/"+role,!!g);const parts=[];let offset=0;for(let i=0;i<g.fragments.length;i++){const f=g.fragments[i],p=await acquire(f.role);ck("ordered-complete-part/"+role+"/"+i,f.index===i&&f.utf16_offset===offset&&p.length===f.utf16_length);offset+=p.length;parts.push(p);}raw=parts.join("");}
   else{ck("external-whole-storage/"+role,r.storage==="external-whole");raw=await readExternal(r);}
   ck("complete-role/"+role,typeof raw==="string");const id=H.pin(raw);ck("identity/"+role,sameId(id,r.identity));validatedIdentities.set(role,id);
   if(!seenReads.has(role)){seenReads.add(role);readLog.push({role,storage:r.storage,identity:id});}
   return raw;
  })();
  if(!role.startsWith("original/")||partRoles.has(role))cached.set(role,work);
  return work;
 }
 for(const r of S.records.filter(r=>r.storage==="inline"))await acquire(r.role);
 const T=new Function(await acquire("git-tree.js"))();
 const originalCheck=new Function(await acquire("original-delta-check.js"))();
 const raw={};for(const role of S.core_input_roles)raw[role]=await acquire(role);
 const D=JSON.parse(raw["original-delta"]),M=JSON.parse(raw.manifest),O=JSON.parse(raw.operations),B=JSON.parse(raw["body-index"]),C=JSON.parse(raw["routing-config.json"]),F=JSON.parse(raw["base-frontier"]),G=JSON.parse(raw["generated-index"]),L=JSON.parse(raw["language-plan"]),N=JSON.parse(raw["native-boundary"]),Corr=JSON.parse(raw.correspondence);
 ck("fixed-original-interval",D.before.commit==="9040bbe3926c830e75d3307cfe91745355eb9f17"&&D.after.commit==="4bd03b54073c845ccef516bed599f01c7ae26339");
 ck("complete-original-operation-counts",D.counts.A===3549&&D.counts.M===8&&D.counts.D===0&&D.typed_leaf_delta.length===3557);
 const OV=originalCheck(H,T,raw["original-delta"],raw["original-before-commit"],raw["original-after-commit"]);
 ck("original-proof-reproduced",sameId(H.pin(JSON.stringify(OV,null,2)+"\n"),S.expected_outputs.original_delta_check));
 const treeBuild=new Function(await acquire("tree-builder.js"))(),TV=treeBuild(H,T,F,O);
 ck("complete-forward-inverse-reproduced",sameId(H.pin(JSON.stringify(TV,null,2)+"\n"),S.expected_outputs.forward_inverse));
 const actualCheck=new Function(await acquire("actual-check.js"))(),AV=actualCheck(H,T,raw.actual,raw.operations,raw.manifest,raw["tree-result"]);
 ck("complete-actual-reproduced",sameId(H.pin(JSON.stringify(AV,null,2)+"\n"),S.expected_outputs.actual_check));
 ck("fixed-physical-candidate",AV.candidate==="13d9c5f9a1c35d4684abc57eded95b3cc8a08e2d"&&AV.candidate_tree==="afb8316afd86537ed445f132bcdef01985f66a91");
 const route=new Function(await acquire("router.js"))(),mm=new Map(M.rows.map(r=>[r.original_path,r])),body=new Map(B.rows.map(r=>[r.identity.git_blob,r])),op=new Map(O.map(o=>[o.path,o]));
 ck("complete-manifest-originals",mm.size===3557&&M.rows.length===3557);
 const tuple=e=>[e.mode,e.type,e.sha,e.size],byOriginalBlob=new Map;
 for(const d of D.typed_leaf_delta){
  const m=mm.get(d.path);ck("original-tuple/"+d.path,!!m&&m.original_change===d.kind&&eq(tuple(m.entry),tuple(d.after)));
  const routed=route(d,C);ck("mathematical-route/"+d.path,m.logical_subject_path===routed.canonical_path&&m.status_policy===routed.status_policy);
  ck("declared-status-policy/"+d.path,typeof M.status_policies[m.status_policy]==="string"&&M.status_policies[m.status_policy]===C.policies[m.status_policy]);
  (byOriginalBlob.get(d.after.sha)||byOriginalBlob.set(d.after.sha,[]).get(d.after.sha)).push(m);
  if(m.canonical_disposition==="add_exact_content"){ck("added-original-operation/"+d.path,eq(tuple(op.get(m.canonical_path)?.after||{}),tuple(m.entry)));ck("whole-new-original/"+d.path,body.has(d.after.sha));}
  if(!d.path.includes("/494839-native59/input-custody/"))ck("whole-nonopaque-original/"+d.path,body.has(d.after.sha));
 }
 const modified=D.typed_leaf_delta.filter(d=>d.kind==="M");ck("exact-eight-modified-predecessors",M.predecessor_aliases.length===8);
 for(const d of modified){const p=M.predecessor_aliases.find(p=>p.original_path===d.path);ck("exact-before-tuple/"+d.path,!!p&&eq(tuple(p.entry),tuple(d.before)));ck("complete-before-body/"+d.path,sameId(body.get(d.before.sha)?.identity,p.complete_body_identity));}
 ck("all-correspondence-rows",Corr.rows.length===M.rows.length&&eq(Corr.rows,M.rows.map(r=>[r.original_path,r.canonical_path,r.entry.sha,r.entry.mode,r.entry.size,r.canonical_disposition]))&&eq(Corr.modified_predecessors,M.predecessor_aliases));
 ck("body-index-authentication",sameId(H.pin(raw["body-index"]),M.complete_body_index)&&B.count===1051&&B.rows.length===1051&&body.size===1051);
 const statusKeep=new Set(S.status_subjects.map(s=>s.git_blob)),statusRaw=new Map,docFindings=[],docBodyIds=new Set,mathBodyIds=new Set;
 const cjk=/[\u3007\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff\u{20000}-\u{2ffff}\u{30000}-\u{323af}]/u;
 const doc=p=>!p.endsWith(".lean.txt")&&/\.(?:md|markdown|mdx|rst|adoc|asciidoc|tex|html|htm|txt)$/i.test(p);
 const originalRecords=B.rows.map(b=>({b,r:records.get("original/"+b.identity.git_blob)})).sort((a,b)=>a.r.role.localeCompare(b.r.role));
 let authenticatedBytes=0;
 for(let start=0;start<originalRecords.length;start+=4){
  const batch=originalRecords.slice(start,start+4),loaded=await Promise.all(batch.map(async({b,r})=>{ck("body-role/"+b.identity.git_blob,!!r&&sameId(r.identity,b.identity));return{b,raw:await acquire(r.role)};}));
  for(const {b,raw:content}of loaded){
   authenticatedBytes+=b.identity.bytes;ck("whole-body-index/"+b.identity.git_blob,sameId(validatedIdentities.get("original/"+b.identity.git_blob),b.identity));
   if(statusKeep.has(b.identity.git_blob))statusRaw.set(b.identity.git_blob,content);
   for(const m of byOriginalBlob.get(b.identity.git_blob)||[]){if(m.complete_body_identity)ck("manifest-whole-body/"+m.original_path,sameId(m.complete_body_identity,b.identity));
    if(m.canonical_disposition==="add_exact_content"&&doc(m.canonical_path)){docBodyIds.add(b.identity.git_blob);if(cjk.test(content))docFindings.push({path:m.canonical_path,sha256:b.identity.sha256});}
    if(/\.lean(?:\.txt)?$/.test(m.original_path))mathBodyIds.add(b.identity.git_blob);
   }
  }
  if(onProgress&&(start%80===0||start+4>=originalRecords.length))await onProgress({phase:"complete-original-bodies",done:Math.min(start+4,originalRecords.length),total:originalRecords.length});
 }
 ck("all-index-bytes",authenticatedBytes===B.bytes);
 const em=new Map(G.map(g=>[g.path,g]));ck("nine-generated-support-files",G.length===9&&em.size===9);
 for(const g of G){const content=await acquire(g.source_role);ck("complete-support-body/"+g.path,sameId(H.pin(content),g.identity));const o=op.get(g.path);ck("support-operation/"+g.path,o?.status==="A"&&o.after.sha===g.identity.git_blob&&o.after.size===g.identity.bytes);if(doc(g.path))ck("English-maintained-document/"+g.path,!cjk.test(content));}
 ck("exact-original-and-support-operation-closure",O.length===1133&&O.filter(o=>o.origin==="frozen_original").length===1124&&G.every(g=>op.has(g.path)));
 const before=raw["language-before"],after=raw["language-after"],a=JSON.parse(after),b=JSON.parse(before),at=L.append.utf16_offset,insert=L.append.inserted_utf8;
 ck("one-language-finding",docFindings.length===1&&L.exception_additions.length===1&&eq(docFindings[0],{path:L.exception_additions[0].path,sha256:L.exception_additions[0].sha256}));
 ck("exact-language-bodies",sameId(H.pin(before),L.before)&&sameId(H.pin(after),L.after));ck("exact-language-forward",after===before.slice(0,at)+insert+before.slice(at));ck("exact-language-inverse",after.slice(0,at)+after.slice(at+insert.length)===before);
 ck("all-223-prior-language-rows",b.exceptions.length===223&&a.exceptions.length===224&&eq(a.exceptions.slice(0,223),b.exceptions)&&eq(a.embedded_evidence,b.embedded_evidence)&&eq(a.exceptions[223],L.exception_additions[0]));
 const E=L.english_readings[0],sourcePart=await acquire("original/"+E.source.git_blob),english=raw["english-companion"];
 ck("complete-English-reading",english===E.header_utf8+sourcePart.replaceAll(E.translation.original,E.translation.english)+E.footer_utf8&&sameId(H.pin(english),E.complete_reading)&&!cjk.test(english));
 ck("separate-metadata-owner",!op.has(L.active_path)&&M.counts.actual_M===0&&M.language_gate.active_file_changes_in_this_candidate===0);
 for(const s of S.status_subjects){const text=statusRaw.get(s.git_blob);ck("complete-status-input/"+s.role,typeof text==="string");const j=JSON.parse(text);
  if(s.kind==="component"){ck("qualified-original-admission/"+s.role,j.status==="ADMITTED_COMPILE_DEFAULT_SAME_OBJECT_REPLAY_FULL_LITERAL_AUDIT"&&j.canonical_pool_admission===false&&j.all_repository_ci_passed===false&&j.conjecture_status==="UNRESOLVED"&&j.source.git_blob_sha1===s.source_blob);ck("original-three-stages/"+s.role,eq(j.native.three_stages.map(x=>x.kind),["compile","default_replay","full_literal_audit"])&&eq(j.allowed_axioms,["propext","Classical.choice","Quot.sound"]));}
  else if(s.kind==="native59"){ck("unactivated-frozen74",j.native59.source_count===74&&j.native59.ordered_audits===414&&j.native59.source_entry_count===0&&j.native59.activation_created===false&&j.native59.status==="UNACTIVATED_FROZEN_INPUTS_REQUIRE_FRESH_PREPARATION_CHILD");}
  else if(s.kind==="stock3"){ck("retained-measured-stock3-failure",j.status==="REJECTED_MEASURED_OUT_OF_MEMORY"&&j.accepted===false&&j.object===null&&j.actual_exit===1&&j.ordered_axiom_reports.length===0);}
  else if(s.kind==="pending")ck("retained-source-pending/"+s.role,j.status===s.expected_status&&j.conjecture==="OPEN");
 }
 const cohort=D.typed_leaf_delta.filter(d=>d.path.startsWith("research/checkpoints/494839-native59-sources/"));
 ck("physical-74-source-cohort",cohort.length===74&&cohort.reduce((n,d)=>n+d.after.size,0)===852974);
 ck("ten-inert-workflows",N.frozen_workflows.length===10&&N.frozen_workflows.every(w=>mm.get(w.original_path)?.canonical_path===w.canonical_path&&!w.canonical_path.startsWith(".github/")));
 ck("native-roots-unchanged",N.protected_root_entries.length===11&&eq(N.protected_root_entries,M.unchanged_roots)&&N.current_native_execution===null&&N.current_python_execution===null);
 const md=raw.readme;ck("single-authoritative-mathematical-backlog",md.includes("authoritative inventory of remaining mathematical obligations")&&md.includes("OPEN_PROBLEMS.md")&&md.includes("generated document/formalization coverage"));
 const actual=JSON.parse(raw.actual),providerMap=new Map(actual.providers.map(p=>[p.sha,p.raw_provider_utf8?JSON.parse(p.raw_provider_utf8).tree:p.complete_immediate_entries]));
 function exists(path){let sha=actual.candidate.tree;for(const [i,part]of path.split("/").entries()){const es=providerMap.get(sha);if(!es)throw Error("link missing complete provider/"+path);const e=es.find(e=>e.path===part);if(!e)return false;if(i===path.split("/").length-1)return true;sha=e.sha;}return false;}
 const mdPath=G.find(g=>g.source_role==="readme").path,base=mdPath.split("/").slice(0,-1);
 for(const match of md.matchAll(/\]\(([^)]+)\)/g)){const url=match[1];if(/^[a-z]+:/i.test(url)||url.startsWith("#"))continue;const out=base.slice();for(const seg of url.split("#")[0].split("/")){if(seg==="..")out.pop();else if(seg&&seg!==".")out.push(seg);}ck("current-document-link/"+url,exists(out.join("/")));}
 for(const r of S.records)ck("complete-record-consumption/"+r.role,seenReads.has(r.role));
 readLog.sort((a,b)=>a.role.localeCompare(b.role));
 return {schema:"p196.fixed-post9040-source-reproduction.v1",status:"PASS",source:H.pin(sourceRaw),candidate:S.addition_candidate,counts:{source_conditions:checks.length,original_delta_conditions:OV.conditions||OV.counts?.conditions,tree_conditions:TV.counts.conditions,actual_conditions:AV.counts.conditions,records:S.records.length,original_complete_bodies:B.count,original_authenticated_bytes:authenticatedBytes,original_math_bodies:mathBodyIds.size,new_document_bodies:docBodyIds.size,language_findings:docFindings.length},reproduced_outputs:{original_delta:S.expected_outputs.original_delta_check,forward_inverse:S.expected_outputs.forward_inverse,actual:S.expected_outputs.actual_check},read_log:readLog,checks,qualification:"Exact SOURCE, original bodies, physical construction and actual-tree preservation reproduced. Historical source/component statuses remain scoped to their original identities. This result grants no native execution, current Python credit, Root adoption, or metadata-composition completion.",root_adoption:null,current_native:null,current_python:null};
};