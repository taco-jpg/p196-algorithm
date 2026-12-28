return function(I,H,U,body){
 const checks=[],ck=(name,pass,detail=null)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Object.assign(new Error(name),{checks});};
 const norm=e=>e?{mode:e.mode,type:e.type,sha:e.sha??e.git_blob,size:e.size??e.bytes??null}:null;
 const pathNorm=e=>e?{path:e.path,...norm(e)}:null;
 const sorted=x=>x.slice().sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 const raw=new Map();
 for(const r of I.history.complete_raw_tree_providers){const d=JSON.parse(r.complete_provider_json);ck("raw/"+r.sha+"/provider",d.sha===r.sha&&d.truncated===false);ck("raw/"+r.sha+"/body",U.eq(H.pin(r.complete_provider_json),r.provider_identity));ck("raw/"+r.sha+"/Git",U.treeHash(d.tree)===r.sha);raw.set(r.sha,d.tree);}
 const commits=I.history.complete_commit_providers.slice().reverse().map(r=>{ck("commit-provider/"+r.sha,U.eq(H.pin(r.complete_provider_json),r.provider_identity));const d=JSON.parse(r.complete_provider_json);ck("commit/"+r.sha,d.sha===r.sha&&d.parents.length===1);return d;});
 ck("history/exact-six",commits.length===6);
 let pc=I.history.fixed_original_base.commit,pt=I.history.fixed_original_base.tree;
 for(const d of commits){ck("history/"+d.sha+"/sole-parent",d.parents[0].sha===pc);pc=d.sha;pt=d.tree.sha;}
 ck("history/fixed-tip",pc===I.history.fixed_original_tip.commit&&pt===I.history.fixed_original_tip.tree);
 const sparseStart=new Map(),sparse=new Map();
 for(const s of I.history.stages){
  const ps=new Map(s.complete_node_pairs.map(p=>[p.path,p])),diffs=[],boundaries=[];
  ck(s.id+"/root",ps.get("").before_sha===s.before_tree&&ps.get("").after_sha===s.after_tree);
  for(const p of s.complete_node_pairs){
   for(const side of ["before","after"]){const sha=p[side+"_sha"],es=p[side+"_entries"];ck(s.id+"/"+p.path+"/"+side+"/whole",sha===null?es.length===0:raw.has(sha)&&U.eq(sorted(es.map(pathNorm)),sorted(raw.get(sha).map(pathNorm))));ck(s.id+"/"+p.path+"/"+side+"/Git",sha===null?es.length===0:U.treeHash(es)===sha);}
   const b=new Map(p.before_entries.map(e=>[e.path,e])),a=new Map(p.after_entries.map(e=>[e.path,e]));
   for(const n of new Set([...b.keys(),...a.keys()])){const be=b.get(n),ae=a.get(n),path=p.path?p.path+"/"+n:n;if(U.eq(norm(be),norm(ae))){boundaries.push({path,entry:norm(ae)});continue;}if(be?.type==="tree"||ae?.type==="tree"){const ch=ps.get(path);ck(s.id+"/"+path+"/child",!!ch&&(be?.sha??null)===ch.before_sha&&(ae?.sha??null)===ch.after_sha);}else diffs.push({path,operation:!be?"ADD":!ae?"DELETE":"MODIFY",before:norm(be),after:norm(ae)});}
  }
  ck(s.id+"/exact-diff",U.eq(sorted(diffs),sorted(s.operations)));
  ck(s.id+"/exact-boundaries",U.eq(sorted(boundaries),sorted(s.unchanged_boundaries)));
  if(s.id!=="net")for(const o of s.operations){if(!sparse.has(o.path)){sparse.set(o.path,o.before);sparseStart.set(o.path,o.before);}ck(s.id+"/"+o.path+"/sequential-preimage",U.eq(sparse.get(o.path),o.before));sparse.set(o.path,o.after);}
 }
 const net=I.history.stages.find(s=>s.id==="net");
 const composed=[...sparse.keys()].filter(p=>!U.eq(sparseStart.get(p),sparse.get(p))).map(path=>({path,operation:!sparseStart.get(path)?"ADD":!sparse.get(path)?"DELETE":"MODIFY",before:sparseStart.get(path),after:sparse.get(path)}));
 ck("history/composition-equals-net",U.eq(sorted(composed),sorted(net.operations)));
 ck("net/293A5M0D",net.operations.length===298&&net.operations.filter(o=>o.operation==="ADD").length===293&&net.operations.filter(o=>o.operation==="MODIFY").length===5&&!net.operations.some(o=>o.operation==="DELETE"));
 ck("net/exact-three-roots",U.eq([...new Set(net.operations.map(o=>o.path.split("/")[0]))].sort(),[".github","docs","research"]));
 const get=(root,path)=>{let sha=root;for(const [i,n]of path.split("/").entries()){const es=raw.get(sha);ck("resolve/"+path+"/"+i,!!es);const e=es.find(x=>x.path===n);ck("resolve/"+path+"/"+i+"/member",!!e);if(i===path.split("/").length-1)return e;sha=e.sha;}};
 const total=I.bodies.records.reduce((n,r)=>n+r.identity.bytes,0);
 ck("bodies/299-and-bytes",I.bodies.records.length===299&&total===44688535);
 for(const r of I.bodies.records){
  const text=body(r.identity.git_blob);
  ck("body/"+r.identity.git_blob+"/complete",typeof text==="string");
  ck("body/"+r.identity.git_blob+"/whole-identity",U.eq(H.pin(text),r.identity));
  ck("body/"+r.identity.git_blob+"/regular-modes",r.modes.every(m=>m==="100644"));
 }
 const bm=new Map(I.bodies.records.map(r=>[r.identity.git_blob,r.identity]));
 for(const a of I.catalog.physical_artifacts){const p={git_blob:a.pin.blob,bytes:a.pin.bytes,sha256:a.pin.sha256},actual=a.reused_existing?I.reuse_identities.find(x=>x.git_blob===p.git_blob):bm.get(p.git_blob);ck("catalog/"+p.git_blob+"/identity",U.eq(actual,p));}
 ck("catalog/289-6",I.catalog.physical_artifacts.length===289&&I.catalog.physical_artifacts.filter(a=>a.reused_existing).length===6);
 let sum=0;
 for(const [p,v]of Object.entries(I.manifest.files)){
  const path=I.original_prefix+"/"+p,e=get(I.history.fixed_original_tip.tree,path),pin=bm.get(v.blob);
  ck("manifest/"+p+"/tuple",e.mode==="100644"&&e.sha===v.blob&&e.size===v.bytes&&U.eq(pin,{git_blob:v.blob,bytes:v.bytes,sha256:v.sha256}));sum+=v.bytes;
 }
 ck("manifest/290-exact-total",Object.keys(I.manifest.files).length===290&&I.manifest.file_count===290&&sum===I.manifest.total_bytes&&sum===44293493);
 const st2=I.history.stages.find(s=>s.id==="stage2");
 ck("type-correction/248",I.type_correction.changes.length===248&&I.type_correction.bytes_changed===0&&I.type_correction.raw_decodes===0&&I.type_correction.proof_invocations===0);
 for(const c of I.type_correction.changes){const b=st2.operations.find(o=>o.path===c.from),a=st2.operations.find(o=>o.path===c.to);ck("type-correction/"+c.pin.blob,b?.operation==="DELETE"&&a?.operation==="ADD"&&U.eq(b.before,a.after)&&a.after.sha===c.pin.blob&&a.after.size===c.pin.bytes&&bm.get(c.pin.blob).sha256===c.pin.sha256);}
 ck("state/21-229-261",I.state.modules.length===21&&I.state.modules.reduce((n,m)=>n+m.public_endpoints,0)===229&&I.state.canonical_registry.owned_node_count===261&&I.state.canonical_registry.new_admissions===0);
 ck("state/open-and-peer",I.state.unresolved.actual196_resolved===false&&I.state.review.other_current_source_peers==="PENDING_UNLESS_EXPLICITLY_STATED");
 for(const m of I.state.modules){ck("module/"+m.module+"/literal-source",U.eq(bm.get(m.source.blob),{git_blob:m.source.blob,bytes:m.source.bytes,sha256:m.source.sha256}));ck("module/"+m.module+"/adoption-boundary",m.canonical_adoption==="NOT_PERFORMED_IN_CHECKPOINT152");}
 ck("logical/21-opaque",I.logical.objects.length===21&&I.logical.checkpoint_materialization_decodes===0&&I.logical.checkpoint_materialization_encodings===0);
 for(const o of I.logical.objects){const m=I.state.modules.find(m=>m.module===o.module);ck("logical/"+o.module+"/exact-source-and-object",!!m&&U.eq(m.source,o.source)&&U.eq(m.object,o.raw_object));}
 ck("generated/five-output-paths",net.operations.filter(o=>o.path.startsWith("docs/")).every(o=>I.catalog_generator.includes("'"+o.path+"'")));
 ck("generated/no-new-SHA256-claim",I.bodies.generated_doc_versions_deferred.length===10&&I.bodies.generated_doc_versions_deferred.every(v=>!v.sha256));
 return {schema:"p196.main25.author-original-preservation-checks.v1",status:"PASS",checks,total:checks.length,counts:{complete_non_generated_bodies:299,complete_bytes:total,original_history_stages:6,net_paths:298,original_current_research_paths:291,original_publication_infrastructure_paths:2,historical_pairs:21,historical_endpoints:229},qualification:"Static source/preservation checks only. Historical mathematical/native statuses are not newly accepted; no opaque decoding or Python/Lean execution."};
};