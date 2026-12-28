(function verifyCanonicalCustody(I,G,H){
 const out=[],check=(name,pass,detail)=>out.push({name,pass:!!pass,...(detail?{detail}: {})});
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const pin=x=>({git_blob:x.git_blob,sha256:x.sha256,bytes:x.bytes});
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const t=r=>I.texts[r],j=r=>JSON.parse(t(r));
 const P=j("prediction"),M=j("manifest"),C=j("custody"),W=j("whole"),A=j("author"),F=j("handoff"),K=j("packet"),RB=j("readbacks");
 const N=I.observations,by=Object.fromEntries(N.map(n=>[n.role,n.metadata]));
 const c=by.subject_commit,p=by.parent_commit,expectedCandidate="78c6fdcd925f2b5df9a1b42df2a7d85d3224cd84",expectedRoot="f6c9b2007513c1f406e4d95ffcdc849cca456663",expectedParent="239e398699dae151000312a86137ad2187ff72de",expectedParentTree="a896dac282bb9f3feb75553cf52e5c8810487ad6",prefix="research/checkpoints/e8-phase-seven-nine-entry-exclusion-source01";
 check("nine complete fresh ordinary metadata responses",N.length===9);
 for(const n of N){
  check("successful complete metadata response "+n.role,!n.response.isError&&typeof n.response.structuredContent?.content==="string"&&same(JSON.parse(n.response.structuredContent.content),n.metadata));
  check("returned immutable identity "+n.role,n.metadata.sha===n.id);
  if(n.kind==="trees"){
   check("untruncated canonical tree hash "+n.role,n.metadata.truncated===false&&G.treeHash(n.metadata.tree)===n.id);
   check("unique immediate paths "+n.role,new Set(n.metadata.tree.map(e=>e.path)).size===n.metadata.tree.length);
  }
 }
 check("selected source commit exact",c.sha===expectedCandidate);
 check("selected source commit sole fixed parent",c.parents.length===1&&c.parents[0].sha===expectedParent);
 check("selected source commit actual root",c.tree.sha===expectedRoot);
 check("fixed parent complete root",p.sha===expectedParent&&p.tree.sha===expectedParentTree);
 check("author current commit matches fresh metadata",same(c,j("author_whole_inputs").candidate));
 check("prediction fixed parent exact",P.parent.commit===expectedParent&&P.parent.tree===expectedParentTree);
 check("prediction root exact",P.root_tree===expectedRoot);
 check("exact four changed directories",P.nodes.length===4);
 check("zero overwrites/deletions",P.overwrite_count===0&&P.deletion_count===0);
 const now=Object.fromEntries(P.nodes.map(n=>[n.path,by["current_tree:"+n.path]]));
 for(const n of P.nodes){
  const actual=now[n.path];
  check("complete actual predicted node "+n.path,actual?.sha===n.sha&&same([...actual.tree].sort((a,b)=>a.path.localeCompare(b.path)).map(clean),[...n.entries].sort((a,b)=>a.path.localeCompare(b.path)).map(clean)));
  if(n.old_sha)check("complete parent identity "+n.path,by["parent_tree:"+n.path]?.sha===n.old_sha);
 }
 const affected={"":"research","research":"checkpoints","research/checkpoints":prefix.split("/").pop()};
 for(const [path,child] of Object.entries(affected)){
  const old=by["parent_tree:"+path].tree,cur=now[path].tree;
  check("exact ancestor immediate count "+path,cur.length===old.length+(path==="research/checkpoints"?1:0));
  for(const e of old){
   const z=cur.find(x=>x.path===e.path);
   check("preserve inherited immediate entry "+path+"/"+e.path,!!z&&(e.path===child?e.type==="tree"&&z.type==="tree"&&e.mode===z.mode:same(clean(e),clean(z))));
  }
  const ce=cur.find(x=>x.path===child),sub=path?path+"/"+child:child;
  check("exact linked child "+path+"/"+child,!!ce&&ce.type==="tree"&&ce.mode==="040000"&&ce.sha===now[sub].sha);
 }
 check("new source directory absent from parent",!by["parent_tree:research/checkpoints"].tree.some(e=>e.path===prefix.split("/").pop()));
 check("exact 41 ordinary leaf scope",P.additions.length===41&&now[prefix].tree.length===41&&P.additions.every(f=>f.path.startsWith(prefix+"/")&&f.path===prefix+"/"+f.filename&&!f.filename.includes("/")));
 check("unique 41 full paths",new Set(P.additions.map(f=>f.path)).size===41);
 for(const f of P.additions){
  const e=now[prefix].tree.find(e=>e.path===f.filename),row=M.files.find(x=>x.path===f.path),read=W.ordinary_readbacks.find(x=>x.path===f.path),raw=I.blobs[f.git_blob];
  check("physical leaf type mode identity "+f.filename,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===f.git_blob&&e.size===f.bytes);
  check("full physical leaf body pin "+f.filename,typeof raw==="string"&&same(G.textPin(raw),pin(f)));
  check("manifest physical binding "+f.filename,!!row&&row.physical_in_candidate===true&&same(pin(row),pin(f)));
  check("author full-readback binding "+f.filename,!!read&&read.full_text_readback_verified===true&&same(pin(read),pin(f)));
 }
 check("all packet members plus exact packet self",K.members.length===40&&K.member_count===40&&K.members.every(f=>P.additions.some(x=>x.path===f.path&&same(pin(x),pin(f))))&&P.additions.some(f=>f.filename==="PACKET.json"&&same(pin(f),G.textPin(t("packet")))));
 check("full author handoff physical inventory",same(F.physical_scope.candidate_additions.map(x=>[x.path,pin(x)]),P.additions.map(x=>[x.path,pin(x)])));
 check("49 complete primary inventory",M.primary_count===49&&M.files.length===49&&new Set(M.files.map(f=>f.path)).size===49);
 let total=0;
 for(const f of M.files){
  const raw=I.blobs[f.git_blob],q=typeof raw==="string"?G.textPin(raw):{};
  for(const k of ["git_blob","sha256","bytes"])check("complete primary "+f.path+" "+k,q[k]===f[k]);
  total+=q.bytes||0;
  const rb=RB.files.find(x=>x.path===f.path);
  check("primary readback receipt "+f.path,!!rb&&same(pin(rb),pin(f))&&rb.full_utf8_body_received===true&&rb.complete_git_blob_match===true&&rb.complete_sha256_match===true&&rb.complete_byte_count_match===true);
 }
 check("full primary byte total",total===10357092&&M.total_bytes===total&&C.total_bytes===total&&RB.total_bytes===total&&F.verification.full_primary_bytes===total);
 check("49 and 147 identity counts",C.full_bodies===49&&RB.full_bodies===49&&C.identity_checks===147&&RB.identity_checks===147&&RB.failed===0);
 check("41 candidate plus eight ordinary author closure bodies",M.files.filter(x=>x.physical_in_candidate).length===41&&M.files.filter(x=>!x.physical_in_candidate).length===8&&C.ordinary_closure_not_in_candidate===8);
 for(const [role,name] of [["source","source"],["packet","packet"],["author","author"],["whole","whole"],["manifest","manifest"],["readbacks","full_readbacks"],["custody","custody"]]){
  const q=G.textPin(t(role));
  check("handoff complete "+role+" identity",same(pin(F[name]),q));
  if(C[role])check("custody complete "+role+" identity",same(pin(C[role]),q));
 }
 for(const x of [M,C,W,A,F])check("selected subject binding "+x.schema,x.candidate===expectedCandidate&&x.tree===expectedRoot);
 check("fixed source-only custody parent",C.sole_parent===expectedParent&&F.sole_parent===expectedParent);
 check("author and handoff status uncompiled",C.uncompiled===true&&C.accepted_new_theorems===0&&F.source_status==="UNCOMPILED"&&K.new_kernel_credit===0);
 check("compatible Heads input remains null",C.actual_heads_successor_input===null&&A.actual_heads_successor_map===null&&K.actual_successor_input_map===null);
 check("no detached snapshot and no runtime or original action",C.detached_snapshot_created===false&&C.original_downloads===0&&C.ownlog_requests===0&&C.opaque_body_reads===0&&C.LOCAL_remote_GET===0&&C.ref_actions===0&&C.runtime_actions===0&&F.physical_scope.detached_snapshot===false);
 check("preserved author 1061 static and 952 canonical outputs",A.static.count===1061&&A.canonical.count===952&&A.static.failed===0&&A.canonical.failed===0&&C.source_static_checks===1061&&C.complete_canonical_checks===952);
 const R=j("reuse"),old=t("generic_old"),cur=t("source");
 check("generic source provenance exact",same(G.textPin(old),R.old_source)&&same(G.textPin(cur),R.new_source));
 check("14 identical and two adapted private generic declarations",R.unchanged_declarations.length===14&&R.adapted_declarations.length===2&&R.status==="SOURCE_PROVENANCE_ONLY_NOT_PENDING_PROVIDER");
 for(const r of R.unchanged_declarations){
  const b=old.slice(r.old_span.start_utf16,r.old_span.end_utf16),a=cur.slice(r.new_span.start_utf16,r.new_span.end_utf16);
  check("old full generic body "+r.name,b===r.complete_text&&same(G.textPin(b),r.pin));
  check("current identical full generic body "+r.name,a===b&&same(G.textPin(a),r.pin));
 }
 for(const r of R.adapted_declarations){
  check("complete prior adapted generic body "+r.name,old.includes(r.before)&&same(G.textPin(r.before),r.before_pin));
  check("complete current adapted generic body "+r.name,cur.includes(r.after)&&same(G.textPin(r.after),r.after_pin));
 }
 const fix=j("api_correction"),oldAPI=j("old_api"),API=j("api"),oldD=j("old_deps"),D=j("deps");
 check("source unchanged by preseal correction",fix.source_bytes_changed===false&&fix.types_changed===false&&fix.candidate_created===false&&same(fix.source,G.textPin(cur)));
 check("exact two documented API offsets",fix.changes.length===2);
 for(const ch of fix.changes){
  const nm=ch.path.slice("public_definitions.".length,-".type_end_utf16".length),b=oldAPI.public_definitions.find(x=>x.name===nm),a=API.public_definitions.find(x=>x.name===nm);
  check("exact documented endpoint offset "+nm,b.type_end_utf16===ch.before&&a.type_end_utf16===ch.after&&ch.before===ch.after+1);
  b.type_end_utf16=ch.after;
 }
 check("API full forward metadata inverse",same(oldAPI,API));
 oldD.api=D.api;
 check("dependencies API-link-only inverse",same(oldD,D));
 const rc=j("reviewer_correction");
 check("author verifier-only correction retains production",rc.production_source_changed===false&&rc.api_changed===false&&rc.dependencies_changed===false);
 return{schema:"p196.e8-nine-entry.genuine-canonical-custody-checks.v1",status:out.every(x=>x.pass)?"PASS":"FAIL",count:out.length,failed:out.filter(x=>!x.pass).length,checks:out,scope:{fresh_metadata_responses:9,current_complete_nodes:4,parent_complete_nodes:3,ordinary_additions:41,primary_full_bodies:49,primary_bytes:total,raw_commit_payload_obtained:false,commit_binding:"fresh complete API metadata; exact root and sole parent",overwrites:0,deletions:0}};
})