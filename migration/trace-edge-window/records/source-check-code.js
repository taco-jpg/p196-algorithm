return function checkSource(H,U,codec,load){
 const observations=[];function need(ok,label,details){observations.push({label,ok:!!ok,...(details===undefined?{}:{details})});if(!ok)throw Error(label);}
 const eq=(a,b)=>U.canonical(a)===U.canonical(b),prefix="research/automata/actual196-folded-dfa/",ops=load("main21-22:operations"),intake=load("main21-22:intake-hosted").value;
 const bodies=new Map(intake.complete_original_research_bodies.map(b=>[b.identity.git_blob,b]));
 for(const b of intake.complete_original_research_bodies){const id=b.encoding==="base64"?H.identity(codec.decode(b.complete_base64)):H.pin(b.complete_utf8);need(eq(id,b.identity),"complete original body "+b.identity.git_blob);}
 need(bodies.size===71,"all71 distinct complete originals");
 need([...bodies.values()].filter(b=>b.encoding==="base64").length===13,"all13 original compressed bodies hashed without decompression");
 const afterBodies=new Map(bodies);
 for(const name of ["root-README","trace-README","monitor-README","navigation","checksums"]){const b=load("main21-22:hosted:"+name);need(eq(H.pin(b.complete_utf8),b.identity),"current derived body "+name);need(b.whole_literal_readback===true,"standalone readback "+name);afterBodies.set(b.identity.git_blob,b);}
 const map=load("main21-22:hosted:origin-map");need(eq(H.pin(map.text),map.identity),"whole ORIGIN_MAP identity");afterBodies.set(map.identity.git_blob,{identity:map.identity,complete_utf8:map.text});
 const afterFiles=new Map(load("main21-22:canonical-project-flat").map(f=>[prefix+f.path,{mode:f.mode,git_blob:f.git_blob,bytes:f.bytes}]));
 for(const o of ops){const b=afterBodies.get(o.after.git_blob);need(!!b,"complete after body available "+o.path);need(["bytes","git_blob","sha256"].every(k=>b.identity[k]===o.after[k]),"after body typed identity "+o.path);need(o.operation==="ADD"?!afterFiles.has(o.path):afterFiles.get(o.path).git_blob===o.before.git_blob,"actual preimage or absence "+o.path);afterFiles.set(o.path,o.after);}
 need(ops.filter(o=>o.kind==="literal_research_payload").length===63,"exact63 non-README literal payloads");
 for(const o of ops.filter(o=>o.kind==="literal_research_payload"||o.kind==="literal_original_metadata"))need(o.after.git_blob===(o.original.identity?.git_blob||o.original.git_blob),"literal original retained "+o.path);
 const template=ops.find(o=>o.path.endsWith("/WindowObstruction.lean.in"));need(template.after.git_blob==="5252b68b615f3bed13aaa02b5eb0df39017dc027","whole inert Lean template unchanged");need(!ops.some(o=>o.path.startsWith("lean/")||o.path.startsWith("reproduction/")||o.path.startsWith("tools/")||o.path.startsWith(".github/")),"no active native paths changed");
 need(ops.filter(o=>o.after.mode==="100755").length===2,"both original run.sh executable modes retained");
 const oldRows=load("main21-22:canonical-checksum-rows"),rows=load("main21-22:checksum-draft").rows;
 const oldTable=new Map(oldRows.map(r=>[r.path,r.sha256])),table=new Map(rows.map(r=>[r.path,r.sha256]));
 need(table.size===1695&&rows.length===1695,"complete1695 unique current checksum rows");
 const priorOrder=rows.filter(r=>oldTable.has(r.path)).map(r=>r.path);need(eq(priorOrder,oldRows.map(r=>r.path)),"all prior checksum row order retained");
 for(const r of oldRows)need(r.path==="./README.md"||table.get(r.path)===r.sha256,"prior canonical checksum unchanged "+r.path);
 need(!table.has("./SHA256SUMS"),"checksum excludes itself");
 for(const [path] of afterFiles)if(path!==prefix+"SHA256SUMS")need(table.has("./"+path.slice(prefix.length)),"tracked file checksum coverage "+path);
 for(const r of rows)need(afterFiles.has(prefix+r.path.slice(2)),"no untracked checksum row "+r.path);
 for(const o of ops)if(!o.path.endsWith("/SHA256SUMS")||o.path!==prefix+"SHA256SUMS")need(table.get("./"+o.path.slice(prefix.length))===o.after.sha256,"new or changed checksum exact "+o.path);
 need(load("main21-22:hosted:checksums").complete_utf8===rows.map(r=>r.sha256+"  "+r.path).join("\n")+"\n","literal dot-slash checksum formatting");
 function resolve(from,ref){if(/^[a-z]+:/i.test(ref))return ref;let path=ref.split("#")[0].split("?")[0];if(!path)return from;const a=path.startsWith("/")?[]:from.split("/").slice(0,-1);for(const x of path.split("/")){if(!x||x===".")continue;if(x===".."){if(!a.length)throw Error("link escapes root");a.pop();}else a.push(x);}return a.join("/");}
 const links=s=>[...s.matchAll(/\[[^\]]*\]\(([^)\s]+)\)/g)].map(x=>x[1]);
 const oldRoot=load("main21-22:input:canonical-README").complete_utf8;
 const inheritedExternal=new Set(links(oldRoot).map(x=>resolve(prefix+"README.md",x)).filter(x=>!x.startsWith(prefix)));
 const freshLinkEvidence=[];
 for(const name of ["root-README","trace-README","monitor-README","navigation"]){
   const body=load("main21-22:hosted:"+name).complete_utf8;
   const path=name==="root-README"?prefix+"README.md":name==="trace-README"?prefix+"trace-refinements/README.md":name==="monitor-README"?prefix+"monitor-refinement/README.md":prefix+"source-history/trace-and-monitor-refinements/README.md";
   for(const ref of links(body)){const target=resolve(path,ref),external=/^[a-z]+:/i.test(target),local=afterFiles.has(target)||[...afterFiles.keys()].some(p=>p.startsWith(target+"/")),accepted=inheritedExternal.has(target),backlog=target==="docs/OPEN_PROBLEMS.md";need(external||local||accepted||backlog,"canonical navigation target "+path+" -> "+target);freshLinkEvidence.push({from:path,reference:ref,resolved:target,basis:local?"complete typed research inventory":accepted?"literal prior accepted canonical link plus unchanged native root":backlog?"unchanged authoritative docs root":"external URL"});}
 }
 const nav=load("main21-22:hosted:navigation").complete_utf8;
 need(nav.includes("sole authoritative global backlog")&&nav.includes("docs/OPEN_PROBLEMS.md#authoritative-obligation-table"),"sole authoritative global backlog qualification");
 const dependencies=["P196_44_State_Lower_Bound.zip","row-covers/observed","anchored-covers/row-continuation","sixth-state/archive.py","sixth-state/reach.cpp","congruence-search/models.py","shortest-terminal-paths/quotient.cpp","sparse-products/sparse-index.patch","sparse-products/longer-reach.patch",...["49","50","51","hard","deep","deep-full"].map(t=>"congruence-search/trial-"+t)];
 for(const p of dependencies)need(afterFiles.has(prefix+p)||[...afterFiles.keys()].some(x=>x.startsWith(prefix+p+"/")),"literal parent-relative reproduction prerequisite "+p);
 const archiveParts=[...afterFiles.keys()].filter(p=>new RegExp("^"+prefix+"P196_Certificate_Search_Round_2\\.zip\\.part[0-9][0-9]$").test(p));need(archiveParts.length>0,"exact tracked archive parts available");
 const catalogue=load("main21-22:input:catalog-tool").complete_utf8;
 for(const g of intake.generated_original_paths)need(catalogue.includes(g.path),"deferred original generated output is tool-owned "+g.path);
 need(intake.generated_original_paths.length===7,"seven generated paths deferred in each original stage");
 for(const p of load("main21-22:correspondence").pairs){const D=new Function(load("main21-22:correspondence-code"))()(H);need(eq(H.pin(p.before.complete_utf8),{bytes:p.before.bytes,sha256:p.before.sha256,git_blob:p.before.git_blob}),"pair whole before "+p.label);need(eq(H.pin(p.after.complete_utf8),{bytes:p.after.bytes,sha256:p.after.sha256,git_blob:p.after.git_blob}),"pair whole after "+p.label);need(D.apply(p.before.complete_utf8,p.forward)===p.after.complete_utf8,"forward exact "+p.label);need(D.apply(p.after.complete_utf8,p.inverse)===p.before.complete_utf8,"inverse exact "+p.label);}
 const checksumDigestUpdates=oldRows.filter(r=>table.get(r.path)!==r.sha256).map(r=>r.path);need(eq(checksumDigestUpdates,["./README.md"]),"exactly one prior checksum digest updated");
 const originalStages=load("main21-22:scan").results;
 need(originalStages.main21.rows.length===50&&originalStages.main22.rows.length===33&&originalStages.combined.rows.length===74,"exact original50/33/74 path inventories");
 return {schema:"p196.main21-main22.source-check-results.v1",checks:observations,canonical_links:freshLinkEvidence,reproduction_prerequisites:dependencies,archive_parts:archiveParts,scope:{whole_original_bodies:71,binary_whole_bodies:13,literal_non_README_payloads:63,literal_metadata_preservations:6,physical_operations:75,checksum_rows:1695,correspondence_pairs:10,forward_spans:52,inverse_spans:52},qualification:"JavaScript source, typed-identity, correspondence, and path checks only. No search, replay, Python, Lean, native, or original Action acquisition was performed."};
};