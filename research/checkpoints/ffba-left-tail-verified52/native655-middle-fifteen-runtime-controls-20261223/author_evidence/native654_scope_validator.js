function buildNative654Scope(old652,old653,author,core,closure,prefixText,tenText,prefixPeer,tenPeer,copyPeer,rootState,H){
 const clone=x=>JSON.parse(JSON.stringify(x)),checks=[];
 const ck=(name,ok,detail)=>{checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);};
 const ident=t=>H.id(t),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const peerBindings=(name,map,path)=>{const b=JSON.parse(map.files[path]);for(const r of b.files){const t=map.files[r.path];ck(name+" payload "+r.path,typeof t==="string"&&Object.entries(ident(t)).every(([k,v])=>r[k]===v));}};
 peerBindings("PrefixFilters Root97",prefixPeer,"BINDING.json");
 peerBindings("TenTen Tail137",tenPeer,"BINDING.json");
 peerBindings("Copy367 Root3091",copyPeer,"ROOT_BINDING.json");
 const targets=[clone(old652.targets[5]),...clone(old653.targets),...clone(old652.targets.slice(6))];
 const repairs=[{i:0,text:prefixText,peer:prefixPeer,report:"ROOT_REPORT.json",binding:"BINDING.json",label:"PrefixFilters_Root97",map:ident(JSON.stringify(prefixPeer,null,2)+"\n"),checks:97,actualMap:"bcceacb1931302a597b1995067d6ebdf0b012eef"},
 {i:1,text:tenText,peer:tenPeer,report:"REPORT.json",binding:"BINDING.json",label:"TenTen_Tail137",checks:137,actualMap:"9a35e4f10ab16600f5bc446cdbc99dc8216c7119"}];
 const additions={};
 for(const r of repairs){const t=targets[r.i],id=ident(r.text),old=clone(t);t.previous_source_identity={bytes:t.source_bytes,sha256:t.source_sha256,git_blob:t.source_git_blob};t.source_bytes=id.bytes;t.source_sha256=id.sha256;t.source_git_blob=id.git_blob;
 const rp="adopted_peers/"+r.label+"_report.json",bp="adopted_peers/"+r.label+"_binding.json",mp="adopted_peers/"+r.label+"_COMPLETE_PEER_MAP.json";
 additions[rp]=r.peer.files[r.report];additions[bp]=r.peer.files[r.binding];
 t.source_review={status:"COMPLETE_INDEPENDENT_REPAIR_SOURCE_API_PEER_ADOPTED_NATIVE_PENDING",path:rp,...ident(additions[rp]),complete_report_retained:true,checks_adopted_not_rerun:r.checks,repair_author:r.i===0?"left_tail_research":"Root",independent_reviewer:r.i===0?"Root":"left_tail_research",binding:{path:bp,...ident(additions[bp])},complete_peer:{path:mp,actual_git_blob:r.actualMap},prior_complete_source_review:old.source_review,mathematical_review_not_repeated:true};
 additions[t.source_file]=r.text;
 ck("Repair imports literal "+t.module,same([...r.text.matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]),t.direct_imports));
 ck("Repair autoImplicit false "+t.module,/set_option autoImplicit false/.test(r.text));
 ck("Repair heartbeat4000000 "+t.module,/set_option maxHeartbeats 4000000/.test(r.text));
 ck("Repair audit count "+t.module,[...r.text.matchAll(/^#print axioms /gm)].length===t.expected_audits.length);
 }
 targets.forEach((t,i)=>{if(i===0||i>=5)t.previous_native652_position=i===0?6:i+2;else t.previous_native653_position=i;t.position=i+1;});
 for(const t of targets){const old=t.previous_native653_position?old653.targets[t.previous_native653_position-1]:old652.targets[t.previous_native652_position-1];ck("Exact prior position "+t.module,old.module===t.module);}
 const totals={targets:targets.length,bodies:targets.reduce((n,t)=>n+t.theorem_body_count,0),audits:targets.reduce((n,t)=>n+t.expected_audits.length,0),source_bytes:targets.reduce((n,t)=>n+t.source_bytes,0)};
 ck("Root167 exact order",same(targets.map(t=>t.module),rootState.native654.order));
 for(const [k,v] of Object.entries({targets:29,bodies:345,audits:189,source_bytes:788947}))ck("Exact aggregate "+k,totals[k]===v,totals[k]);
 ck("Current700",core.accepted_count===700&&core.pairs.length===700);
 const byCore=new Map(core.pairs.map((p,i)=>[p.module,{...p,ordinal:i+1}])),selected=JSON.parse(author.files["selected367_pairs.json"]),bySelected=new Map(selected.map(x=>[x.module,x])),byTargets=new Map(targets.map(x=>[x.module,x])),reached=new Set();
 const visit=(m,stack=new Set())=>{if(!m.startsWith("P196."))return;ck("No cyclic accepted dependency "+m,!stack.has(m));const p=byCore.get(m);ck("Dependency accepted "+m,!!p);if(reached.has(m))return;reached.add(m);const next=new Set(stack);next.add(m);for(const d of p.imports)visit(d,next);};
 const priorTargets=new Set();
 for(const t of targets){ck("Target not accepted "+t.module,!byCore.has(t.module));ck("Unique current target "+t.module,!priorTargets.has(t.module));for(const d of t.direct_imports){if(!d.startsWith("P196."))continue;if(byTargets.has(d))ck("Ordered new dependency "+t.module+" -> "+d,priorTargets.has(d));else visit(d);}priorTargets.add(t.module);}
 ck("Exact recursive closure367",reached.size===367&&selected.length===367&&bySelected.size===367&&[...reached].every(m=>bySelected.has(m)));
 ck("Closure authority700",closure.current_authority===700&&closure.accepted_pairs===367&&closure.maximum_ordinal===700);
 ck("Closure order matches provider",same(closure.pairs.map(x=>x.module),selected.map(x=>x.module)));
 let proofBytes=0;
 for(let i=0;i<selected.length;i++){const s=selected[i],c=byCore.get(s.module),p=closure.pairs[i];for(const k of ["ordinal","module","source_sha256","object_sha256"])ck("Current tuple "+s.module+" "+k,s[k]===c[k]&&p[k]===c[k]);ck("Current imports "+s.module,same(s.imports,c.imports)&&same(p.imports,c.imports));ck("Source identity "+s.module,s.source.sha256===s.source_sha256);ck("Object identity "+s.module,s.object.sha256===s.object_sha256);proofBytes+=s.source.bytes+s.object.bytes;}
 ck("Exact proof bytes",proofBytes===304191108,proofBytes);
 ck("No unused provider pairs",selected.every(s=>reached.has(s.module)));
 for(const t of targets){ck("Qualified public audit names "+t.module,t.expected_audits.every(n=>n.startsWith("UniformCapLeftTailDynamics.")&&!n.includes("_private")));ck("Complete source-review binding "+t.module,typeof t.source_review.path==="string"&&/^[a-f0-9]{64}$/.test(t.source_review.sha256));}
 return{schema:"p196-native654-combined29-scope/v1",status:"PASS_INERT_COMPLETE_SOURCE_IDENTITY_AND_CLOSURE_BINDING_NO_PROOF_REPLAY",targets,totals,current_authority:700,selected_pairs:367,provider_pairs:367,unused_provider_modules:[],proof_bytes:proofBytes,removed_native652_successes:old652.targets.slice(0,5).map(x=>({module:x.module,source_sha256:x.source_sha256})),source_changes:repairs.map(r=>({position:r.i+1,module:targets[r.i].module,old:targets[r.i].previous_source_identity,current:ident(r.text),peer:targets[r.i].source_review})),checks,checks_count:checks.length,additions,actions:{compiler:0,checker:0,provider:0,original_endpoint:0,ref:0}};
}