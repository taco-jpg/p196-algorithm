function verifyFifthTree(P,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),sort=a=>a.map(clean).sort((a,b)=>a.path.localeCompare(b.path));
 for(const [sha,n]of Object.entries(P.trees))ck("fresh complete canonical node "+sha,n.sha===sha&&n.truncated===false&&G.treeHash(n.tree)===sha,{entry_count:n.tree.length});
 function resolve(root,path){let sha=root;const ps=path.split("/");for(let i=0;i<ps.length;i++){const n=P.trees[sha];if(!n)throw Error("Missing fresh tree "+sha+" at "+path);const e=n.tree.find(e=>e.path===ps[i]);if(!e)return null;if(i===ps.length-1)return {...e,path};if(e.type!=="tree")return null;sha=e.sha;}return null;}
 const candidate=P.commits.candidate,parent=P.commits.parent,baseline=P.commits.baseline,detached=P.commits.detached;
 ck("candidate actual tree and exact sole parent",candidate.sha===P.handoff.candidate&&candidate.tree.sha===P.handoff.tree&&candidate.parents.length===1&&candidate.parents[0].sha===P.handoff.sole_parent);
 ck("fixed parent actual tree",parent.sha===P.handoff.sole_parent&&parent.tree.sha===P.handoff.parent_tree);
 ck("executed baseline fresh actual identity",baseline.sha==="51fbee8e52f5b3127d07bbf5ea239690d7814013"&&baseline.tree.sha==="5fdaec40420c0c054da6db9a31e7c7ab102ade40"&&baseline.parents.length===1&&baseline.parents[0].sha==="db6f82741a656edd6b8e89c35886b08b57a79fa4");
 const bpro=P.roles.baseline_success_admission.json.producer;
 ck("baseline successful saved execution authority",bpro.head===baseline.sha&&bpro.run===52163452257&&bpro.job===161301554356&&bpro.attempt===1&&bpro.conclusion==="success"&&bpro.own_log==="CONSUMED_FOREVER");
 const adds=[...P.packet.all_core_file_bindings,{path:P.handoff.checkpoint+"/SOURCE_PACKET.json",...P.packet_pin}];
 ck("67 exact independent addition declarations",adds.length===67&&new Set(adds.map(x=>x.path)).size===67&&eq(adds.map(x=>[x.path,x.git_blob,x.bytes]).sort(),P.whole.additions.map(x=>[x.path,x.git_blob,x.bytes]).sort()));
 const expected={};
 function trieInsert(root,x){let n=root,ps=x.path.split("/");for(let i=0;i<ps.length-1;i++)n=n[ps[i]]??=( {} );n[ps.at(-1)]={leaf:x};}
 const trie={};for(const x of adds)trieInsert(trie,x);
 function overlay(oldsha,t,path){
  const old=oldsha?P.trees[oldsha].tree:[],m=new Map(old.map(e=>[e.path,clean(e)]));
  for(const [name,v]of Object.entries(t)){
   const present=m.get(name);
   if(v.leaf){ck("fresh additive destination "+v.leaf.path,!present);m.set(name,{path:name,mode:"100644",type:"blob",sha:v.leaf.git_blob});}
   else {ck("directory type preserved "+path+name,!present||present.type==="tree");const sha=overlay(present?.sha,v,path+name+"/");m.set(name,{path:name,mode:"040000",type:"tree",sha});}
  }
  const rows=[...m.values()],sha=G.treeHash(rows),actual=P.trees[sha];
  ck("complete reconstructed node "+path,!!actual&&eq(sort(rows),sort(actual.tree)));
  expected[path]={old_sha:oldsha||null,sha,entries:rows};return sha;
 }
 const predicted=overlay(parent.tree.sha,trie,"");
 ck("entire candidate exact additive overlay",predicted===candidate.tree.sha&&Object.keys(expected).length===34);
 ck("author complete changed-node scope independently matches",eq(Object.keys(expected).sort(),P.whole.complete_changed_nodes.map(n=>n.path).sort()));
 for(const x of P.whole.complete_changed_nodes){const n=expected[x.path];ck("author node matches fresh exact tree "+x.path,n.sha===x.current.sha&&n.old_sha===(x.parent?.sha||null)&&eq(sort(x.current.tree),sort(P.trees[n.sha].tree))&&(!x.parent||eq(sort(x.parent.tree),sort(P.trees[n.old_sha].tree))));}
 for(const x of adds){const e=resolve(candidate.tree.sha,x.path);ck("complete candidate leaf "+x.path,e?.type==="blob"&&e.mode==="100644"&&e.sha===x.git_blob&&e.size===x.bytes);}
 for(const [path,n]of Object.entries(P.whole.complete_path_bindings.nodes))ck("runtime binding complete node "+path,!!P.trees[n.sha]&&eq(sort(n.entries),sort(P.trees[n.sha].tree)));
 for(const [path,decl]of Object.entries(P.whole.complete_path_bindings.leaves)){const e=resolve(candidate.tree.sha,path);ck("fresh exact union leaf "+path,!!e&&e.mode===decl.mode&&e.type===decl.type&&e.sha===decl.sha&&e.size===decl.size);}
 ck("complete author current union has168 paths",Object.keys(P.whole.complete_path_bindings.leaves).length===168&&P.whole.resolved_union_count===168);
 for(const path of P.selectors){const e=resolve(candidate.tree.sha,path);ck("actual runtime sparse leaf "+path,e?.type==="blob"&&e.mode==="100644"&&Number.isInteger(e.size));}
 ck("all129 runtime leaves resolved",P.selectors.length===129&&new Set(P.selectors).size===129);
 const C=P.constants,required=[],opaque=[];
 const checkDescriptor=(path,d,role)=>{const e=resolve(candidate.tree.sha,path);required.push(path);const b=Object.values(P.bodies).find(b=>b.pin.sha256===d.sha256&&b.pin.bytes===d.bytes);ck("runtime consumer "+role+" "+path,!!e&&e.type==="blob"&&e.mode==="100644"&&e.size===d.bytes&&P.selectors.includes(path)&&(!b||e.sha===b.pin.git_blob)&&(!d.git_blob||e.sha===d.git_blob),{sha256:d.sha256,bytes:d.bytes,git_blob:e?.sha,body_read:!!b});if(!b)opaque.push({path,git_blob:e?.sha,sha256:d.sha256,bytes:d.bytes});};
 checkDescriptor(C.WORKFLOW,P.roles.workflow.pin,"workflow");
 checkDescriptor(C.C11+"/hosted_primitive_two_prepare.py",P.roles.driver.pin,"driver");
 checkDescriptor(C.C11+"/plan.json",P.roles.outer.pin,"outer plan");
 checkDescriptor(C.STATIC_INPUTS.path,C.STATIC_INPUTS,"static inventory");
 checkDescriptor(C.SOURCE_BINDING.bundle.path,C.SOURCE_BINDING.bundle,"opaque original source bundle");
 for(const [name,d]of Object.entries(C.HELPERS))checkDescriptor(d.path,d,"unchanged helper "+name);
 for(const [name,d]of Object.entries(C.ARTIFACTS))checkDescriptor(d.parts_manifest.path,d.parts_manifest,"original parts manifest "+name);
 checkDescriptor(C.ORIGINAL_INTAKE.plan.path,C.ORIGINAL_INTAKE.plan,"actual intake plan");
 for(const d of C.SOURCE_CONTROL_BINDINGS)checkDescriptor(d.control_path,d,"exact helper installation "+d.role);
 for(const d of C.BUNDLE_BINDINGS)checkDescriptor(C.INPUT_CHECKPOINT+"/"+d.path,d,"current bundle member");
 for(const d of P.roles.static.json.maintenance_files)checkDescriptor(C.C11+"/"+d.path,d,"current maintenance");
 const base=P.bodies["231a61d6fe8ad07bba05bbd83032af0114ffaf2a"].json,delta=P.bodies["d8da4971255594477d6a9df13b5f44f74f12c6bc"].json;
 ck("base transport manifest exact whole identity",base.archive_bytes===C.BASE_ZIP.bytes&&base.archive_sha256===C.BASE_ZIP.sha256);
 ck("delta transport manifest exact whole identity",delta.original_member_bytes===C.DELTA_ZIP.bytes&&delta.original_member_sha256===C.DELTA_ZIP.sha256&&delta.parts.length===68&&delta.original_member_git_blob_created===false&&delta.inner_archive_expanded===false);
 const baseDir=C.ARTIFACTS.base.parts_manifest.path.slice(0,-"PARTS.json".length);
 for(const x of base.parts)checkDescriptor(baseDir+x.path,x,"base opaque part");
 let off=0;for(const x of delta.parts){ck("contiguous delta part metadata "+x.path,x.offset===off&&x.bytes>0);off+=x.bytes;checkDescriptor(x.path,{...x,git_blob:x.git_blob_sha},"Carry opaque part");}
 ck("exact delta length from68metadata parts",off===C.DELTA_ZIP.bytes);
 const unique=[...new Set(required)],historical=P.selectors.filter(x=>!unique.includes(x));
 ck("125 active consumers and four inherited historical maintenance selectors",unique.length===125&&historical.length===4&&historical.every(x=>x.startsWith("research/ci/e8_sixth03_carry624_source_prepare01_v1/static/maintenance/")));
 ck("129-selector consumer union exact",eq([...unique,...historical].sort(),P.selectors.slice().sort()));
 for(const p of historical){const file=p.split("/").at(-1),newpath=C.C11+"/static/maintenance/"+file;const a=resolve(candidate.tree.sha,p),b=resolve(candidate.tree.sha,newpath);ck("current maintenance identical inherited "+file,a?.sha===b?.sha&&a?.size===b?.size);}
 for(const [path,decl]of Object.entries(P.baseline_bindings.baseline_paths.leaves)){
  const e=resolve(baseline.tree.sha,path);ck("executed baseline actual leaf "+path,e?.sha===decl.sha&&e?.mode===decl.mode&&e?.size===decl.size);
 }
 for(const [path,decl]of Object.entries(P.baseline_bindings.inherited_runtime.leaves)){
  const e=resolve(parent.tree.sha,path),n=resolve(candidate.tree.sha,path);ck("fixed-parent inherited runtime preserved "+path,e?.sha===decl.sha&&e?.size===decl.size&&n?.sha===e?.sha&&n?.size===e?.size);
 }
 const dr=P.detached_receipt,added=dr.additions.map(x=>({path:x.path,...x.pin}));
 ck("author custody detached sole candidate parent",detached.sha===P.handoff.detached_publication.commit&&detached.tree.sha===P.handoff.detached_publication.tree&&detached.parents.length===1&&detached.parents[0].sha===candidate.sha&&eq(detached,dr.publication));
 const dt={};for(const x of added)trieInsert(dt,x);
 const before=Object.keys(expected).length;
 const dRoot=overlay(candidate.tree.sha,dt,"");
 ck("exact five author closure additions",added.length===5&&dRoot===detached.tree.sha);
 for(const x of added){const e=resolve(detached.tree.sha,x.path);ck("author closure exact full leaf "+x.path,e?.sha===x.git_blob&&e?.size===x.bytes);}
 ck("full72 physical addition inventory",P.handoff.full_physical_additions.length===72&&eq(P.handoff.full_physical_additions.map(x=>[x.path,x.git_blob,x.bytes]).sort(),[...adds,...added].map(x=>[x.path,x.git_blob,x.bytes]).sort()));
 let total=0;for(const x of P.manifest.artifacts){const b=P.bodies[x.pin.git_blob];ck("full author ordinary payload "+x.pin.git_blob,!!b&&b.full_readback===true&&eq(G.textPin(b.text),x.pin));total+=x.pin.bytes;}
 ck("all84full ordinary author payloads",P.manifest.artifacts.length===84&&new Set(P.manifest.artifacts.map(x=>x.pin.git_blob)).size===84&&total===9450928&&P.manifest.payload_count===84&&P.manifest.payload_bytes===total&&P.custody.payload_count===84&&P.custody.payload_bytes===total);
 ck("author source/control correction absence",P.handoff.blockers.length===0&&P.handoff.source_changes_requested.length===0&&P.handoff.control_changes_requested.length===0);
 ck("no overwrite deletion or unlisted change",eq(P.whole.overwrites,[])&&eq(P.whole.deletions,[])&&eq(P.whole.unlisted_changes,[]));
 return {schema:"p196.e8-phase-nine-fifth-preparer-independent-tree-custody-checks.v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",check_count:checks.length,checks,candidate:candidate.sha,tree:predicted,sole_parent:parent.sha,candidate_additions:67,changed_nodes:34,complete_fresh_metadata_nodes:Object.keys(P.trees).length,runtime_selectors:P.selectors,active_runtime_consumers:unique,historical_maintenance_selectors:historical,opaque_identity_only:opaque,ordinary_payloads:84,ordinary_payload_bytes:total,complete_canonical_trees:P.trees,commits:P.commits,failures:checks.filter(x=>!x.pass)};
}
