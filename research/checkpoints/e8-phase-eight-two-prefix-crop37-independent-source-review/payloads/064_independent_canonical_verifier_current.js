(function independentCanonical(input,documents,pinText,treeHash,objectHash,utf8){
 const checks=[];function test(id,ok){checks.push({id,pass:!!ok});if(!ok)throw Error(id);}const clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=input.candidate,P=input.parent,pred=input.author_prediction,newNodes=input.current_nodes,oldNodes=input.parent_nodes,byRole=Object.fromEntries(documents.map(d=>[d.role,d])),byHash=Object.fromEntries(documents.map(d=>[d.pin.git_blob,d])),closure=Object.fromEntries(input.closure_documents.map(d=>[d.role,d])),author=JSON.parse(byRole.author.text),handoff=JSON.parse(closure.author_handoff.text),manifest=JSON.parse(closure.author_manifest.text),custody=JSON.parse(closure.author_custody.text),readbacks=JSON.parse(closure.author_readbacks.text),packet=JSON.parse(byRole.packet.text);
 test("fixed-subject-identity",C.sha==="d0c71b36cae6449a3846705ab28890e6769deb0d"&&C.tree.sha==="77e0ecb49322592ffebd3bb0c80a536f924eca1e"&&C.parents.length===1&&C.parents[0].sha==="e47d88f5d54af1cebb101148ddd052138a93bbd0");
 test("fixed-parent-identity",P.sha===C.parents[0].sha&&P.tree.sha==="50af96afaf7a81324d27cd7938ac732e2ae2d241");
 if(input.raw_canonical_commit!==null)test("canonical-commit-payload",objectHash("commit",utf8(input.raw_canonical_commit.text))===C.sha&&input.raw_canonical_commit.text.startsWith("tree "+C.tree.sha+"\nparent "+P.sha+"\n"));
 test("fresh-all-node-count",newNodes.length===4&&oldNodes.length===3&&input.all_direct_metadata_reads===true);
 for(const n of [...oldNodes,...newNodes]){test("full-tree-hash/"+n.sha,!n.truncated&&treeHash(n.tree)===n.sha);test("unique-immediate-names/"+n.sha,new Set(n.tree.map(e=>e.path)).size===n.tree.length);}
 const N=Object.fromEntries(newNodes.map(n=>[n.sha,n])),O=Object.fromEntries(oldNodes.map(n=>[n.sha,n])),paths=Object.fromEntries(pred.nodes.map(n=>[n.path,n.sha])),dir=packet.directory;
 test("expected-directory",dir==="research/checkpoints/e8-phase-eight-two-prefix-crop37-source01");
 test("root-and-parent-bindings",paths[""]===C.tree.sha&&pred.root_tree===C.tree.sha&&pred.parent.commit===P.sha&&pred.parent.tree===P.tree.sha);
 function resolve(nodes,root,path){let sha=root;for(const part of path.split("/").filter(Boolean)){const n=nodes[sha];if(!n)return null;const e=n.tree.find(e=>e.path===part);if(!e)return null;sha=e.sha;}return sha;}
 test("all-four-new-paths-resolve",Object.entries(paths).every(([p,sha])=>resolve(N,C.tree.sha,p)===sha));
 test("old-ancestry-resolves",resolve(O,P.tree.sha,"research")===oldNodes[1].sha&&resolve(O,P.tree.sha,"research/checkpoints")===oldNodes[2].sha);
 for(const spec of pred.nodes){const n=N[spec.sha];test("prediction-count/"+spec.path,!!n&&n.tree.length===spec.entries.length);for(const e of spec.entries)test("prediction-entry/"+spec.path+"/"+e.path,eq(clean(n.tree.find(x=>x.path===e.path)||{}),clean(e)));}
 const changes=[["",P.tree.sha,"research"],["research",oldNodes[1].sha,"checkpoints"],["research/checkpoints",oldNodes[2].sha,dir.split("/").pop()]];
 for(const[path,oldSha,changed]of changes){const a=O[oldSha].tree,b=N[paths[path]].tree;
  for(const e of a){const f=b.find(x=>x.path===e.path);test("preserved-parent/"+path+"/"+e.path,!!f&&(e.path===changed?e.mode===f.mode&&e.type==="tree"&&f.type==="tree":eq(clean(e),clean(f))));}
  test("only-planned-new-entry/"+path,b.length===a.length+(path==="research/checkpoints"?1:0));
 }
 test("new-directory-absent-in-parent",!oldNodes[2].tree.some(e=>e.path===dir.split("/").pop()));
 test("39-source-additions",input.source_additions.length===39&&N[paths[dir]].tree.length===39);
 const added=new Set();
 for(const e of input.source_additions){const f=N[paths[dir]].tree.find(x=>x.path===e.filename),doc=byHash[e.git_blob];test("source-leaf/"+e.filename,!added.has(e.path)&&e.path===dir+"/"+e.filename&&!!f&&f.mode==="100644"&&f.type==="blob"&&f.sha===e.git_blob&&f.size===e.bytes);added.add(e.path);test("source-leaf-full-body/"+e.filename,!!doc&&eq(pinText(doc.text),{git_blob:e.git_blob,sha256:e.sha256,bytes:e.bytes}));}
 test("physical-source-api-packet",["source","api","dependencies","packet"].every(role=>input.source_additions.some(e=>e.role===role&&e.git_blob===byRole[role].pin.git_blob)));
 test("zero-overwrites-deletions",pred.overwrite_count===0&&pred.deletion_count===0&&input.ref_changes===0&&input.tree_recreations===0);
 test("47-full-primary-bodies",manifest.entries.length===47&&manifest.full_payload_count===47&&manifest.full_payload_bytes===4095396&&manifest.identity_check_count===141);
 let bytes=0;const unique=new Set();
 for(const e of manifest.entries){const d=byRole[e.role];test("manifest-role/"+e.role,!!d&&!unique.has(e.role)&&d.pin.git_blob===e.git_blob&&d.pin.sha256===e.sha256&&d.pin.bytes===e.bytes);test("manifest-complete-body/"+e.role,eq(pinText(d.text),d.pin)&&e.full_text_readback_verified===true);unique.add(e.role);bytes+=e.bytes;}
 test("manifest-total-bytes",bytes===manifest.full_payload_bytes);
 for(const d of input.closure_documents)test("complete-closure/"+d.role,eq(pinText(d.text),d.pin));
 test("manifest-custody-binding",custody.manifest.git_blob===closure.author_manifest.pin.git_blob&&custody.readbacks.git_blob===closure.author_readbacks.pin.git_blob&&custody.author.git_blob===byRole.author.pin.git_blob&&custody.whole.git_blob===byRole.whole_report.pin.git_blob);
 test("custody-subject-and-status",custody.candidate===C.sha&&custody.tree===C.tree.sha&&custody.sole_parent===P.sha&&custody.all_payloads_complete===true&&custody.full_payload_count===47&&!custody.source_compiled&&custody.actual_compatible_input===null);
 test("author-subject-binding",author.candidate.commit===C.sha&&author.packet.git_blob===byRole.packet.pin.git_blob&&author.source.git_blob===byRole.source.pin.git_blob&&author.api.git_blob===byRole.api.pin.git_blob&&author.dependencies.git_blob===byRole.dependencies.pin.git_blob);
 test("handoff-current-authority",handoff.candidate.commit===C.sha&&handoff.manifest.git_blob===closure.author_manifest.pin.git_blob&&handoff.custody.git_blob===closure.author_custody.pin.git_blob&&handoff.author.git_blob===byRole.author.pin.git_blob);
 test("author-closure-retained",input.author_closure_additions.every(e=>{const d=byHash[e.git_blob]||input.closure_documents.find(d=>d.pin.git_blob===e.git_blob);return !!d&&eq(pinText(d.text),{git_blob:e.git_blob,sha256:e.sha256,bytes:e.bytes});}));
 test("no-detached-proof-or-runtime-claim",!custody.detached_snapshot&&custody.new_kernel_credit===0&&custody.ref_changes===0&&custody.runtime_actions===0&&custody.original_or_log_requests===0&&custody.opaque_body_reads===0&&custody.LOCAL_reads===0);
 return {schema:"p196.e8.crop37.independent-canonical-custody-checks.v1",status:"PASS_COMPLETE_FRESH_CANDIDATE_AND_FULL_AUTHOR_CUSTODY",check_count:checks.length,failed:0,checks,candidate:C.sha,tree:C.tree.sha,parent:P.sha,source_additions:39,changed_nodes:4,primary_complete_bodies:47,primary_complete_bytes:bytes,tree_recreations:0,detached_snapshot:false,raw_commit_bytes_verified:input.raw_canonical_commit!==null,commit_identity_basis:"COMPLETE_FRESH_ORDINARY_COMMIT_METADATA"};
})
