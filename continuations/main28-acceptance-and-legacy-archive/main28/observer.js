return function reviewMain28(H,I){
 const checks=[],failures=[];
 const add=(name,ok,detail)=>{const r={name,pass:!!ok};if(detail!==undefined)r.detail=detail;checks.push(r);if(!ok)failures.push(r);};
 const canonical=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canonical).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canonical(x[k])).join(",")+"}";
 const eq=(a,b)=>canonical(a)===canonical(b);
 const norm=e=>e==null?null:{mode:e.mode,type:e.type,sha:e.sha,size:e.type==="tree"?null:e.size};
 const named=a=>Object.fromEntries(a.map(e=>[e.path,norm(e)]));
 const parent=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"";
 const basename=p=>p.slice(p.lastIndexOf("/")+1);
 const join=(p,n)=>p?p+"/"+n:n;
 const compare=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
 const order=a=>a.slice().sort((x,y)=>compare(H.utf8(x.path+(x.type==="tree"?"/":"")),H.utf8(y.path+(y.type==="tree"?"/":""))));
 const concat=a=>{const b=new Uint8Array(a.reduce((s,x)=>s+x.length,0));let n=0;for(const x of a){b.set(x,n);n+=x.length;}return b;};
 const treeHash=entries=>{const pieces=[];for(const e of order(entries)){pieces.push(H.utf8(e.mode.replace(/^0+/,"")+" "+e.path+"\0"));pieces.push(new Uint8Array(e.sha.match(/../g).map(x=>parseInt(x,16))));}const raw=concat(pieces);return H.sha1(concat([H.utf8("tree "+raw.length+"\0"),raw]));};
 const parse=r=>JSON.parse(r.raw);
 const s=parse(I.source),ix=parse(I.index),o=parse(I.overlay),peer=parse(I.peer),root=parse(I.root),adoption=parse(I.adoption),bc=parse(I.base_context),providers=parse(I.providers);
 for(const role of ["source","index","overlay","peer","root","adoption","base_context","providers"])add("whole_input/"+role,eq(H.pin(I[role].raw),I[role].identity));
 add("peer_accepted",peer.decision==="PASS_BOUNDED_SOURCE_ONLY"&&peer.source_findings.length===0&&eq(peer.source,I.source.identity)&&eq(peer.source_index,I.index.identity));
 add("Root_source_accepted",root.status==="PASS_FIXED_INTAKE_SOURCE_AND_EXACT_PHYSICAL_OVERLAY"&&eq(root.source,I.source.identity)&&eq(root.index,I.index.identity));
 add("Root_adoption",adoption.status==="ROOT_ADOPTS_SOURCE_ONLY"&&eq(adoption.independent_review,I.peer.identity)&&eq(adoption.Root_own_source_review,I.root.identity)&&adoption.actual_adoption===null&&adoption.native_credit===false);
 const records=new Map(s.records.map(r=>[r.path,r]));
 add("19_complete_inline_records",records.size===19&&s.records.length===19);
 for(const r of s.records)add("inline_identity/"+r.path,eq(H.pin(r.complete_utf8),r.identity));
 const domain=JSON.parse(records.get("operation-domain.json").complete_utf8);
 add("source_operation_domain",eq(domain.operations,o.operations)&&eq(domain.counts,o.counts)&&domain.prospective_tree===o.computed_tree);
 add("source_base",eq(domain.base,o.scope.canonical_base)&&o.inverse_restores===domain.base.tree);
 add("source_counts",eq(o.counts,{operations:924,add:923,modify:1,delete:0,raw_directories:133,unchanged_boundaries:52}));
 const commits=Object.fromEntries(providers.commits.map(r=>{add("commit_provider_identity/"+r.role,eq(H.pin(r.complete_utf8),r.identity));return[r.role,JSON.parse(r.complete_utf8)];}));
 const actual=commits.actual_commit,parents=["519f1ffb5a9a4868c71b824c4a32bb43157fd259","24312e308a8bac32b6d3105f1531c98e688690c3"];
 add("actual_commit",actual.sha==="08487692ecf6fe50b37661888d7dbd9293a40be7");
 add("actual_tree",actual.tree.sha==="8c082da31a23b4cd79e202d2f8ff1927e86a9754"&&actual.tree.sha===o.computed_tree);
 add("ordered_parents",eq(actual.parents.map(x=>x.sha),parents)&&eq(parents,domain.required_ordered_parents)&&eq(parents,o.scope.expected_ordered_commit_parents));
 add("base_commit",commits.base_commit.sha===parents[0]&&commits.base_commit.tree.sha===domain.base.tree);
 add("original_tip_parent",commits.original_tip_commit.sha===parents[1]&&commits.original_tip_commit.tree.sha===o.scope.original_tip.tree);
 const sourceBase=JSON.parse(bc.commit.complete_utf8);
 add("base_provider_body",eq(H.pin(bc.commit.complete_utf8),bc.commit.identity));
 add("base_provider_join",sourceBase.sha===commits.base_commit.sha&&sourceBase.tree.sha===commits.base_commit.tree.sha);
 const baseProviders=new Map();
 for(const r of bc.complete_raw_providers){add("base_raw_identity/"+r.path,eq(H.pin(r.complete_utf8),r.identity));const d=JSON.parse(r.complete_utf8);baseProviders.set(r.path,d);add("base_raw_complete/"+r.path,d.truncated===false&&Array.isArray(d.tree));add("base_raw_hash/"+r.path,treeHash(d.tree)===d.sha);}
 const pairs=new Map(o.complete_raw_node_pairs.map(p=>[p.path,p])),byPath=new Map(),nodeIndices=new Map(providers.trees.map((x,i)=>[x.path,i]));
 add("133_raw_directories",providers.trees.length===133&&pairs.size===133&&nodeIndices.size===133);
 const hashes=new Set();
 for(let i=0;i<providers.trees.length;i++){
  const r=providers.trees[i],label="actual_raw/"+i;
  add(label+"/body_identity",eq(H.pin(r.complete_utf8),r.identity));
  const d=JSON.parse(r.complete_utf8),p=pairs.get(r.path);
  add(label+"/selected",!!p&&d.sha===p.after_sha);
  add(label+"/complete",d.truncated===false&&Array.isArray(d.tree));
  if(!p)continue;
  add(label+"/unique_names",new Set(d.tree.map(e=>e.path)).size===d.tree.length);
  add(label+"/typed_entries",d.tree.every(e=>typeof e.path==="string"&&e.path!==""&&!e.path.includes("/")&&!e.path.includes("\0")&&/^[0-9a-f]{40}$/.test(e.sha)&&((e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&["100644","100755"].includes(e.mode)&&Number.isSafeInteger(e.size)&&e.size>=0))));
  add(label+"/Git_order",eq(d.tree.map(e=>e.path),order(d.tree).map(e=>e.path)));
  add(label+"/Git_hash",treeHash(d.tree)===d.sha);
  add(label+"/complete_expected_entries",eq(named(d.tree),named(p.after_entries)));
  add(label+"/expected_after_hash",treeHash(p.after_entries)===p.after_sha);
  if(p.before_sha===null)add(label+"/before_absent",p.before_entries.length===0);
  else{add(label+"/before_hash",treeHash(p.before_entries)===p.before_sha);const bp=baseProviders.get(r.path);add(label+"/before_provider",!!bp&&bp.sha===p.before_sha&&eq(named(bp.tree),named(p.before_entries)));}
  byPath.set(r.path,d);hashes.add(d.sha);
 }
 add("133_distinct_raw_objects",hashes.size===133);
 for(const [path,p]of pairs){
  if(path==="")continue;
  const par=parent(path),name=basename(path),ap=byPath.get(par),sp=pairs.get(par),child=ap?.tree.find(e=>e.path===name),before=sp?.before_entries.find(e=>e.path===name),id=nodeIndices.get(path);
  add("directory_chain/"+id,!!child&&child.type==="tree"&&child.mode==="040000"&&child.sha===p.after_sha);
  add("before_directory_chain/"+id,p.before_sha===null?before===undefined:!!before&&before.type==="tree"&&before.sha===p.before_sha);
 }
 const actualFlat=new Map(),beforeFlat=new Map(),boundaries=[];
 for(const [path,p]of pairs){const d=byPath.get(path),a=named(d.tree),b=named(p.before_entries);for(const e of d.tree)if(e.type==="blob")actualFlat.set(join(path,e.path),norm(e));for(const e of p.before_entries){if(e.type==="blob")beforeFlat.set(join(path,e.path),norm(e));if(eq(b[e.path],a[e.path]))boundaries.push({path:join(path,e.path),entry:b[e.path]});}}
 const sortPath=a=>a.slice().sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);
 add("52_unchanged_boundaries",boundaries.length===52&&eq(sortPath(boundaries),sortPath(o.unchanged_boundaries)));
 const rb=named(pairs.get("").before_entries),ra=named(byPath.get("").tree),frozen=Object.keys(rb).filter(k=>k!=="research");
 add("12_nonresearch_roots_literal",frozen.length===12&&frozen.every(k=>eq(rb[k],ra[k])));
 const diff=[];for(const path of new Set([...beforeFlat.keys(),...actualFlat.keys()])){const before=beforeFlat.get(path)??null,after=actualFlat.get(path)??null;if(!eq(before,after))diff.push({path,before,after});}
 const mapDiff=new Map(diff.map(x=>[x.path,x])),typed=new Map(o.typed_leaf_diff.map(x=>[x.path,x]));
 add("924_actual_differences",diff.length===924&&mapDiff.size===924&&typed.size===924);
 let adds=0,mods=0,dels=0,literal=0,authored=0,addedBytes=0,netBytes=0;const proofs=[];
 for(let i=0;i<domain.operations.length;i++){
  const r=domain.operations[i],label="operation/"+i,d=mapDiff.get(r.path),e=typed.get(r.path),a=actualFlat.get(r.path),b=beforeFlat.get(r.path)??null;
  add(label+"/correspondence",!!d&&eq(d,e)&&eq(d.before,r.before)&&eq(d.after,r.after));
  add(label+"/after_identity",!!a&&a.sha===r.identity.git_blob&&a.size===r.identity.bytes&&eq(a,r.after));
  add(label+"/before_identity",eq(b,r.before));
  add(label+"/kind",r.operation===(r.before===null?"ADD":r.after===null?"DELETE":"MODIFY"));
  if(r.operation==="ADD"){adds++;addedBytes+=r.after.size;}else if(r.operation==="MODIFY")mods++;else dels++;
  netBytes+=(r.after?.size||0)-(r.before?.size||0);
  const components=r.path.split("/"),chain=[];let prefix="",last=null;
  for(let n=0;n<components.length;n++){const nd=byPath.get(prefix),entry=nd?.tree.find(e=>e.path===components[n]);if(!entry)break;chain.push(nodeIndices.get(prefix));last=entry;if(n<components.length-1)prefix=join(prefix,components[n]);}
  add(label+"/full_typed_chain",chain.length===components.length&&chain.every(x=>Number.isSafeInteger(x))&&last?.sha===r.after.sha);
  add(label+"/archive_only",r.path.startsWith("research/orbit196/nongrowth-windows/source-history/")&&!r.path.endsWith(".lean"));
  if(r.unchanged_original_bytes===true){literal++;add(label+"/literal_origin",r.origin.git_blob===r.after.sha&&r.origin.mode===r.after.mode&&r.origin.bytes===r.after.size);}else authored++;
  proofs.push({ordinal:i,path:r.path,operation:r.operation,before:r.before,after:r.after,identity:r.identity,complete_chain_raw_provider_indices:chain,source_original_literal:r.unchanged_original_bytes===true});
 }
 add("923A_1M_0D_921literal_3metadata",adds===923&&mods===1&&dels===0&&literal===921&&authored===3);
 add("exact_byte_arithmetic",addedBytes===o.byte_counts.all_added_files&&netBytes===o.byte_counts.net_added&&proofs.reduce((n,x)=>n+x.after.size,0)===o.byte_counts.all_after_leaves);
 const states=new Map([...byPath].map(([p,d])=>[p,new Map(d.tree.map(e=>[e.path,{...norm(e),path:e.path}]))]));
 const inverses=new Map(o.inverse_operations.map(x=>[x.path,x]));
 add("924_inverse_operations",inverses.size===924);
 for(let i=0;i<domain.operations.length;i++){const r=domain.operations[i],inv=inverses.get(r.path);add("inverse_operation/"+i,!!inv&&eq(inv.before,r.after)&&eq(inv.after,r.before)&&inv.operation===(r.before===null?"DELETE":"MODIFY"));const entries=states.get(parent(r.path)),name=basename(r.path);add("inverse_actual_preimage/"+i,eq(norm(entries.get(name)),r.after));if(r.before===null)entries.delete(name);else entries.set(name,{path:name,...r.before});}
 const invNodes=new Map(o.inverse_raw_nodes.map(n=>[n.path,n])),inverseResults=[];
 const ordered=[...pairs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length);
 for(const path of ordered){const p=pairs.get(path),entries=[...states.get(path).values()],r=invNodes.get(path),id=nodeIndices.get(path);
  if(p.before_sha===null){add("inverse_directory_empty/"+id,entries.length===0);add("inverse_directory_absent/"+id,!!r&&r.sha===null&&r.entries.length===0);if(path!=="")states.get(parent(path)).delete(basename(path));inverseResults.push({path,restored:null});}
  else{const sha=treeHash(entries);add("inverse_directory_hash/"+id,sha===p.before_sha);add("inverse_directory_entries/"+id,eq(named(entries),named(p.before_entries))&&!!r&&r.sha===sha&&eq(named(r.entries),named(entries)));if(path!=="")states.get(parent(path)).set(basename(path),{path:basename(path),type:"tree",mode:"040000",sha,size:null});inverseResults.push({path,restored:sha});}}
 add("whole_inverse_restores_base",treeHash([...states.get("").values()])===commits.base_commit.tree.sha);
 const g=JSON.parse(records.get("correspondence/parent-guide.json").complete_utf8);
 const apply=(raw,spans,label)=>{let a=H.utf8(raw);for(let i=0;i<spans.length;i++){const x=spans[i],old=H.utf8(x.remove),neu=H.utf8(x.insert),at=x.offset_utf8,ok=at>=0&&at+old.length<=a.length&&eq([...a.slice(at,at+old.length)],[...old]);add(label+"/"+i,ok);if(ok)a=concat([a.slice(0,at),neu,a.slice(at+old.length)]);}return a;};
 add("guide_before",eq(H.pin(g.before.complete_utf8),g.before.identity));
 add("guide_after",eq(H.pin(g.after.complete_utf8),g.after.identity));
 add("guide_one182byte_insertion",g.forward.length===1&&g.inverse.length===1&&g.forward[0].remove===""&&H.utf8(g.forward[0].insert).length===182);
 add("guide_forward",eq(H.identity(apply(g.before.complete_utf8,g.forward,"guide_forward_span")),g.after.identity));
 add("guide_inverse",eq(H.identity(apply(g.after.complete_utf8,g.inverse,"guide_inverse_span")),g.before.identity));
 add("guide_actual_join",actualFlat.get(g.path).sha===g.after.identity.git_blob&&beforeFlat.get(g.path).sha===g.before.identity.git_blob);
 add("sole_global_backlog_retained",g.after.complete_utf8.includes("docs/OPEN_PROBLEMS.md#authoritative-obligation-table"));
 for(const r of domain.operations.filter(x=>!x.unchanged_original_bytes)){const obs=I.authored_readbacks.find(x=>x.path===r.path);add("authored_whole_read/"+r.path,!!obs&&obs.complete_body_read===true&&obs.same_as_selected_SOURCE===true&&eq(obs.identity,r.identity));}
 add("39016_is_derived_only",o.scope.expected_derived_files===39016&&peer.scope.derived_files===39016&&root.derived_files===39016);
 return {schema:"p196-main28-independent-actual-checks-v1",reviewer:"/root/portable_final_gate_context",actual:{commit:actual.sha,tree:actual.tree.sha,ordered_parents:actual.parents.map(x=>x.sha)},source:I.source.identity,index:I.index.identity,source_review:I.peer.identity,source_adoption:I.adoption.identity,checks,pass_count:checks.filter(x=>x.pass).length,failure_count:failures.length,failures,all_pass:failures.length===0,raw_provider_path_index:providers.trees.map(x=>x.path),raw_directory_count:133,operation_counts:{add:adds,modify:mods,delete:dels,literal_payload:literal,authored_metadata:authored},preserved_boundaries:sortPath(boundaries),inverse_results:inverseResults,complete_actual_typed_operation_proofs:proofs,byte_totals:{added:addedBytes,net_added:netBytes},derived_file_count:39016,fresh_global_census:false,body_hash_qualification:peer.body_custody,independently_reexecuted_whole133MB_payload_hash:false,native_credit:false,original_Actions_calls:0,native_invocations:0,ref_mutations:0,independence:"No Main28 source authorship by this reviewer. Earlier Main26/27 work is reused only through exact accepted base/source evidence.",outage_history:{original_local_provider_bundle:I.providers.identity,remote_recovery_reproduces_exact_pre_outage_bytes:true,local_host_unavailable:true,host_reprobe:false,prior_unsealed_actual_verdict:null}};
};