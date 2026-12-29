
return function verifyMain34Actual(H, input) {
 const checks=[],proofs={directories:[],operations:[],boundaries:[],reuses:[],ancestry:[]};
 function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});if(!ok)throw Error(name);}
 const canon=v=>JSON.stringify(v&&typeof v==="object"?(Array.isArray(v)?v.map(x=>JSON.parse(canon(x))):Object.fromEntries(Object.keys(v).sort().map(k=>[k,JSON.parse(canon(v[k]))]))):v);
 const same=(a,b)=>canon(a)===canon(b),pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
 const entryKey=e=>e.path, sorted=a=>a.map(norm).sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);
 const hash=new Function(input.tree_hash_source)();
 const dirname=p=>p.includes("/")?p.slice(0,p.lastIndexOf("/")):"",base=p=>p.slice(p.lastIndexOf("/")+1),depth=p=>p?p.split("/").length:0;
 const subject="research/orbit196/nongrowth-windows/source-history/orbit-bands-and-carry-histories";
 const expected={commit:"b3abd19b1bfc7feceda2fcdf5bc63a598e6e3325",tree:"bbc008045d79104b3462f70537687f0f1758399d",parents:["4b98d64a776f183dc4d5737efcc03f1ccb3879ac","7f5b07e918a796f320152df49987aa22bf8cdeca"],before:"3b6878010e113f8b23eadbc424a224c77b3b8995",subjectTree:"2bafcf7cde207364e4ee72e4fed45f6d049282c8"};
 for(const [name,record] of Object.entries(input.records)){check("complete selected input "+name,pinEq(H.pin(record.raw),record.pin));}
 const s=JSON.parse(input.records.SOURCE.raw),ix=JSON.parse(input.records.INDEX.raw),root=JSON.parse(input.records.Root_SOURCE.raw),o=JSON.parse(input.records.overlay.raw),opdoc=JSON.parse(input.records.operations.raw),h=JSON.parse(input.records.history.raw);
 check("SOURCE exact recorded prospective root",s.prospective_tree===expected.tree&&s.base.commit===expected.parents[0]&&s.base.tree===expected.before&&same(s.ordered_parents,expected.parents));
 check("INDEX current SOURCE binding",pinEq(ix.packet,input.records.SOURCE.pin));
 check("Root independent SOURCE accepts this exact SOURCE",root.decision==="PASS_SOURCE_READY_FOR_EXACT_PHYSICAL_MATERIALIZATION"&&pinEq(root.SOURCE,input.records.SOURCE.pin)&&root.prospective_tree===expected.tree&&same(root.ordered_parents,expected.parents));
 check("exact Root source-history and current source qualifications",root.original_history.checks===5370&&root.original_history.failed===0&&root.current_source.checks===7981&&root.current_source.failed===0&&root.independent_checks.length===515&&root.independent_checks.every(x=>x.pass===true));
 const inline=Object.fromEntries(s.inline_records.map(x=>[x.path,x]));
 check("complete inline source catalog",s.inline_records.length===34&&s.required_external_records.length===52&&s.record_count===86);
 for(const r of s.inline_records)check("complete literal source record "+r.path,pinEq(H.pin(r.complete_utf8),r.identity));
 const c=JSON.parse(input.commit.raw);
 check("whole fresh actual commit response",pinEq(H.pin(input.commit.raw),input.commit.pin));
 check("exact genuine actual commit",c.sha===expected.commit&&c.tree.sha===expected.tree);
 check("ordered actual parents",same(c.parents.map(x=>x.sha),expected.parents));
 for(const [sha,record] of Object.entries(input.parent_commits)){const d=JSON.parse(record.raw);check("fresh parent selector "+sha,d.sha===sha&&pinEq(H.pin(record.raw),record.pin));}
 check("fresh first-parent root",JSON.parse(input.parent_commits[expected.parents[0]].raw).tree.sha===expected.before);
 const afterTrees=new Map(),afterHashes=new Map(),afterLeaves=new Map();
 const rec=JSON.parse(input.recursive.raw);
 check("whole recursive actual provider",pinEq(H.pin(input.recursive.raw),input.recursive.pin));
 check("recursive response complete and exact subject",rec.truncated===false&&rec.sha===expected.subjectTree&&rec.tree.length===856);
 afterTrees.set(subject,[]);afterHashes.set(subject,rec.sha);
 const paths=new Set();
 for(const e of rec.tree){
  check("safe unique actual descendant "+e.path,typeof e.path==="string"&&e.path!==""&&!e.path.startsWith("/")&&!e.path.split("/").some(x=>["",".",".."].includes(x))&&!e.path.includes("\0")&&!paths.has(e.path));
  paths.add(e.path);
  const full=subject+"/"+e.path;
  check("typed actual descendant "+e.path,(e.type==="tree"&&e.mode==="040000")||(e.type==="blob"&&e.mode==="100644"&&Number.isSafeInteger(e.size)&&e.size>=0));
  if(e.type==="tree"){afterTrees.set(full,[]);afterHashes.set(full,e.sha);}else afterLeaves.set(full,e);
 }
 for(const e of rec.tree){const full=subject+"/"+e.path,parent=dirname(full);check("complete actual parent coverage "+e.path,afterTrees.has(parent));afterTrees.get(parent).push({...e,path:base(full)});}
 check("exact new subject leaf and directory counts",afterLeaves.size===610&&afterTrees.size===247);
 for(const [path,record] of Object.entries(input.prefix_trees)){
  const d=JSON.parse(record.raw);
  check("whole fresh existing-prefix provider "+path,pinEq(H.pin(record.raw),record.pin)&&d.truncated===false);
  check("no duplicate existing prefix "+path,!afterTrees.has(path));afterTrees.set(path,d.tree);afterHashes.set(path,d.sha);
 }
 check("exact five existing prefixes",same(Object.keys(input.prefix_trees).sort(),["","research","research/orbit196","research/orbit196/nongrowth-windows","research/orbit196/nongrowth-windows/source-history"].sort()));
 check("actual252directory coverage",afterTrees.size===252&&o.raw_pairs.length===252);
 const byPath=new Map(o.raw_pairs.map(p=>[p.path,p]));
 check("unique252sourcepairs",byPath.size===252&&same(Array.from(byPath.keys()).sort(),Array.from(afterTrees.keys()).sort()));
 for(const [path,entries] of afterTrees){
  const p=byPath.get(path),actualHash=hash(H,entries);
  check("actual raw-directory hash "+path,actualHash===afterHashes.get(path));
  check("actual SOURCE raw hash "+path,actualHash===p.after);
  check("actual complete directory entryset "+path,same(sorted(entries),sorted(p.after_entries)));
  if(p.before===null)check("new-directory before empty "+path,p.before_entries.length===0);
  else check("complete predecessor directory hash "+path,hash(H,p.before_entries)===p.before);
  proofs.directories.push({path,before:p.before,actual:actualHash,entries:entries.length,source_expected:p.after});
 }
 check("actualroot and accepted predecessor",afterHashes.get("")===expected.tree&&o.before_tree===expected.before&&o.after_tree===expected.tree);
 const rootPair=byPath.get(""),unchangedRoots=[];
 for(const e of rootPair.before_entries){if(e.path==="research")continue;const a=afterTrees.get("").find(x=>x.path===e.path);check("unchanged nonresearch root "+e.path,!!a&&same(norm(a),norm(e)));unchangedRoots.push(norm(a));}
 check("all twelve nonresearch roots preserved",unchangedRoots.length===12&&afterTrees.get("").length===13);
 check("whole operation metadata equals overlay",same(o.operations,opdoc.operations));
 check("611unique operations",o.operations.length===611&&new Set(o.operations.map(x=>x.path)).size===611);
 const originalRows=root.whole_body_custody.part_receipts.flatMap(p=>p.records),originalPins=new Map(originalRows.map(x=>[x.identity.git_blob,x.identity]));
 check("complete accepted original custody scope",root.whole_body_custody.parts===39&&root.whole_body_custody.part_receipts.length===39&&originalRows.length===608&&originalPins.size===608&&root.whole_body_custody.part_check_count===2574&&root.whole_body_custody.original_distinct_bytes===48838990);
 for(const p of root.whole_body_custody.part_receipts)check("accepted whole original part receipt "+p.part.index,pinEq(p.part.identity,p.whole_part)&&p.failed.length===0&&p.checks.every(x=>x.pass===true));
 let adds=0,mods=0,originals=0,authored=0,afterBytes=0,beforeBytes=0;
 for(const op of o.operations){
  const p=byPath.get(dirname(op.path)),ae=afterTrees.get(dirname(op.path)).find(e=>e.path===base(op.path)),be=p.before_entries.find(e=>e.path===base(op.path));
  check("actual typed selected leaf "+op.path,!!ae&&ae.type==="blob"&&ae.mode===op.after.mode&&ae.sha===op.after.git_blob&&ae.size===op.after.bytes);
  if(op.kind==="ADD"){adds++;check("exact absent preimage "+op.path,op.before===null&&be===undefined&&op.path.startsWith(subject+"/"));}
  else {mods++;check("sole existing leaf replacement "+op.path,op.kind==="MODIFY"&&op.path==="research/orbit196/nongrowth-windows/source-history/README.md"&&!!be&&be.sha===op.before.git_blob&&be.mode===op.before.mode&&be.size===op.before.bytes);}
  check("no active source path operation "+op.path,op.path.startsWith("research/"));
  if(op.origin){originals++;check("literal original complete identity "+op.path,pinEq(op.origin.identity,op.after)&&op.origin.mode===op.after.mode&&pinEq(originalPins.get(op.after.git_blob)||{},op.after)&&op.source_to_current===null);}
  else if(op.kind==="ADD")authored++;
  afterBytes+=op.after.bytes;beforeBytes+=op.before?.bytes||0;
  proofs.operations.push({path:op.path,kind:op.kind,before:op.before,actual:{mode:ae.mode,git_blob:ae.sha,bytes:ae.size},expected:op.after,original:op.origin});
 }
 check("exact610A1M0D composition",adds===610&&mods===1&&originals===608&&authored===2);
 check("derived totals only",opdoc.counts.base_files===40554&&opdoc.counts.derived_files===41164&&opdoc.counts.after_bytes===afterBytes&&opdoc.counts.net_bytes===afterBytes-beforeBytes);
 // Replay exact leaves onto every complete predecessor directory; rebuild all touched parents bottom-up.
 function compose(direction){
  const maps=new Map(o.raw_pairs.map(p=>[p.path,new Map((direction==="forward"?p.before_entries:afterTrees.get(p.path)).map(e=>[e.path,{...e}]))]));
  const selected=direction==="forward"?o.operations:o.inverse.operations;
  for(const op of selected){const m=maps.get(dirname(op.path)),name=base(op.path),present=m.get(name);
   if(op.before===null)check(direction+" replay absent "+op.path,present===undefined);
   else check(direction+" replay exact preimage "+op.path,!!present&&present.type==="blob"&&present.sha===op.before.git_blob&&present.mode===op.before.mode);
   if(op.after===null)m.delete(name);else m.set(name,{path:name,mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes});
  }
  const hashes=new Map();
  for(const path of Array.from(maps.keys()).sort((a,b)=>depth(b)-depth(a)||(a<b?-1:a>b?1:0))){
   const entries=Array.from(maps.get(path).values()),p=byPath.get(path),shouldBeAbsent=direction==="inverse"&&p.before===null;
   if(shouldBeAbsent){check("inverse new directory removed "+path,entries.length===0);hashes.set(path,null);if(path!=="")maps.get(dirname(path)).delete(base(path));}
   else {const sha=hash(H,entries),wanted=direction==="forward"?p.after:p.before;check(direction+" complete raw directory reconstruction "+path,sha===wanted);hashes.set(path,sha);if(path!=="")maps.get(dirname(path)).set(base(path),{path:base(path),mode:"040000",type:"tree",sha});}
  }
  return hashes.get("");
 }
 const expectedInverse=o.operations.slice().reverse().map(x=>({path:x.path,kind:x.kind==="ADD"?"DELETE":x.kind==="DELETE"?"ADD":"MODIFY",before:x.after,after:x.before}));
 check("complete611inverse operation rows",same(o.inverse.operations,expectedInverse));
 check("whole252inverse pair domain",o.inverse.raw_pairs.length===252);
 for(const p of o.inverse.raw_pairs){const f=byPath.get(p.path);check("exact inverse pair "+p.path,p.before===f.after&&p.after===f.before&&same(p.before_entries,f.after_entries)&&same(p.after_entries,f.before_entries));}
 check("whole forward root",compose("forward")===expected.tree);
 check("whole inverse root",compose("inverse")===expected.before&&o.inverse.restores_tree===expected.before);
 const expectedBoundaries=[];
 for(const p of o.raw_pairs)for(const b of p.before_entries){const a=afterTrees.get(p.path).find(x=>x.path===b.path);if(a&&same(norm(a),norm(b)))expectedBoundaries.push({path:p.path?p.path+"/"+b.path:b.path,entry:norm(b)});}
 const given=o.unchanged_boundaries.map(x=>({path:x.path,entry:norm(x.entry)})),order=a=>a.slice().sort((x,y)=>x.path<y.path?-1:x.path>y.path?1:0);
 check("complete56boundary equality",given.length===56&&same(order(given),order(expectedBoundaries)));
 for(const b of given){check("actual preserved boundary "+b.path,expectedBoundaries.some(x=>same(x,b)));proofs.boundaries.push(b);}
 const reused=JSON.parse(inline["metadata/accepted-reuses.json"].complete_utf8);
 const reuseTrees=new Map();
 for(const [sha,row] of Object.entries(input.reuse_trees)){const d=JSON.parse(row.raw);check("fresh complete reused subtree "+sha,pinEq(H.pin(row.raw),row.pin)&&d.truncated===false&&d.sha===sha&&hash(H,d.tree)===sha);reuseTrees.set(sha,d.tree);}
 function resolveActual(path){
  const names=path.split("/");let tree=expected.tree;
  for(let j=0;j<names.length;j++){const parent=names.slice(0,j).join("/"),entries=afterTrees.get(parent)||reuseTrees.get(tree);if(!entries)throw Error("Missing complete actual selected path parent "+parent);const e=entries.find(x=>x.path===names[j]);if(!e)throw Error("Missing selected actual path "+path);if(j===names.length-1)return e;check("typed reused ancestor "+names.slice(0,j+1).join("/"),e.type==="tree");tree=e.sha;}
 }
 check("exactthree reuses",reused.rows.length===3);
 for(const r of reused.rows){const cur=r.current,e=resolveActual(cur.canonical_path),body=input.reuse_bodies[cur.identity.git_blob];
  check("actual existing reuse path "+cur.canonical_path,e.type==="blob"&&e.mode==="100644"&&e.sha===cur.identity.git_blob&&e.size===cur.identity.bytes);
  check("whole fresh reused body "+cur.canonical_path,pinEq(H.pin(body.raw),cur.identity));
  check("reused leaf is not a new operation "+cur.canonical_path,!o.operations.some(x=>x.path===cur.canonical_path));
  proofs.reuses.push({path:cur.canonical_path,actual:cur.identity,fresh_body:body.pin,accepted_part:r.accepted_complete_part});
 }
 // Exact one-row navigation edit with complete UTF8 byte-splice inverse.
 const np=JSON.parse(inline["placement/navigation-correspondence.json"].complete_utf8);
 function apply(raw,spans){let value=raw;for(const sp of spans){let byte=0,char=0;for(const ch of value){if(byte===sp.start_byte)break;byte+=H.utf8(ch).length;char+=ch.length;}check("navigation byte boundary "+sp.start_byte,byte===sp.start_byte);check("navigation exact preimage span "+sp.start_byte,value.slice(char,char+sp.delete_utf8.length)===sp.delete_utf8);value=value.slice(0,char)+sp.insert_utf8+value.slice(char+sp.delete_utf8.length);}return value;}
 check("whole navigation before and after pins",pinEq(H.pin(np.before.complete_utf8),np.before.identity)&&pinEq(H.pin(np.after.complete_utf8),np.after.identity));
 check("single complete navigation span each way",np.forward_spans.length===1&&np.inverse_spans.length===1);
 check("navigation forward byte exact",apply(np.before.complete_utf8,np.forward_spans)===np.after.complete_utf8);
 check("navigation inverse byte exact",apply(np.after.complete_utf8,np.inverse_spans)===np.before.complete_utf8);
 for(const [role,row] of Object.entries(input.authored_bodies))check("fresh authored whole body "+role,row.raw===inline[role].complete_utf8&&pinEq(row.pin,inline[role].identity));
 const readme=inline["authored/README.md"].complete_utf8;
 check("new guide exists in actual subject tree",resolveActual(subject+"/README.md").sha===inline["authored/README.md"].identity.git_blob);
 check("parent navigation points to actual subject guide",np.after.complete_utf8.includes("(orbit-bands-and-carry-histories/README.md)"));
 check("historical qualification retained",readme.includes("007")&&readme.includes("008")&&readme.includes("009")&&readme.includes("010"));
 // Complete old17commit chain; reuse accepted complete original provider records at exact identities.
 check("exact17historical commits and providers",h.commits.length===17&&h.commit_provider_records.length===17);
 check("complete original base provider",pinEq(H.pin(h.base_complete_provider.complete_provider_utf8),h.base_complete_provider.identity)&&same(JSON.parse(h.base_complete_provider.complete_provider_utf8),h.base_complete_provider.parsed)&&h.base_complete_provider.parsed.sha===h.base_commit);
 const providerBySha=new Map();
 for(const p of h.commit_provider_records){check("whole historical commit provider "+p.parsed.sha,pinEq(H.pin(p.complete_provider_utf8),p.identity)&&same(JSON.parse(p.complete_provider_utf8),p.parsed));providerBySha.set(p.parsed.sha,p);}
 let previous=h.base_commit;
 for(let j=0;j<h.commits.length;j++){const x=h.commits[j],p=providerBySha.get(x.commit)?.parsed;check("exact chronological commit "+j,x.index===j+1&&x.parent===previous&&p?.sha===x.commit&&p.tree.sha===x.tree&&same(p.parents.map(y=>y.sha),[previous]));proofs.ancestry.push({commit:x.commit,tree:x.tree,parent:previous,provider:providerBySha.get(x.commit).identity});previous=x.commit;}
 check("entire old chain retained by actual second parent",previous===expected.parents[1]&&h.head_commit===previous);
 const freshHead=JSON.parse(input.parent_commits[expected.parents[1]].raw),heldHead=providerBySha.get(previous).parsed;
 check("fresh second-parent history identity",freshHead.tree.sha===heldHead.tree.sha&&same(freshHead.parents.map(x=>x.sha),heldHead.parents.map(x=>x.sha))&&freshHead.message===heldHead.message);
 return {schema:"p196.Main34.independent-ACTUAL-checks.v1",passed:checks.length,failed:0,checks,proofs,actual:{commit:expected.commit,tree:expected.tree,parents:expected.parents},counts:{operations:611,ADD:610,MODIFY:1,DELETE:0,new_literal_bodies:608,authored_additions:2,exact_reuses:3,changed_raw_directories:252,unchanged_boundaries:56,nonresearch_root_boundaries:12,derived_files:41164,full_fresh_census:false,after_bytes:afterBytes,net_bytes:afterBytes-beforeBytes},unchanged_roots:unchangedRoots,source_custody_reuse:{root_review:input.records.Root_SOURCE.pin,parts:39,new_original_bodies:608,original_distinct_bytes:48838990,whole_payload_reread:false},native_acceptance:false,actual_final_context_fit:null};
};