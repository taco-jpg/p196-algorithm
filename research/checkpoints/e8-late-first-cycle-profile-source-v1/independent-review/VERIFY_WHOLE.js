async function reviewWhole(I,H,G,R,fetchTree){
 const checks=[],check=(check,ok,detail)=>{if(!ok)throw Error(check);checks.push({check,result:"PASS",detail});};
 const p=I.packet,c=I.commit,parent=I.parent,files=p.ordinary_payloads.flatMap(x=>[x.path,...x.additional_paths].map(path=>({path,mode:"100644",type:"blob",sha:x.pin.git_blob})));
 files.push({path:p.checkpoint+"/SOURCE_PACKET.json",mode:"100644",type:"blob",sha:I.packet_pin.git_blob});
 const expected=new Map(files.map(x=>[x.path,x])),seen=new Set(),nodes=[],adds=[];
 const canon=t=>(t.tree||t.entries).map(({path,mode,type,sha})=>({path,mode,type,sha})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);
 check("candidate exact sole parent",R.eq(c.parents.map(x=>x.sha),[p.sole_parent]),{candidate:c.sha,parents:c.parents.map(x=>x.sha)});
 check("candidate exact tree",c.tree.sha===I.tree,{tree:c.tree.sha});
 check("parent exact tree",parent.tree.sha===p.parent_tree,{tree:parent.tree.sha});
 check("expected25 unique additions",expected.size===25&&files.length===25,{count:files.length});
 async function get(sha){const t=await fetchTree(sha);check("complete canonical fresh node "+sha,t.sha===sha&&t.truncated===false&&G.treeHash(t.tree)===sha,{sha,count:t.tree.length});return t;}
 async function walk(ns,ps,path){
  const rr=await Promise.allSettled([get(ns),ps?get(ps):Promise.resolve(null)]);for(const r of rr)if(r.status!=="fulfilled")throw r.reason;
  const n=rr[0].value,p=rr[1].value,nm=new Map(n.tree.map(e=>[e.path,e])),pm=new Map((p?.tree||[]).map(e=>[e.path,e]));
  nodes.push({path,parent:p?{sha:p.sha,entries:canon(p)}:null,candidate:{sha:n.sha,entries:canon(n)}});
  let same=0;for(const [k,e]of pm){const f=nm.get(k);if(!f)throw Error("deleted "+path+"/"+k);if(e.sha===f.sha&&e.mode===f.mode&&e.type===f.type){same++;continue;}if(e.type!=="tree"||f.type!=="tree"||e.mode!==f.mode)throw Error("overwritten "+path+"/"+k);}
  check("all parent entries retained "+(path||"/"),true,{same,parent_count:pm.size,new_count:nm.size});
  const children=[];
  for(const[k,e]of nm){const old=pm.get(k),full=path?path+"/"+k:k;if(old&&old.sha===e.sha&&old.mode===e.mode&&old.type===e.type)continue;
   if(e.type==="tree"){check("changed directory serves declared additions "+full,[...expected.keys()].some(x=>x.startsWith(full+"/")),{new:e.sha,parent:old?.sha||null});children.push([e.sha,old?.sha||null,full]);}
   else {const ex=expected.get(full),actual={path:full,mode:e.mode,type:e.type,sha:e.sha};check("exact new leaf "+full,!old&&!!ex&&R.eq(actual,ex),{actual,old:old||null});seen.add(full);adds.push(actual);}
  }
  for(const ch of children)await walk(...ch);
 }
 await walk(I.tree,p.parent_tree,"");
 check("all and only25 new leaves",R.eq([...seen].sort(),[...expected.keys()].sort()),{count:seen.size});
 check("ten changed directories",nodes.length===10,{count:nodes.length});
 check("author/inventory complete files exact",R.eq(I.author_whole.files,I.inventory.complete_candidate_additions),{records:I.author_whole.files.length});
 for(const n of nodes){const a=I.author_whole.canonical_nodes.find(x=>x.path===n.path),ap=a?.parent?.exists?a.parent:null;
  check("author full node equals fresh "+(n.path||"/"),!!a&&R.eq(n.candidate.entries,canon(a.candidate))&&R.eq(n.parent?.entries||null,ap?canon(ap):null),{path:n.path,candidate:n.candidate.sha,parent:n.parent?.sha||null});
  check("author candidate canonical hash "+(n.path||"/"),G.treeHash(a.candidate.entries)===n.candidate.sha,{sha:n.candidate.sha});
 }
 return {schema:"e8-late-first-cycle-independent-fresh-whole-tree-v1",status:"PASS_COMPLETE_ADDITIVE_TREE",candidate:c,sole_parent:parent,source_packet:I.packet_pin,additions:adds.sort((a,b)=>a.path.localeCompare(b.path)),addition_count:adds.length,changed_node_count:nodes.length,complete_nodes:nodes,check_count:checks.length,checks,overwrites:[],deleted_paths:[],unlisted_changes:[],ref_writes:0};
}