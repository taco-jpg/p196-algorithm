async function collectFifthCandidateMetadata(packet,candidate,parent,baseline,getTree){
 const tidy=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})});
 const edits=packet.members.map(m=>({path:m.path,mode:"100644",type:"blob",sha:m.pin.git_blob,size:m.pin.bytes,role:m.role}));
 const packetPin=eval(load("n2_GSource")).textPin(load("fifthpeer_packet").text);
 edits.push({path:packet.checkpoint+"/AUTHOR_PACKET.json",mode:"100644",type:"blob",sha:packetPin.git_blob,size:packetPin.bytes,role:"packet"});
 for(const a of packet.existing_opaque_aliases)edits.push({path:a.path,mode:"100644",type:"blob",sha:a.pin.git_blob,size:a.pin.bytes,role:"opaque_source_alias"});
 for(const a of packet.audited_original_subtrees)edits.push({path:a.path,mode:"040000",type:"tree",sha:a.tree,role:"audited_original_subtree"});
 const trie={children:{}};
 for(const e of edits){let n=trie;for(const part of e.path.split("/")){n.children[part]??={children:{}};n=n.children[part];}if(n.edit||Object.keys(n.children).length)throw Error("Overlapping edit");n.edit=e;}
 const nodes=[],checks=[];const check=(name,pass,detail={})=>checks.push({name,pass:Boolean(pass),...detail});
 const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v,eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const sorted=es=>es.map(tidy).sort((a,b)=>a.path.localeCompare(b.path));
 async function walk(n,path,beforeSha,afterSha){
  const out=await Promise.allSettled([beforeSha?getTree(beforeSha):Promise.resolve({sha:null,tree:[],truncated:false}),getTree(afterSha)]);
  for(const r of out)if(r.status==="rejected")throw r.reason;
  const before=out[0].value,after=out[1].value,old=new Map(before.tree.map(e=>[e.path,tidy(e)])),now=new Map(after.tree.map(e=>[e.path,tidy(e)])),expected=new Map(old);
  const rows=await Promise.allSettled(Object.entries(n.children).map(async([name,child])=>{
   const p=path?path+"/"+name:name,ob=old.get(name),nb=now.get(name);
   if(child.edit){check("additive_absent:"+p,!ob);const e=tidy({...child.edit,path:name});check("exact_new_leaf:"+p,eq(nb,e));return{name,e};}
   check("directory_type:"+p,nb?.type==="tree"&&(!ob||ob.type==="tree"));
   if(!nb||nb.type!=="tree")throw Error("Missing directory "+p);
   await walk(child,p,ob?.sha||null,nb.sha);return{name,e:{path:name,mode:"040000",type:"tree",sha:nb.sha}};
  }));
  for(const r of rows){if(r.status==="rejected")throw r.reason;expected.set(r.value.name,r.value.e);}
  check("complete_overlay:"+path,eq(sorted([...expected.values()]),sorted(after.tree)));
  nodes.push({path,before,after});return after.sha;
 }
 await walk(trie,"",parent.tree.sha,candidate.tree.sha);
 check("fixed_parent",parent.sha===packet.fixed_parent.commit&&parent.tree.sha===packet.fixed_parent.tree);
 check("sole_parent",candidate.parents.length===1&&candidate.parents[0].sha===parent.sha);
 check("expected18_nodes",nodes.length===18);
 check("expected66ordinary",edits.filter(e=>e.type==="blob"&&e.role!=="opaque_source_alias").length===66);
 check("one_opaque_and_one_original_tree",edits.filter(e=>e.role==="opaque_source_alias").length===1&&edits.filter(e=>e.type==="tree").length===1);
 return{schema:"e8-phase-nine-fifth-native01-peer-candidate-metadata-v1",candidate,parent,baseline,packet_pin:packetPin,edits,nodes,checks,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,original_body_reads:0,opaque_reads:0,refs:0};
}
