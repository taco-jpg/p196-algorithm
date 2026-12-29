return function(H,R,store,load){
 const virtual=new Map();for(const scope of ["Main29","Main30"])for(const p of load(scope+":overlay").raw_pairs)virtual.set(p.after,{entries:p.after_entries,basis:scope+" computed overlay"});
 async function getTree(sha){if(virtual.has(sha))return virtual.get(sha);const p=await R.get("tree",sha);return {entries:p.parsed.tree.map(R.tuple),basis:"complete immutable raw Git tree",provider_identity:p.identity};}
 async function lookup(path,root=load("Main30:overlay").after_tree){
  let sha=root,entry=null;const chain=[];const bits=path.split("/");
  for(let i=0;i<bits.length;i++){const d=await getTree(sha);entry=d.entries.find(e=>e.path===bits[i])||null;chain.push({directory:bits.slice(0,i).join("/"),tree:sha,entry,...d});if(!entry||i<bits.length-1&&entry.type!=="tree"){entry=null;break;}if(i<bits.length-1)sha=entry.sha;}
  const value={root,path,entry,complete_chain:chain};store("Main31:lookup:"+root+":"+path,value);return value;
 }
 return {getTree,lookup};
}