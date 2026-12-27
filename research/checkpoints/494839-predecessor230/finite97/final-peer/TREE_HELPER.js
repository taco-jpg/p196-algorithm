function gitTreeTools(H) {
 const canon=es=>es.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha})).sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 function hash(es){
  const tree=canon(es),parts=tree.map(e=>{const n=H.utf8((e.type==="tree"?"40000":e.mode)+" "+e.path+"\0"),p=new Uint8Array(n.length+20);p.set(n);for(let i=0;i<20;i++)p[n.length+i]=parseInt(e.sha.slice(2*i,2*i+2),16);return p;});
  const size=parts.reduce((a,p)=>a+p.length,0),h=H.utf8("tree "+size+"\0"),all=new Uint8Array(h.length+size);all.set(h);let at=h.length;for(const p of parts){all.set(p,at);at+=p.length;}return {sha:H.sha1Bytes(all),bytes:size,tree};
 }
 function owned(files){
  const dirs=new Map([["",[]]]);for(const [path,p] of Object.entries(files)){const parts=path.split("/");let dir="";for(let i=0;i<parts.length-1;i++){dir=dir?dir+"/"+parts[i]:parts[i];if(!dirs.has(dir))dirs.set(dir,[]);}dirs.get(dir).push({path:parts.at(-1),mode:"100644",type:"blob",sha:p.git_blob});}
  const out={};for(const d of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length)){const r=hash(dirs.get(d));out[d]=r;if(d){const x=d.lastIndexOf("/"),parent=x<0?"":d.slice(0,x),name=x<0?d:d.slice(x+1);dirs.get(parent).push({path:name,mode:"040000",type:"tree",sha:r.sha});}}return out;
 }
 const replace=(es,path,type,sha)=>hash(es.filter(x=>x.path!==path).concat([{path,mode:type==="tree"?"040000":"100644",type,sha}]));
 function ancestors(plan){
  const out={};for(const a of plan.ancestor_boundaries){let r;
   if(a.path==="research/checkpoints")r=replace(a.before.tree,plan.owned_prefix.split("/").at(-1),"tree",plan.owned_tree);
   else if(a.path==="research")r=replace(a.before.tree,"checkpoints","tree",out["research/checkpoints"].sha);
   else if(a.path===".github/workflows")r=replace(a.before.tree,plan.actual_workflow.path.split("/").at(-1),"blob",(plan.actual_workflow.after??plan.actual_workflow.pin).git_blob);
   else if(a.path===".github")r=replace(a.before.tree,"workflows","tree",out[".github/workflows"].sha);
   else if(a.path==="")r=replace(replace(a.before.tree,"research","tree",out.research.sha).tree,".github","tree",out[".github"].sha);
   else throw Error("Unexpected ancestor "+a.path);out[a.path]=r;
  }return out;
 }
 function lookup(trees,root,path){let sha=root;const parts=path.split("/");for(let i=0;i<parts.length;i++){const t=trees[sha];if(!t)return null;const e=t.tree.find(e=>e.path===parts[i]);if(!e)return null;if(i===parts.length-1)return e;if(e.type!=="tree")return null;sha=e.sha;}return null;}
 return {canon,hash,owned,replace,ancestors,lookup};
}
