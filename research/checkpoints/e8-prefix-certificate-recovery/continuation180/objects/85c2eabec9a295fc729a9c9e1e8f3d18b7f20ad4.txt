function(trees,targets,root){
const miss=new Map(),errors=[],leaves=[];
for(const r of targets){let sha=root,parts=r.path.split("/"),path="",chain=[];for(let j=0;j<parts.length;j++){
 const t=trees[sha];if(!t){miss.set(sha,{sha,path});break;}
 const e=t.tree.find(x=>x.path===parts[j]);if(!e){errors.push({path:r.path,at:path,missing:parts[j]});break;}
 chain.push({directory:path,tree:sha,entry:e});
 if(j===parts.length-1){if(e.type!=="blob"||e.mode!=="100644"||e.sha!==r.git_blob||e.size!==r.bytes)errors.push({path:r.path,expected:r,actual:e});else leaves.push({path:r.path,mode:e.mode,type:e.type,git_blob:e.sha,bytes:e.size,opaque:r.opaque,chain});}
 else{if(e.type!=="tree"){errors.push({path:r.path,at:path,entry:e});break;}sha=e.sha;path+=(path?"/":"")+parts[j];}
}}
return{missing:[...miss.values()],errors,leaves};}