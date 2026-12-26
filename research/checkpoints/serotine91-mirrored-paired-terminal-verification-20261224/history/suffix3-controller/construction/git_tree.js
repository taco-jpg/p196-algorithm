function computeGitTrees(filePins){
 const root={files:new Map(),dirs:new Map()};
 for(const [path,pin] of Object.entries(filePins)){
   const parts=path.split("/");
   if(!path||parts.some(p=>!p||p==="."||p===".."||p.includes("\0"))||!/^[a-f0-9]{40}$/.test(pin.git_blob))throw Error("Invalid payload leaf "+path);
   let node=root;
   for(const part of parts.slice(0,-1)){if(node.files.has(part))throw Error("File/directory conflict");if(!node.dirs.has(part))node.dirs.set(part,{files:new Map(),dirs:new Map()});node=node.dirs.get(part);}
   const last=parts.at(-1);if(node.files.has(last)||node.dirs.has(last))throw Error("Duplicate or conflicting payload path");node.files.set(last,pin);
 }
 const trees={};
 function visit(node,path){
   const entries=[];
   for(const [name,pin] of node.files)entries.push({name,mode:"100644",type:"blob",sha:pin.git_blob,size:pin.bytes});
   for(const [name,child] of node.dirs)entries.push({name,mode:"40000",type:"tree",sha:visit(child,path?path+"/"+name:name).sha});
   entries.sort((a,b)=>{const aa=utf8(a.name+(a.type==="tree"?"/":"")),bb=utf8(b.name+(b.type==="tree"?"/":""));for(let i=0;i<Math.min(aa.length,bb.length);i++)if(aa[i]!==bb[i])return aa[i]-bb[i];return aa.length-bb.length;});
   const chunks=entries.map(e=>{const head=utf8(e.mode+" "+e.name+"\0"),out=new Uint8Array(head.length+20);out.set(head);for(let i=0;i<20;i++)out[head.length+i]=parseInt(e.sha.slice(2*i,2*i+2),16);return out;});
   const size=chunks.reduce((s,b)=>s+b.length,0),body=new Uint8Array(size);let off=0;for(const b of chunks){body.set(b,off);off+=b.length;}
   const header=utf8("tree "+body.length+"\0"),all=new Uint8Array(header.length+body.length);all.set(header);all.set(body,header.length);
   const record={sha:sha1(all),bytes:body.length,entries};trees[path]=record;return record;
 }
 return{root:visit(root,"").sha,trees};
}
