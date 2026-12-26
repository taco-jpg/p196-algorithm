function computeGitPayloadTrees(files){
 const root={children:{}};for(const [path,raw]of Object.entries(files)){if(path.startsWith("/")||path.split("/").some(p=>!p||p==="."||p==="..")||path.includes("\\"))throw Error("Unsafe tree path");let n=root;const parts=path.split("/");for(let i=0;i<parts.length-1;i++){const k=parts[i];if(n.children[k]?.blob)throw Error("Tree/file conflict");n=n.children[k]??=( {children:{}} );}const leaf=parts[parts.length-1];if(n.children[leaf])throw Error("Duplicate tree path");n.children[leaf]={blob:gitBlob(utf8(raw)),bytes:utf8(raw).length};}
 const trees={};const digest=(node,path)=>{const entries=Object.entries(node.children).map(([name,v])=>v.blob?{name,type:"blob",sha:v.blob,mode:"100644",size:v.bytes}:{name,type:"tree",sha:digest(v,path?path+"/"+name:name),mode:"040000"});
 entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const body=[];for(const e of entries){body.push(...utf8((e.type==="tree"?"40000":"100644")+" "+e.name+"\0"));for(let i=0;i<40;i+=2)body.push(parseInt(e.sha.slice(i,i+2),16));}
 const sha=sha1([...utf8("tree "+body.length+"\0"),...body]);trees[path]={sha,entries};return sha;};
 const tree=digest(root,"");return {tree,trees};
}
