function buildGitTree(rows,H){
 const root={children:{}};
 for(const row of rows){const parts=row.path.split("/");let n=root;for(let i=0;i<parts.length-1;i++){const k=parts[i];if(n.children[k]?.type==="blob")throw Error("path collision");n.children[k]??={children:{}};n=n.children[k];}const leaf=parts.at(-1);if(n.children[leaf])throw Error("duplicate path "+row.path);n.children[leaf]={type:"blob",sha:row.git_blob_sha1,mode:row.mode,bytes:row.bytes};}
 const trees=[];
 function walk(n,path){const entries=[];for(const [name,child] of Object.entries(n.children)){if(child.type==="blob")entries.push({name,type:"blob",sha:child.sha,mode:child.mode,size:child.bytes});else{const sub=walk(child,path?path+"/"+name:name);entries.push({name,type:"tree",sha:sub,mode:"040000"});}}
 entries.sort((a,b)=>{const x=a.name+(a.type==="tree"?"/":""),y=b.name+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});let bytes=[];for(const e of entries){bytes.push(...H.utf8((e.type==="tree"?"40000":e.mode)+" "+e.name+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
 const sha=H.sha1bytes(H.utf8("tree "+bytes.length+"\0").concat(bytes));trees.push({path,sha,entries:entries.map(e=>({...e,path:path?path+"/"+e.name:e.name}))});return sha;}
 const sha=walk(root,"");return{sha,trees,blob_count:rows.length,tree_count:trees.length};
}
function hashEntries(entries,H){const sorted=entries.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});let b=[];for(const e of sorted){const mode=e.type==="tree"?"40000":e.mode;b.push(...H.utf8(mode+" "+e.path+"\0"));for(let i=0;i<40;i+=2)b.push(parseInt(e.sha.slice(i,i+2),16));}return H.sha1bytes(H.utf8("tree "+b.length+"\0").concat(b));}
