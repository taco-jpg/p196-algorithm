function gitTreeIdentity(entries,H){
 const normalized=entries.map(e=>{if(!e||typeof e.path!=="string"||e.path.includes("/")||e.path.includes("\0")||!e.path||!/^[0-9a-f]{40}$/.test(e.sha)||!["blob","tree","commit"].includes(e.type))throw Error("Invalid complete tree entry");const mode=e.type==="tree"?"40000":e.mode;if(!/^(40000|100644|100755|120000|160000)$/.test(mode))throw Error("Unsupported Git mode");return{...e,mode,sort:H.utf8Bytes(e.path+(e.type==="tree"?"/":""))};});
 normalized.sort((a,b)=>{for(let i=0;i<Math.min(a.sort.length,b.sort.length);i++)if(a.sort[i]!==b.sort[i])return a.sort[i]-b.sort[i];return a.sort.length-b.sort.length;});
 const bytes=[];for(const e of normalized){bytes.push(...H.utf8Bytes(e.mode+" "+e.path+"\0"));for(let i=0;i<40;i+=2)bytes.push(parseInt(e.sha.slice(i,i+2),16));}
 return H.sha1Bytes(H.utf8Bytes("tree "+bytes.length+"\0").concat(bytes));
}
async function exactAdditiveTreeRoot(root,leaves,getTree,H){
 const trie={children:new Map(),leaf:null};
 for(const leaf of leaves){let n=trie;for(const part of leaf.path.split("/")){if(n.leaf)throw Error("Leaf/directory conflict");if(!n.children.has(part))n.children.set(part,{children:new Map(),leaf:null});n=n.children.get(part);}if(n.leaf||n.children.size)throw Error("Duplicate or conflicting leaf");n.leaf=leaf;}
 async function add(sha,node){
  const original=sha?await getTree(sha):[];
  if(sha&&gitTreeIdentity(original,H)!==sha)throw Error("Original full Git tree identity differs");
  const next=original.map(e=>({...e}));
  for(const [name,child] of node.children){
   const i=next.findIndex(e=>e.path===name);
   if(child.leaf){if(i>=0)throw Error("Leaf destination exists");next.push({path:name,mode:child.leaf.mode,type:"blob",sha:child.leaf.sha});}
   else{if(i>=0&&next[i].type!=="tree")throw Error("Intermediate path is not a tree");const hash=await add(i>=0?next[i].sha:null,child);const e={path:name,mode:"040000",type:"tree",sha:hash};if(i>=0)next[i]=e;else next.push(e);}
  }
  const hash=gitTreeIdentity(next,H);getTree.save(hash,next);return hash;
 }
 return add(root,trie);
}
