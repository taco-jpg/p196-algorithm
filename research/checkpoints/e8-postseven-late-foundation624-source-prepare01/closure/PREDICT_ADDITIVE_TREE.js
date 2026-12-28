async function predictAdditive(root, edits, getTree, treeHash){
const trie={children:{}};for(const e of edits){const parts=e.path.split("/");let q=trie;for(const name of parts){q.children[name]??={children:{}};q=q.children[name];}if(q.leaf||Object.keys(q.children).length)throw Error("Overlapping edit "+e.path);q.leaf=e;}
const nodes=[];
async function walk(oldSha,q,path){
const old=oldSha?await getTree(oldSha):null;const entries=new Map((old?old.tree:[]).map(x=>[x.path,{path:x.path,mode:x.mode,type:x.type,sha:x.sha}]));
for(const [name,child]of Object.entries(q.children)){
const previous=entries.get(name);if(child.leaf){if(previous)throw Error("Overwrite forbidden "+path+"/"+name);entries.set(name,{path:name,mode:child.leaf.mode,type:child.leaf.type,sha:child.leaf.sha});}
else{if(previous&&previous.type!=="tree")throw Error("Non-tree parent");const next=await walk(previous?.sha,child,path?path+"/"+name:name);entries.set(name,{path:name,mode:"040000",type:"tree",sha:next});}}
const list=Array.from(entries.values()).sort((a,b)=>{const aa=a.path+(a.type==="tree"?"/":""),bb=b.path+(b.type==="tree"?"/":"");return aa<bb?-1:aa>bb?1:0;});
const sha=treeHash(list);nodes.push({path,old_tree:oldSha||null,new_tree:sha,complete_entries:list});return sha;
}
const tree=await walk(root,trie,"");return {tree,nodes};
}