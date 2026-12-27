function rebuildOwnedTree(leafRows,H,T) {
  const leaves=new Map(), dirs=new Set([""]);
  for(const row of leafRows) {
    const path=row.path, sha=row.sha||row.git_blob;
    if(typeof path!=="string"||!path||path.startsWith("/")||path.split("/").some(x=>!x||x==="."||x==="..")||!/^[0-9a-f]{40}$/.test(sha)||leaves.has(path)) throw Error("invalid or duplicate leaf");
    const mode=row.mode||"100644";
    if(!["100644","100755","120000"].includes(mode)) throw Error("unsupported blob mode");
    leaves.set(path,{path,mode,type:"blob",sha});
    const chunks=path.split("/");chunks.pop();
    while(chunks.length){dirs.add(chunks.join("/"));chunks.pop();}
  }
  const records=new Map();
  const depth=x=>x?x.split("/").length:0;
  const order=[...dirs].sort((a,b)=>depth(b)-depth(a)||(a<b?-1:a>b?1:0));
  for(const dir of order) {
    const prefix=dir?dir+"/":"", entries=[];
    for(const [path,row]of leaves){if(path.startsWith(prefix)&&!path.slice(prefix.length).includes("/"))entries.push({...row,path:path.slice(prefix.length)});}
    for(const child of dirs){if(child!==dir&&child.startsWith(prefix)&&!child.slice(prefix.length).includes("/")){const value=records.get(child);if(!value)throw Error("child order");entries.push({path:child.slice(prefix.length),mode:"040000",type:"tree",sha:value.sha});}}
    const identity=T(entries,H);records.set(dir,{path:dir,...identity});
  }
  return {sha:records.get("").sha,leaf_count:leaves.size,records:[...records.values()]};
}
