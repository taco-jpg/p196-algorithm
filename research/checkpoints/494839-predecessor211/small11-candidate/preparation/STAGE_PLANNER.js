function planOwnedStage(files, ownedName, ancestors, H, treeIdentity) {
    const nodes = new Map();
    const get = p => {if(!nodes.has(p))nodes.set(p,new Map());return nodes.get(p);};
    get("");
    for (const file of files) {
        if(!file.path || file.path.startsWith("/") || file.path.split("/").some(p=>!p||p==="."||p===".."))throw Error("unsafe stage path");
        const pieces=file.path.split("/");let dir="";
        for(let i=0;i<pieces.length-1;i++){const next=dir?dir+"/"+pieces[i]:pieces[i];get(dir).set(pieces[i],{path:pieces[i],mode:"040000",type:"tree",child:next});get(next);dir=next;}
        const name=pieces[pieces.length-1];
        if(get(dir).has(name))throw Error("duplicate or overlapping stage path");
        get(dir).set(name,{path:name,mode:"100644",type:"blob",sha:file.git_blob,size:file.bytes});
    }
    const records=[];
    function build(path){
        const entries=[...get(path).values()].map(row=>row.type==="tree"?{path:row.path,mode:"040000",type:"tree",sha:build(row.child)}:row);
        const identity=treeIdentity(entries,H);
        records.push({path,sha:identity.sha,entries:identity.entries});return identity.sha;
    }
    const owned=build("");
    function replace(entries,name,sha,absent=false){
        if(absent?entries.some(x=>x.path===name):!entries.some(x=>x.path===name))throw Error("ancestor shape "+name);
        return entries.filter(x=>x.path!==name).concat([{path:name,mode:"040000",type:"tree",sha}]);
    }
    const checkpoints=treeIdentity(replace(ancestors.checkpoints.tree,ownedName,owned,true),H);
    const research=treeIdentity(replace(ancestors.research.tree,"checkpoints",checkpoints.sha),H);
    const root=treeIdentity(replace(ancestors.root.tree,"research",research.sha),H);
    return {owned_name:ownedName,owned_tree:owned,root_tree:root.sha,trees:records,
        ancestors:[{path:"research/checkpoints",before:ancestors.checkpoints.sha,after:checkpoints.sha,entries:checkpoints.entries},
                   {path:"research",before:ancestors.research.sha,after:research.sha,entries:research.entries},
                   {path:"",before:ancestors.root.sha,after:root.sha,entries:root.entries}],
        files:files.slice(),file_count:files.length};
}
