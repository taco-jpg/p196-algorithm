return function(H,G,cache,root,changes) {
const trace=[],leaves=[];
function patch(sha,items,prefix=""){
 const original=sha?cache[sha].tree:[],selected=original.map(r=>({...r})),groups=new Map();
 for(const row of items){if(!row.path.startsWith(prefix))throw Error("prefix");const relative=row.path.slice(prefix.length),i=relative.indexOf("/"),first=i<0?relative:relative.slice(0,i);if(!first)throw Error("empty");if(!groups.has(first))groups.set(first,[]);groups.get(first).push(row);}
 for(const [name,rows] of groups){const i=selected.findIndex(r=>r.path===name),old=i<0?null:selected[i];
  if(rows.every(r=>r.path===prefix+name)){
   if(rows.length!==1)throw Error("duplicateleaf");const row=rows[0],want=row.old;
   if((old===null)!==(want===null)||old&&(old.mode!==want.mode||old.sha!==want.git_blob))throw Error("exactold:"+row.path);
   const r={path:name,mode:row.mode,type:"blob",sha:row.git_blob};if(i<0)selected.push(r);else selected[i]=r;
   leaves.push({path:row.path,old:want,new:{mode:row.mode,git_blob:row.git_blob}});
  }else{
   if(rows.some(r=>r.path===prefix+name)||old&&old.type!=="tree")throw Error("dircollision");
   const child=patch(old?.sha??null,rows,prefix+name+"/"),r={path:name,mode:"040000",type:"tree",sha:child};
   if(i<0)selected.push(r);else selected[i]=r;
  }
 }
 const pin=G.pinTree(selected);cache[pin.sha]={sha:pin.sha,tree:selected};
 trace.push({path:prefix,old:sha,new:pin.sha,bytes:pin.bytes,sha256:pin.sha256,original_entries:original.length,selected_entries:selected.length});return pin.sha;
}
return {root:patch(root,changes),trace,leaves,cache};
};