return async function(root,path,U){
 const names=path.split("/");let sha=root,p="";const chain=[];
 for(let i=0;i<names.length;i++){
  const r=await U.rest("trees",sha),entry=r.doc.tree.find(e=>e.path===names[i])??null;
  chain.push({path:p,sha,entry});
  if(!entry)return {path,root,entry:null,first_absent_component:names.slice(0,i+1).join("/"),chain};
  if(i===names.length-1)return {path,root,entry,chain};
  if(entry.type!=="tree")throw Error("non-directory path "+path);
  p=p?p+"/"+names[i]:names[i];sha=entry.sha;
 }
};