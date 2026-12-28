function exactMetadataDelta(beforeText,afterText){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),groups=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function walk(a,b,path){
  if(same(a,b))return;
  if(a&&b&&typeof a==="object"&&typeof b==="object"&&!Array.isArray(a)&&!Array.isArray(b)){
   for(const k of Object.keys(a))if(!Object.prototype.hasOwnProperty.call(b,k))groups.push({path:path.concat(k),before_present:true,before:a[k],after_present:false});
   for(const k of Object.keys(b))if(!Object.prototype.hasOwnProperty.call(a,k))groups.push({path:path.concat(k),before_present:false,after_present:true,after:b[k]});else walk(a[k],b[k],path.concat(k));
  }else groups.push({path,before_present:true,before:a,after_present:true,after:b});
 }
 walk(before,after,[]);
 function apply(text,reverse){
  const obj=JSON.parse(text),gs=reverse?groups.slice().reverse():groups;
  for(const g of gs){
   const expectedPresent=reverse?g.after_present:g.before_present,expected=reverse?g.after:g.before,nextPresent=reverse?g.before_present:g.after_present,next=reverse?g.before:g.after;
   let parent=obj;for(const k of g.path.slice(0,-1))parent=parent[k];const key=g.path[g.path.length-1];
   if(Object.prototype.hasOwnProperty.call(parent,key)!==expectedPresent||(expectedPresent&&!same(parent[key],expected)))throw Error("metadata path precondition "+g.path.join("."));
   if(nextPresent)parent[key]=JSON.parse(JSON.stringify(next));else delete parent[key];
  }
  return JSON.stringify(obj,null,2)+"\n";
 }
 const forward=apply(beforeText,false),reverse=apply(afterText,true);
 if(forward!==afterText||reverse!==beforeText)throw Error("whole metadata inverse mismatch");
 return{groups,whole_forward_exact:true,whole_reverse_exact:true};
}
