function exactStructuredDelta(before,after,path=[]){
  if(JSON.stringify(before)===JSON.stringify(after))return [];
  if(Array.isArray(before)&&Array.isArray(after)&&before.length===after.length)return before.flatMap((v,i)=>exactStructuredDelta(v,after[i],path.concat(i)));
  if(before&&after&&!Array.isArray(before)&&!Array.isArray(after)&&typeof before==="object"&&typeof after==="object"){
    const bk=Object.keys(before),ak=Object.keys(after);
    if(bk.every((k,i)=>ak[i]===k)){
      const out=bk.flatMap(k=>exactStructuredDelta(before[k],after[k],path.concat(k)));
      for(const k of ak.slice(bk.length))out.push({path:path.concat(k),before_present:false,after_present:true,after:after[k]});
      return out;
    }
  }
  return [{path,before_present:true,after_present:true,before,after}];
}
function applyExactStructuredDelta(raw,ops,direction){
  const forward=direction==="forward";let doc=JSON.parse(raw);
  for(const op of (forward?ops:[...ops].reverse())){
    const from=forward?"before":"after",to=forward?"after":"before";
    if(op.path.length===0){
      if(JSON.stringify(doc)!==JSON.stringify(op[from]))throw Error("root precondition");
      doc=JSON.parse(JSON.stringify(op[to]));continue;
    }
    let parent=doc;for(const k of op.path.slice(0,-1))parent=parent[k];
    const key=op.path.at(-1),present=Object.prototype.hasOwnProperty.call(parent,key);
    if(present!==op[from+"_present"]||(present&&JSON.stringify(parent[key])!==JSON.stringify(op[from])))throw Error("leaf precondition "+JSON.stringify(op.path));
    if(op[to+"_present"])parent[key]=JSON.parse(JSON.stringify(op[to]));else delete parent[key];
  }
  return JSON.stringify(doc,null,2)+"\n";
}
