function exactJsonMetadataInverse(beforeText,afterText,G){
 const serialize=x=>JSON.stringify(x,null,2)+"\n",clone=x=>JSON.parse(JSON.stringify(x));
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),groups=[];
 if(serialize(before)!==beforeText||serialize(after)!==afterText)throw Error("Exact JSON serialization required");
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),plain=x=>x!==null&&typeof x==="object"&&!Array.isArray(x);
 function walk(a,b,path){
  if(eq(a,b))return;
  if(plain(a)&&plain(b)){
   const ka=Object.keys(a),kb=Object.keys(b);
   if(eq(ka,kb)){for(const key of ka)walk(a[key],b[key],path.concat(key));return;}
   if(ka.every((k,i)=>kb[i]===k)&&kb.length>ka.length){for(const key of ka)walk(a[key],b[key],path.concat(key));for(const key of kb.slice(ka.length))groups.push({path:path.concat(key),before_exists:false,before:null,after:clone(b[key])});return;}
  }
  if(Array.isArray(a)&&Array.isArray(b)&&a.length===b.length){for(let i=0;i<a.length;i++)walk(a[i],b[i],path.concat(i));return;}
  groups.push({path,before_exists:true,before:clone(a),after:clone(b)});
 }
 walk(before,after,[]);
 function apply(doc,reverse){let result=clone(doc);for(const row of reverse?groups.slice().reverse():groups){
  if(row.path.length===0){if(!eq(result,reverse?row.after:row.before))throw Error("Root precondition");result=clone(reverse?row.before:row.after);continue;}
  const keys=row.path.slice(),last=keys.pop();let at=result;for(const key of keys)at=at[key];
  if(reverse){if(!eq(at[last],row.after))throw Error("Reverse precondition");if(row.before_exists)at[last]=clone(row.before);else delete at[last];}
  else{if(Object.prototype.hasOwnProperty.call(at,last)!==row.before_exists||(row.before_exists&&!eq(at[last],row.before)))throw Error("Forward precondition");at[last]=clone(row.after);}
 }return result;}
 if(serialize(apply(before,false))!==afterText||serialize(apply(after,true))!==beforeText)throw Error("Whole metadata inverse mismatch");
 return {before:G.textPin(beforeText),after:G.textPin(afterText),serialization:"JSON.stringify(value,null,2) plus LF, exact key insertion order",groups,whole_forward_exact:true,whole_reverse_exact:true};
}