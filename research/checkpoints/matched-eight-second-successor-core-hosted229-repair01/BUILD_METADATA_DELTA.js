function makeWholeDocumentDelta(id,beforePath,afterPath,beforeText,afterText,H){
 const before=JSON.parse(beforeText),after=JSON.parse(afterText),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ops=[];
 for(const key of [...new Set([...Object.keys(before),...Object.keys(after)])]){
  if(!Object.prototype.hasOwnProperty.call(before,key))ops.push({kind:"add",key,after:after[key]});
  else if(!Object.prototype.hasOwnProperty.call(after,key))ops.push({kind:"remove",key,before:before[key]});
  else if(!same(before[key],after[key]))ops.push({kind:"replace",key,before:before[key],after:after[key]});
 }
 function apply(o,rev){o=JSON.parse(JSON.stringify(o));for(const op of rev?[...ops].reverse():ops){
 const kind=rev?(op.kind==="add"?"remove":op.kind==="remove"?"add":op.kind):op.kind,pre=rev?op.after:op.before,post=rev?op.before:op.after;
 if(kind==="add"){if(Object.prototype.hasOwnProperty.call(o,op.key))throw Error("existing key "+op.key);o[op.key]=post;}
 else {if(!same(o[op.key],pre))throw Error("preimage "+op.key);if(kind==="remove")delete o[op.key];else o[op.key]=post;}
 }const ordered={};for(const k of Object.keys(rev?before:after))ordered[k]=o[k];return JSON.stringify(ordered,null,2)+"\n";}
 if(apply(before,false)!==afterText||apply(after,true)!==beforeText)throw Error("whole inverse "+id);
 return {id,before_path:beforePath,after_path:afterPath,before_pin:H.fingerprint(beforeText),after_pin:H.fingerprint(afterText),before_key_order:Object.keys(before),after_key_order:Object.keys(after),operations:ops,whole_forward:true,whole_inverse:true};
}
return {makeWholeDocumentDelta};
