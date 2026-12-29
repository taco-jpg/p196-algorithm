
return function(H){
 const J=JSON.stringify,checks=[];
 const ck=(check,pass)=>{checks.push({check,pass:!!pass});if(!pass)throw Object.assign(new Error(check),{checks});};
 const clone=x=>JSON.parse(J(x)),equal=(a,b)=>J(a)===J(b),sameBytes=(a,b)=>a.length===b.length&&a.every((x,i)=>x===b[i]);
 const join=(a,b,c)=>{const z=new Uint8Array(a.length+b.length+c.length);z.set(a);z.set(b,a.length);z.set(c,a.length+b.length);return z;};
 const canonicalPin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
 function verifyPair(pair){
  ck(pair.role+"/whole-before-identity",equal(canonicalPin(H.pin(pair.before.complete_utf8)),canonicalPin(pair.before.identity)));
  ck(pair.role+"/whole-after-identity",equal(canonicalPin(H.pin(pair.after.complete_utf8)),canonicalPin(pair.after.identity)));
  for(const [direction,source,target]of [["forward",pair.before.complete_utf8,pair.after.complete_utf8],["inverse",pair.after.complete_utf8,pair.before.complete_utf8]]){
   let current=H.utf8(source);
   for(const [i,h]of pair[direction].entries()){
    const old=H.utf8(h.before),next=H.utf8(h.after);
    ck(pair.role+"/"+direction+"/"+i+"/preimage",Number.isSafeInteger(h.offset_utf8)&&h.offset_utf8>=0&&sameBytes(current.slice(h.offset_utf8,h.offset_utf8+old.length),old));
    current=join(current.slice(0,h.offset_utf8),next,current.slice(h.offset_utf8+old.length));
   }
   ck(pair.role+"/"+direction+"/complete",sameBytes(current,H.utf8(target)));
  }
  return pair;
 }
 function edit(raw,role){
  ck(role+"/compact-canonical-before",J(JSON.parse(raw))+"\n"===raw);
  const initial=raw,forward=[];
  function get(obj,path){let x=obj;for(const p of path)x=x[p];return x;}
  function position(obj,path,start=0){
   if(path.length===0)return start;
   ck(role+"/existing-object/"+path.join("/"),obj&&typeof obj==="object"&&!Array.isArray(obj));
   let at=start+1;
   for(const key of Object.keys(obj)){const prefix=J(key).length+1;if(key===path[0])return position(obj[key],path.slice(1),at+prefix);at+=prefix+J(obj[key]).length+1;}
   throw Error("Missing exact JSON path "+path.join("/"));
  }
  return{
   replace(path,value){
    const obj=JSON.parse(raw),old=J(get(obj,path)),next=J(value);
    if(old===next)return;
    const offset=position(obj,path);ck(role+"/exact-value/"+path.join("/"),raw.slice(offset,offset+old.length)===old);
    forward.push({path:"/"+path.join("/"),offset_utf8:H.utf8(raw.slice(0,offset)).length,before:old,after:next});
    raw=raw.slice(0,offset)+next+raw.slice(offset+old.length);
   },
   append(key,value){
    ck(role+"/new-field/"+key,!Object.hasOwn(JSON.parse(raw),key)&&raw.endsWith("}\n"));
    const offset=raw.length-2,next=","+J(key)+":"+J(value);
    forward.push({path:"/"+key,offset_utf8:H.utf8(raw.slice(0,offset)).length,before:"",after:next});
    raw=raw.slice(0,offset)+next+raw.slice(offset);
   },
   finish(){
    const inverse=[...forward].reverse().map(h=>({...h,before:h.after,after:h.before}));
    return verifyPair({role,unit:"UTF8 bytes; sequential exact JSON value edits",before:{identity:H.pin(initial),complete_utf8:initial},after:{identity:H.pin(raw),complete_utf8:raw},forward,inverse});
   }
  };
 }
 function wholePair(role,before,after){return verifyPair({role,unit:"UTF8 bytes; complete metadata replacement with whole inverse",before:{identity:H.pin(before),complete_utf8:before},after:{identity:H.pin(after),complete_utf8:after},forward:[{offset_utf8:0,before,after}],inverse:[{offset_utf8:0,before:after,after:before}]});}
 return {J,clone,equal,ck,checks,edit,verifyPair,wholePair,canonicalPin};
};