return function(H,T,tools,store,load,R){
 const NS="r43:incoming132", old="ULI:A946";
 const sk=k=>k.startsWith(old)?NS+k.slice(old.length):k;
 const put=(k,v)=>store(sk(k),v),get=k=>load(sk(k));
 const base=new Function(load("r43:incoming210-split-helper-io").body)()(tools,H,put,get);
 const I={...base,blob:async pin=>{
   const raw=await base.blob(pin,true);
   if(!load(NS+":validated-pack:"+pin.git_blob)){
     const q=JSON.parse(raw);
     if(q.schema==="p196.complete-original-tree-providers.v1"){
       for(const r of q.records){const p=JSON.parse(r.complete_provider_utf8),h=H.pin(r.complete_provider_utf8);
         if(h.git_blob!==r.identity.git_blob||h.bytes!==r.identity.bytes||h.sha256!==r.identity.sha256||p.sha!==r.sha||p.truncated!==false||T(H,p.tree).sha!==r.sha)throw Error("ROOT_COMPLETE_PACK:"+r.sha);}
       store(NS+":validated-pack:"+pin.git_blob,true);
     }
   }
   return raw;
 },publish:async(role,raw)=>{
   const pin=await base.publish(role,raw);
   R(load,store,[{path:"incoming132/collection/"+role,identity:pin,scope:"Exact new132-stage collection; reused provider locators are revalidated on use, no prior stage completion imported."}]);
   return pin;
 }};
 const C=new Function(load("r43:incoming210-split-helper-collector").body)()(H,T,I,put,get);
 return{C,I,NS};
};