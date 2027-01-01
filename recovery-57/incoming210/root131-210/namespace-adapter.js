return function(H,T,tools,store,load,R){
 const NS="r43:incoming210-root131", old="ULI:A946";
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
   R(load,store,[{path:"incoming210/root131-210/"+role,identity:pin,scope:"Exact disjoint incoming stage131–210 collection; complete provider packs or whole stage/checker records, no current formal acceptance."}]);
   return pin;
 }};
 const C=new Function(load("r43:incoming210-split-helper-collector").body)()(H,T,I,put,get);
 return{C,I,NS};
};