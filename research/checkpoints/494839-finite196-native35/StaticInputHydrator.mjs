function hydrateNative35StaticInput(map,documents,H){
 const eq=H.equal,must=(v,s)=>{if(!v)throw Error(s)},d={};
 must(Object.keys(documents).length===Object.keys(map.documents).length,"All exact input wrappers");
 for(const [k,x]of Object.entries(map.documents)){const w=documents[k];must(w&&eq(w.pin,x.pin)&&eq(H.textPin(w.raw),x.pin),"Whole input "+k);if(x.format==="json")must(eq(JSON.parse(w.raw),w.data),"Exact JSON input "+k);}
 for(const k of map.top_level_keys)d[k]=documents[k];
 Object.assign(d,map.scalars);
 d.targets=map.target_documents.map(row=>{const t={};for(const[k,v]of Object.entries(row))if(k.endsWith("_document"))t[k.slice(0,-9)]=documents[v];else t[k]=v;return t;});
 d.closures=Object.fromEntries(Object.entries(map.closure_documents).map(([k,v])=>[k,documents[v]]));
 d.metadata_adjuncts=map.metadata_adjunct_documents.map(k=>documents[k]);
 return d;
}
