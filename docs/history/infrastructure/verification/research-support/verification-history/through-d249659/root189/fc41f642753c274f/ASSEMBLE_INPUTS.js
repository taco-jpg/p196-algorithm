return (function assemble(index,bodies,H){
 const out=JSON.parse(JSON.stringify(index.template));
 const same=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const f of Object.values(out.files)){const raw=bodies[f.pin.git_blob];if(typeof raw!=="string"||!same(H.pin(raw),f.pin))throw Error("Missing or changed exact text input");f.body=raw;}
 const h=out.hash_helper;h.body=bodies[h.pin.git_blob];if(typeof h.body!=="string"||!same(H.pin(h.body),h.pin))throw Error("Hash utility differs");
 const raw=JSON.stringify(out,null,2)+"\n";if(!same(H.pin(raw),index.complete_input_pin))throw Error("Complete input serialization differs");
 return out;
})(INDEX,BODIES,H);
