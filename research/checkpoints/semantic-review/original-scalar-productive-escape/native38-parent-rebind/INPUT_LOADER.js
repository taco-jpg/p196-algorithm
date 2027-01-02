function loadScalarChildRebindInput(M,W,H){
 const wm=new Map(W.map(w=>[w.pin.git_blob,w]));
 function get(p){const w=wm.get(p.git_blob);if(!w||!H.equal(w.pin,p)||!H.equal(H.textPin(w.full_utf8),p))throw Error("exact whole input missing "+p.git_blob);return w;}
 const pa=get(M.prior_API),pp=get(M.prior_peer),O={},N={},ow={},nw={};
 for(const [k,p]of Object.entries(M.prior_documents)){ow[k]=get(p);O[k]=JSON.parse(ow[k].full_utf8);}
 for(const [k,p]of Object.entries(M.current_documents)){nw[k]=get(p);N[k]=JSON.parse(nw[k].full_utf8);}
 const parents=M.parents.map(p=>({module:p.module,API:get(p.API),peer:get(p.peer)}));
 const authority_records=Object.fromEntries(Object.entries(M.authority).map(([k,p])=>[k,get(p)]));
 return {prior_API:JSON.parse(pa.full_utf8),prior_API_pin:pa.pin,prior_peer_pin:pp.pin,prior_docs:O,parents,authority:M.authority,authority_records,prior_API_raw:pa.full_utf8,prior_peer_raw:pp.full_utf8,current_docs:N,prior_doc_wrappers:ow,current_doc_wrappers:nw,binding:JSON.parse(get(M.binding).full_utf8)};
}