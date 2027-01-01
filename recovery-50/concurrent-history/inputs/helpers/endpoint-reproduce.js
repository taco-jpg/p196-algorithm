return function reproduceFixedEndpoint(H,T,deltaCheckerRaw,INDEXraw,wholeInputsByRole){
 const I=JSON.parse(INDEXraw),J=x=>JSON.stringify(x),same=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 if(H.pin(deltaCheckerRaw).git_blob!=="3823300fbc36bccdf80e38e74d0e6b4b0ec143b1")throw Error("LITERAL_DELTA_CHECKER");
 const roles=["delta",...I.provider_packs.map(x=>x.role)];if(J(Object.keys(wholeInputsByRole).sort())!==J(roles.sort()))throw Error("EXACT_ROLE_DOMAIN");
 if(!same(H.pin(wholeInputsByRole.delta),I.endpoint.delta.identity))throw Error("WHOLE_DELTA");
 const D=JSON.parse(wholeInputsByRole.delta),records=new Map();
 for(const p of I.provider_packs){const raw=wholeInputsByRole[p.role];if(!same(H.pin(raw),p.identity))throw Error("WHOLE_PROVIDER_PACK");const x=JSON.parse(raw);if(x.records.length!==p.records)throw Error("PACK_COUNT");for(let i=0;i<x.records.length;i++){const r=x.records[i],s=I.provider_index[r.sha];if(records.has(r.sha)||!s||s.role!==p.role||s.entry!==i||!same(s.identity,r.identity)||!same(H.pin(r.complete_provider_utf8),r.identity))throw Error("EXACT_PROVIDER_SELECTION");records.set(r.sha,r);}}
 if(records.size!==Object.keys(I.provider_index).length)throw Error("COMPLETE_PROVIDER_DOMAIN");
 const full={...D,directories:D.directories.map(d=>{const out={...d};for(const side of ["before","after"]){if(d[side]===null){if(d[side+"_provider"]!==null)throw Error("ABSENT_PROVIDER");out[side+"_provider"]=null;}else{const r=records.get(d[side]);if(!r||!same(d[side+"_provider"],r.identity))throw Error("DIRECTORY_PROVIDER_JOIN");out[side+"_provider"]={identity:r.identity,complete_provider_utf8:r.complete_provider_utf8};}}return out;})};
 const result=new Function(deltaCheckerRaw)()(H,T,full),raw=JSON.stringify(result,null,2)+"\n";
 if(!same(H.pin(raw),I.endpoint.result.identity))throw Error("EXACT_ENDPOINT_REPLAY");
 return result;
};