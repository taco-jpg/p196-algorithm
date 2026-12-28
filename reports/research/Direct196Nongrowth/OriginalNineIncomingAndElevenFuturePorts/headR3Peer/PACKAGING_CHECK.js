function verifyPackaging(entries, getRaw, H) {
 const checks=[];
 for(const e of entries){const raw=getRaw(e.key),p=H.textPin(raw);for(const k of ["bytes","sha256","git_blob"]){const pass=p[k]===e.pin[k];checks.push({path:e.path,field:k,pass});if(!pass)throw Error(e.path+" "+k);}if(e.pin.full_readback!==true)throw Error(e.path+" lacks producer whole readback");}
 return {schema:"p196-head-r3-packaging-check-v1",status:"PASS",members:entries.length,checks:checks.length,details:checks,comparison_replay:false,native_invocations:0,producer:387};
}