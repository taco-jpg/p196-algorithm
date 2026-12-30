async function reproduce(readBlob){
const C={"input":{"git_blob":"4b17768a4029dc959d641814c94f2e2b05be8a65","bytes":3211,"sha256":"5978d5b8d64d5123e6b11633c751226f77d38a2e5fb2e0b6002c82139cba3091","genuine_create":true,"full_readback":true},"builder":{"git_blob":"0a56d59e6ce4905340bb7cec54be6560205ab839","bytes":3714,"sha256":"2e5212e022e5f5f0ca8234335f9049992aa4097fa925d85b50720b91fa9779da","genuine_create":true,"full_readback":true},"checker":{"git_blob":"65a61c3f3b112b46f64f39b8eac59541d4a2d14b","bytes":13787,"sha256":"9a5458f0bb58f53ffe2c97f58bf490169ffb3cc2809a32801f8b01546717d615","genuine_create":true,"full_readback":true},"report":{"git_blob":"ad22939c02adf0e6b24dc52efc9f35f507d2e9f0","bytes":34671,"sha256":"d49eece183fe2c3328364a226d7ea9e83d00291609635a72a27082b61c5638b6","genuine_create":true,"full_readback":true}};

const A=JSON.parse(await readBlob(C.input.git_blob));
const parts=[];for(const p of A.build_input_parts)parts.push(await readBlob(p.git_blob));
const raw=parts.join(""),I=JSON.parse(raw),H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
function verify(s,p){const b=H.utf8(s);if(H.gitBlob(b)!==p.git_blob||b.length!==p.bytes||H.sha256(b)!==p.sha256)throw Error("Whole pin mismatch "+p.git_blob);}
verify(await readBlob(C.input.git_blob),C.input);verify(raw,A.build_input_whole);
for(let i=0;i<parts.length;i++)verify(parts[i],A.build_input_parts[i]);
verify(await readBlob(A.build_input_manifest.git_blob),A.build_input_manifest);
const O={};for(const[k,p]of Object.entries(A.outputs)){const s=await readBlob(p.git_blob);verify(s,p);O[k]={raw:s,pin:p};}
const bc=await readBlob(C.builder.git_blob),cc=await readBlob(C.checker.git_blob);verify(bc,C.builder);verify(cc,C.checker);
const build=new Function(bc+";return build;")(),check=new Function(cc+";return check;")();
for(let run=0;run<2;run++){
 const B=build(JSON.parse(raw));for(const[k,v]of Object.entries(B))if(v.raw!==O[k].raw)throw Error("Build output mismatch "+k);
 const report=JSON.stringify(check({build_input:JSON.parse(raw),outputs:O}),null,2)+"\n";verify(report,C.report);
}
return{status:"EXACT_TWO_BUILD_AND_AUTHOR_REPORT_REPRODUCTIONS",report:C.report,native:0};
}