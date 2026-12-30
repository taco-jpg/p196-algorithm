async function reproduce(readBlob){
const C={"input":{"git_blob":"c931cb53ede3fe0fad0b1e20d68df7601e2c7597","bytes":4642,"sha256":"ed1c54054d9e3821f649d6865b21007be608197c7e9e57a7e92bdcc569026a2a","genuine_create":true,"full_readback":true},"builder":{"git_blob":"0e8481646f33a274d7600c022b92b1c257e1f532","bytes":3119,"sha256":"1bb0161be093f8115a6855a48c11e4f9d2d910f684b4a296e843b3efde8632f7","genuine_create":true,"full_readback":true},"checker":{"git_blob":"6a66a4675f8b402a9186322d39fd6245dd572c7d","bytes":9763,"sha256":"bb192e338e9f76881343aedbccfd07d32bd506d411e43c9410fcff5612f7b2f6","genuine_create":true,"full_readback":true},"report":{"git_blob":"82d507871527876084fa09b05cea12e92eaf48a8","bytes":13930,"sha256":"bbf41f8f46b4c07ec2d59b05cec65d796c3960ef50c664b844835a475bf3d149","genuine_create":true,"full_readback":true}};
const A=JSON.parse(await readBlob(C.input.git_blob)),parts=[];for(const p of A.build_input_parts)parts.push(await readBlob(p.git_blob));
const raw=parts.join(""),I=JSON.parse(raw),H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
function verify(s,p){const b=H.utf8(s);if(H.gitBlob(b)!==p.git_blob||b.length!==p.bytes||H.sha256(b)!==p.sha256)throw Error("Whole pin mismatch "+p.git_blob);}
verify(await readBlob(C.input.git_blob),C.input);verify(raw,A.build_input_whole);
for(let i=0;i<parts.length;i++)verify(parts[i],A.build_input_parts[i]);verify(await readBlob(A.build_input_manifest.git_blob),A.build_input_manifest);
const O={};for(const[k,p]of Object.entries(A.outputs)){const s=await readBlob(p.git_blob);verify(s,p);O[k]={raw:s,pin:p};}
const bc=await readBlob(C.builder.git_blob),cc=await readBlob(C.checker.git_blob);verify(bc,C.builder);verify(cc,C.checker);
const build=new Function(bc+";return build;")(),check=new Function(cc+";return check;")();
for(let run=0;run<2;run++){const B=build(JSON.parse(raw));for(const[k,v]of Object.entries(B))if(v.raw!==O[k].raw)throw Error("Build mismatch "+k);verify(JSON.stringify(check({build_input:JSON.parse(raw),outputs:O,double:A.double}),null,2)+"\n",C.report);}
return{status:"EXACT_TWO_BUILD_AND_AUTHOR_REPORT_REPRODUCTIONS",report:C.report,native:0};
}