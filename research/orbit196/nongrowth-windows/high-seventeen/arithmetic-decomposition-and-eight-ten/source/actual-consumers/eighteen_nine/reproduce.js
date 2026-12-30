async function reproduce(readBlob){
const C={"input":{"git_blob":"c979ebd638c9d7aa851e6c789134c9ae8fb1e7f6","bytes":2430,"sha256":"e6255a48a4041dc5f8200daaca0232daee37ff567dc4d2f9d2e07ba1a6ef9c4b","genuine_create":true,"full_readback":true},"builder":{"git_blob":"b3a48647d34f722ecc9bc6a9a20cca2776b0297e","bytes":3134,"sha256":"8e78807eca89ede7f054a695d7d98a790fab5981fce7939ef25f64037791f05f","genuine_create":true,"full_readback":true},"checker":{"git_blob":"2cc6f49348639512482f12572b6942c76bfd4b2d","bytes":9326,"sha256":"ca36bf467e48b8ff479b4e15750d4857d1ce87f26765626a36966779639e6627","genuine_create":true,"full_readback":true},"report":{"git_blob":"28b8c26f7da1321d6b912799d90b832778dbd87d","bytes":14577,"sha256":"f4694d607d27a68d3b0ff472365acd3ef0405cc09167aa846b829cc77e1b9587","genuine_create":true,"full_readback":true}};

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