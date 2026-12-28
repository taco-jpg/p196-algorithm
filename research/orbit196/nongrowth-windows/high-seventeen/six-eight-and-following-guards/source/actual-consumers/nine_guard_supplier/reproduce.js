async function reproduce(readBlob){
const C={"input":{"git_blob":"de21da79da62810e0b032098a1082c756ac25af3","bytes":1208,"sha256":"d7d9d3293db2559ff474d072c69e07471afffd48b49f6c13c79478719a8b7fe8","genuine_create":true,"full_readback":true},"builder":{"git_blob":"a2408ce4a78025576d216ae4b9504d16a0e90570","bytes":3044,"sha256":"3bc3a52bf96c820a8b5f646d6895925e0d2fb6de6ec57cdc1b73ce91396a052b","genuine_create":true,"full_readback":true},"checker":{"git_blob":"0089dec49a85adf9a6be19670e0843df6504a8f9","bytes":6802,"sha256":"01dfa6bd705cdca0d62b99ccfd6538de5bed82f9ba91d947cd9d5b8e75214fea","genuine_create":true,"full_readback":true},"report":{"git_blob":"05b860bfbe1212f055c9552a0294c2db6c20fd83","bytes":176202,"sha256":"07817d0e6d1508a90dbd1a97b0532db750a0a36203688ccc58f68b08e2482abf","genuine_create":true,"full_readback":true}};
const A=JSON.parse(await readBlob(C.input.git_blob)),raw=await readBlob(A.build_input.git_blob),I=JSON.parse(raw),H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
function verify(s,p){const b=H.utf8(s);if(H.gitBlob(b)!==p.git_blob||b.length!==p.bytes||H.sha256(b)!==p.sha256)throw Error("Whole pin mismatch "+p.git_blob);}
verify(await readBlob(C.input.git_blob),C.input);verify(raw,A.build_input);
const O={};for(const[k,p]of Object.entries(A.outputs)){const s=await readBlob(p.git_blob);verify(s,p);O[k]={raw:s,pin:p};}
const bc=await readBlob(C.builder.git_blob),cc=await readBlob(C.checker.git_blob);verify(bc,C.builder);verify(cc,C.checker);
const build=new Function(bc+";return build;")(),check=new Function(cc+";return check;")();
for(let run=0;run<2;run++){const B=build(JSON.parse(raw));for(const[k,v]of Object.entries(B))if(v.raw!==O[k].raw)throw Error("Build mismatch "+k);verify(JSON.stringify(check({build_input:JSON.parse(raw),outputs:O}),null,2)+"\n",C.report);}
return{status:"EXACT_TWO_BUILD_AND_AUTHOR_REPORT_REPRODUCTIONS",report:C.report,native:0};
}