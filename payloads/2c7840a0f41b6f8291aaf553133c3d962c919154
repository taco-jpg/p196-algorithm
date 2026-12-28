async function reproduce(readBlob){
const C={"input":{"git_blob":"8c0440a8f682ad3fc88bf91b4e4d5339702e2a0b","bytes":3040,"sha256":"392eefc8f98ef86b2f9a405779a3ce58c8792fa232fb9397f25bd8a5105be20a","genuine_create":true,"full_readback":true},"builder":{"git_blob":"8bdeba419844eac74fd30996519ed395107ac1b0","bytes":3772,"sha256":"84a8ff64ce3347c7e869b42588545d2cfc8494a9f39818c28d9b9032a61855d2","genuine_create":true,"full_readback":true},"checker":{"git_blob":"a148d79214032fcbfd6dca0ab9d2dfe763fcb584","bytes":11110,"sha256":"b10a4672ff9f4ca1e04cb4b49de5173c9484625ad227e00d77265df6dd0bd49b","genuine_create":true,"full_readback":true},"report":{"git_blob":"60cdb6ed37a28133a7b2422f4f5c0e1b1ac0adb3","bytes":15092,"sha256":"05335c4bf9dc9ec33474a8ccd0ef26e8b2cd8d95ae2b8c634e508a897343793d","genuine_create":true,"full_readback":true}};

const A=JSON.parse(await readBlob(C.input.git_blob));
const parts=[];for(const p of A.build_input_parts)parts.push(await readBlob(p.git_blob));
const raw=parts.join(""),I=JSON.parse(raw);
const H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
function verify(s,p){const b=H.utf8(s);if(H.gitBlob(b)!==p.git_blob||b.length!==p.bytes||H.sha256(b)!==p.sha256)throw Error("Whole pin mismatch "+p.git_blob);}
verify(await readBlob(C.input.git_blob),C.input);verify(raw,A.build_input_whole);
for(let i=0;i<parts.length;i++)verify(parts[i],A.build_input_parts[i]);
verify(await readBlob(A.build_input_manifest.git_blob),A.build_input_manifest);
const O={};for(const[k,p]of Object.entries(A.outputs)){const s=await readBlob(p.git_blob);verify(s,p);O[k]={raw:s,pin:{git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}};}
const bc=await readBlob(C.builder.git_blob),cc=await readBlob(C.checker.git_blob);verify(bc,C.builder);verify(cc,C.checker);
const build=new Function(bc+";return build;")(),check=new Function(cc+";return check;")();
for(let run=0;run<2;run++){
 const B=build(JSON.parse(raw));for(const[k,v]of Object.entries(B))if(v.raw!==O[k].raw)throw Error("Build output mismatch "+k);
 const report=JSON.stringify(check({build_input:JSON.parse(raw),outputs:O}),null,2)+"\n";verify(report,C.report);
}
return{status:"EXACT_TWO_BUILD_AND_AUTHOR_REPORT_REPRODUCTIONS",report:C.report,native:0};
}