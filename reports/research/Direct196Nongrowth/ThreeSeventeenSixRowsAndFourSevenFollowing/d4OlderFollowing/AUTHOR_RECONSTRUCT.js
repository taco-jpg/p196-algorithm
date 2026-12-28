function reconstruct(parts,rawOutputs,layout){
const inputRaw=parts.join(""),I=JSON.parse(inputRaw),H=new Function(I.hash_helper+";return{utf8,sha256,gitBlob};")();
function pin(s){const b=H.utf8(s);return{git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};}
function verify(raw,expected){const p=pin(raw);for(const k of["git_blob","bytes","sha256"])if(p[k]!==expected[k])throw Error("reconstruction pin "+k);return p;}
verify(inputRaw,layout.build_input.complete);const outputs={};
for(const k of layout.outputOrder){const raw=rawOutputs[k],p=verify(raw,layout.outputs[k]);outputs[k]={raw,pin:p};}
const A={build_input:I,outputs};verify(JSON.stringify(A),layout.whole);return A;
}