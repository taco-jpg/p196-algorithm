function run(savedInputRaw,rawOutputs,inputPartPins,layout,checkerCode,reconstructorCode,hashHelper){
const H=new Function(hashHelper+";return{utf8,sha256,gitBlob};")();
const parts=[];for(let i=0;i<savedInputRaw.length;i+=120000)parts.push(savedInputRaw.slice(i,i+120000));
if(parts.length!==inputPartPins.length)throw Error("saved input part count");
for(let i=0;i<parts.length;i++){const b=H.utf8(parts[i]),p={git_blob:H.gitBlob(b),bytes:b.length,sha256:H.sha256(b)};for(const k of["git_blob","bytes","sha256"])if(p[k]!==inputPartPins[i][k])throw Error("saved input part "+i+" "+k);}
const A=new Function(reconstructorCode+";return reconstruct;")()(parts,rawOutputs,layout);
return new Function(checkerCode+";return verify;")()(A);
}
