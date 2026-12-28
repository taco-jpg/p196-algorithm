function reproduceSixteenNextHigh(inputRaw,checkerRaw,bindings){
 const I=JSON.parse(inputRaw),{H}=new Function(I.hashAndParser+";return{H};")();
 const same=(r,p)=>{const q=H.textPin(r);return["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
 if(!same(inputRaw,bindings.input)||!same(checkerRaw,bindings.checker))throw Error("Exact saved input/checker identity mismatch");
 const report=new Function(checkerRaw+";return inspectSixteenNextHigh;")()(I),raw=JSON.stringify(report,null,2)+"\n";
 if(!same(raw,bindings.expected_report))throw Error("Exact report mismatch");
 return{report,raw};
}
