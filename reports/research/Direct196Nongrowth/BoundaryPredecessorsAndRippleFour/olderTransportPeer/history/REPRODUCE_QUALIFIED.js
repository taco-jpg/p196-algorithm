function reproduceOlderCurrentFollowing(inputRaw,checkerCode,B){
 const I=JSON.parse(inputRaw),{H}=new Function(I.hashAndParser+";return{H};")();
 const same=(s,p)=>{const q=H.textPin(s);return["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
 if(!same(inputRaw,B.selected_input)||!same(checkerCode,B.selected_checker))throw Error("Frozen selected input/checker mismatch");
 const report=new Function(checkerCode+";return reviewOlderCurrentFollowing;")()(I);
 const raw=JSON.stringify(report,null,2)+"\n";
 if(!same(raw,B.report))throw Error("Selected report mismatch");
 return {report,raw};
}
