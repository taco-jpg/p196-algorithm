function reproduceOlderCurrentFollowing(inputRaw,checkerCode,providerInputRaw,providerCode,B){
 const I=JSON.parse(inputRaw),{H}=new Function(I.hashAndParser+";return{H};")();
 const same=(s,p)=>{const q=H.textPin(s);return["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
 for(const[s,p]of[[inputRaw,B.selected_input],[checkerCode,B.selected_checker],[providerInputRaw,B.provider_input],[providerCode,B.provider_checker]])if(!same(s,p))throw Error("Frozen source review input/code mismatch");
 const initial=new Function(checkerCode+";return reviewOlderCurrentFollowing;")()(I),initialRaw=JSON.stringify(initial,null,2)+"\n";
 if(!same(initialRaw,B.qualified_report))throw Error("Qualified600 report mismatch");
 const P=JSON.parse(providerInputRaw);if(P.baseline.raw!==initialRaw)throw Error("Exact provider addendum baseline mismatch");
 const report=new Function(providerCode+";return bindWordPrefixProvider;")()(P),raw=JSON.stringify(report,null,2)+"\n";
 if(!same(raw,B.report))throw Error("Selected616 report mismatch");return{report,raw};
}
