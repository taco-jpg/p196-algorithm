function reproduceSixteenSevenProfiles(inputRaw,baselineCode,correctionInputRaw,correctionCode,B){
 const I=JSON.parse(inputRaw),{H}=new Function(I.hashAndParser+";return{H};")();
 const same=(s,p)=>{const q=H.textPin(s);return["bytes","sha256","git_blob"].every(k=>q[k]===p[k]);};
 for(const[s,p]of[[inputRaw,B.original_input],[baselineCode,B.baseline_checker],[correctionInputRaw,B.correction_input],[correctionCode,B.correction_checker]])if(!same(s,p))throw Error("Frozen input/code mismatch");
 const initial=new Function(baselineCode+";return inspectSixteenSevenProfiles;")()(I),initialRaw=JSON.stringify(initial,null,2)+"\n";
 if(!same(initialRaw,B.baseline_report))throw Error("Preserved reader-failure mismatch");
 const C=JSON.parse(correctionInputRaw);if(C.baseline_report.raw!==initialRaw)throw Error("Correction baseline mismatch");
 const report=new Function(correctionCode+";return correctAliasReader;")()(C),raw=JSON.stringify(report,null,2)+"\n";
 if(!same(raw,B.selected_report))throw Error("Selected report mismatch");return{report,raw};
}
