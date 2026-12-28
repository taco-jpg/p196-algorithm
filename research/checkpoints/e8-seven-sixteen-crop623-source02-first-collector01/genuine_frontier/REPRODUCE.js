function reproduceLeading716CollectorPeer(byBlob,pins,G){
 const read=p=>{const t=byBlob[p.git_blob];if(typeof t!=="string"||JSON.stringify(G.textPin(t))!==JSON.stringify(p))throw Error("full immutable input "+p.git_blob);return t;};
 const I=JSON.parse(read(pins.inputs)),E=JSON.parse(read(pins.canonical)),T={};for(const r of I.records)T[r.role]=read(r.pin);
 const result=eval("("+read(pins.verifier)+")")(T,I,E,G),text=JSON.stringify(result,null,2)+"\n";
 if(text!==read(pins.checks))throw Error("complete independent checks differ");
 const AI=JSON.parse(T.inputs),AT={};for(const r of AI.records)AT[r.role]=read(r.pin);
 const author=eval(T.verifier)(AT,AI,G);if(JSON.stringify(author,null,2)+"\n"!==T.static)throw Error("complete author check reproduction differs");
 return{status:"PASS_COMPLETE_BYTE_IDENTICAL",independent_checks:result.check_count,author_reproduction_checks:author.check_count,expected_independent_checks:pins.checks,original_requests:0,compiler_calls:0,runtime_calls:0,ref_writes:0};
}
