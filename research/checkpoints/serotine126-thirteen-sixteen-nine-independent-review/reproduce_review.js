function reproduceReview(files){
 const manifest=JSON.parse(files["REVIEW_INPUT_MANIFEST.json"]);
 const D=new Function(files["streaming_digests.js"]+"\nreturn makeStreamingDigests;")()();
 const rawHash=new Function("D",files["hash_text.js"]+"\nreturn hashText;")(D),memo=new Map(),H=t=>{if(!memo.has(t))memo.set(t,rawHash(t));return memo.get(t);};
 for(const p of manifest.parts){const h=H(files[p.path]);if(h.bytes!==p.bytes||h.sha256!==p.sha256||h.git_blob!==p.git_blob)throw Error("Input fragment mismatch: "+p.path);}
 const text=manifest.parts.map(p=>files[p.path]).join(""),all=H(text);if(JSON.stringify(all)!==JSON.stringify(manifest.complete_input))throw Error("Whole input mismatch");
 const Q=JSON.parse(text),R=JSON.parse(files["COMBINED_REVIEW.json"]);
 const checks=new Function(files["check_source_review.js"]+"\nreturn reviewThirteenSixteenNine;")()(Q,H);
 const contract=new Function(files["check_report_contract.js"]+"\nreturn checkReviewContract;")()(R,Q,H);
 const author=new Function(Q.files["reproduce_author_packet.js"]+"\nreturn reproduceAuthorPacket;")()(Q.files);
 return{checks,contract,independent_json_exact:JSON.stringify(checks,null,2)+"\n"===files["INDEPENDENT_CHECKS.json"],contract_json_exact:JSON.stringify(contract,null,2)+"\n"===files["REPORT_CONTRACT_CHECKS.json"],author_checks_passed:author.result.checks_passed,author_checks_failed:author.result.checks_failed,author_json_exact:author.checks_json_exact,complete_input:all};
}
