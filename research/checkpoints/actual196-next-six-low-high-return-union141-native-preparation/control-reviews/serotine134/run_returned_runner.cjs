"use strict";
function runReturned(files){
 const cache={};function req(name){if(cache[name])return cache[name].exports;const p=name.replace(/^\.\//,""),text=files[p];if(typeof text!=="string")throw Error("Missing returned module "+name);const m={exports:{}};cache[name]=m;Function("require","module","exports",text)(req,m,m.exports);return m.exports;}
 const U=req("./review_utils.cjs"),M=JSON.parse(files["INPUTS_MANIFEST.json"]),R=JSON.parse(files["CONTROL_REVIEW.json"]),expected=JSON.parse(files["CHECKS.json"]),A=JSON.parse(files["ARTIFACT_BINDINGS.json"]);
 const artifactChecks=A.files.map(x=>({name:x.path,pass:typeof files[x.path]==="string"&&U.pin(files[x.path],x)}));if(artifactChecks.some(x=>!x.pass))throw Error("Returned artifact pin mismatch");
 const assembled=req("./assemble_input.cjs").assembleInput(M,p=>files[p]),I=assembled.input,G={};
 for(const [key,file,fn]of [["program","check_program.cjs","checkProgram"],["data","check_data.cjs","checkData"],["interfaces","check_interfaces.cjs","checkInterfaces"],["metadata","check_metadata.cjs","checkMetadata"],["author_binding","check_author.cjs","checkAuthor"],["received_bindings","check_received.cjs","checkReceived"]])G[key]=req("./"+file)[fn](I);
 const contract=req("./check_report.cjs").checkReport(I,R,G,M),all=Object.values(G).flat(),failed=all.filter(x=>!x.pass).length+contract.filter(x=>!x.pass).length;
 if(failed)throw Error("Current source/report check failed");
 if(!U.same(G,expected.source_groups)||!U.same(contract,expected.report_contract))throw Error("Returned complete checks differ");
 if(R.report_contract_checks_passed!==contract.length)throw Error("Report contract count");
 return {schema:"p196-six-serotine134-returned-control-reproduction-v1",source_commit:I.source_commit,binding_commit:R.source_binding,author_final:I.author_final,source_checks:all.length,report_contract_checks:contract.length,checks_failed:failed,source_and_contract_total:all.length+contract.length,input_binding_checks:assembled.checks.length,artifact_binding_checks:artifactChecks.length,all_returned_checks_exact:true,execution:"Whole returned CJS export in a read-only V8 require adapter; Node CLI provided, not executed",controller_invocations:0,installer_invocations:0,native_processes:0,original_requests:0,parser_invocations:0,archive_requests:0,opaque_body_reads:0,ref_mutations:0};
}
module.exports={runReturned};
