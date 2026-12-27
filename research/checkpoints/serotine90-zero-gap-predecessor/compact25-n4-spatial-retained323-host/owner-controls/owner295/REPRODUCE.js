function reproduceN4SpatialReview(files,options={}){
 const I=Function(files["review/hash.js"]+";return fileIdentity;")();
 const P=Function(files["review/lean_parser.js"]+";return {declarations,binderNames,tokens,norm};")();
 const verify=Function(files["review/VERIFY.js"]+";return verifyN4SpatialIndependent;")();
 const result=verify(files,I,P),raw=JSON.stringify(result,null,2)+"\n";
 if(raw!==files["review/CHECKS.json"]||result.failed!==0)throw Error("Independent component result mismatch");
 const join=Function(files["review/HOST_JOIN_VERIFY.js"]+";return verifyN4HostComposition;")()(files,I);
 if(JSON.stringify(join,null,2)+"\n"!==files["review/HOST_JOIN_CHECKS.json"]||join.failed!==0)throw Error("Host join result mismatch");
 if(files["review/AUTHOR_REPRODUCTION.json"]!==files["author/CHECKS.json"])throw Error("Saved author reproduction mismatch");
 let authorRerun=false;
 if(options.runAuthor===true){
  const r=Function(files["author/VERIFIER.js"]+";return verifyN4SpatialTwoLeafSource;")()(JSON.parse(files["author/INPUT.json"]));
  if(JSON.stringify(r,null,2)+"\n"!==files["author/CHECKS.json"]||r.failed!==0)throw Error("Author375 reproduction mismatch");
  authorRerun=true;
 }
 return{schema:"p196-n4-spatial-review-reproduction-v1",status:"PASS",independent_component_checks:result.checks,component_groups:result.group_count,host_join_checks:join.checks,total_independent_checks:result.checks+join.checks,failed:0,author375_saved_output_literal:true,author375_reexecuted:authorRerun,baseline255_peer108_host103_peer84_rerun:false,Python_or_Lean_executed:false,native_actions:0,dispatch_authorized:false};
}
