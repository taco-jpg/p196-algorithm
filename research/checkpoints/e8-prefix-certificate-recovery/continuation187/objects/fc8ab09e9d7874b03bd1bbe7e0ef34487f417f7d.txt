function reproduceQ14Native03(I, expectedCore, expectedMeta, expectedInverse, generators, G){
 const rows=[];const check=(id,ok,detail)=>rows.push({id,status:ok?"PASS":"FAIL",detail});
 const assembled=eval("("+generators.assembler+")")(I.texts);
 check("complete_38_role_assembly",JSON.stringify(assembled)===JSON.stringify(I),{roles:Object.keys(I.texts).length});
 const core=eval("("+generators.core+")")(assembled,G);
 const meta=eval("("+generators.metadata+")")(assembled,core,G);
 const inverse=eval("("+generators.inverse+")")(assembled,core,meta,G);
 check("whole_core_output",JSON.stringify(core)===JSON.stringify(expectedCore),null);
 check("whole_metadata_output",JSON.stringify(meta)===JSON.stringify(expectedMeta),null);
 check("whole_inverse_output",JSON.stringify(inverse)===JSON.stringify(expectedInverse),null);
 for(const [role,a,b] of [["outer",core.outer,expectedCore.outer],["workflow",core.workflow,expectedCore.workflow],["sourceContract",meta.sourceContract,expectedMeta.sourceContract],["callContract",meta.callContract,expectedMeta.callContract],["runtime",meta.runtime,expectedMeta.runtime],["api",meta.api,expectedMeta.api],["controlInverse",inverse.controlInverse,expectedInverse.controlInverse],["metadataInverse",inverse.metadataInverse,expectedInverse.metadataInverse]])check("exact_"+role,a===b,G.textPin(a));
 const failed=rows.filter(r=>r.status==="FAIL").length;
 return{schema:"p196.q14-native03.complete-derivation-reproduction.v1",status:failed?"FAIL":"PASS",passed:rows.length-failed,failed,checks:rows,compiler:0,replay:0,runtime:0,refs:0,originals:0,logs:0};
}
