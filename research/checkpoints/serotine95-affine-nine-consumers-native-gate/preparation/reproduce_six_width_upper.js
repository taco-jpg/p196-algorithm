function reproduceSixWidthUpper(readText) {
 const input=JSON.parse(readText("preparation/SIX_WIDTH_UPPER_INPUTS.json"));
 const D=Function(readText("preparation/streaming_digests.js")+";return makeStreamingDigests();")();
 const H=Function("D",readText("preparation/hash_text.js")+";return hashText;")(D);
 const R=Function(readText("preparation/python_regions.js")+";return pythonRegions;")();
 const build=Function(readText("preparation/build_six_width_upper.js")+";return buildSixWidthUpperSuccessor;")();
 const result=build(input,H,R),files=Object.entries(result.files);
 for(const [name,text] of files)if(readText(name)!==text)throw Error("Generated text mismatch: "+name);
 return {schema:"p196-static-preparation-reproduction-v1",checks_passed:result.checks.filter(x=>x.pass).length,checks_failed:result.checks.filter(x=>!x.pass).length,generated_files:files.length,exact_serialized_file_reproduction:true,target_descriptor_sha256:result.descriptor,controller_substitutions:result.controllerPatches.length,workflow_substitutions:result.workflowPatches.length,production_invocations:0,original_requests:0,binary_reads:0,native_invocations:0};
}
if(typeof module!=="undefined")module.exports={reproduceSixWidthUpper};
if(typeof require!=="undefined"&&typeof module!=="undefined"&&require.main===module){
 const fs=require("fs"),path=require("path"),root=path.resolve(__dirname,"..");
 console.log(JSON.stringify(reproduceSixWidthUpper(n=>fs.readFileSync(path.join(root,n),"utf8")),null,2));
}
