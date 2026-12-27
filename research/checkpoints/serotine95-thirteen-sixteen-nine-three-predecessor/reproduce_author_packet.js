function reproduceAuthorPacket(read){
 const D=new Function(read("streaming_digests.js")+"\nreturn makeStreamingDigests;")()();
 const H=new Function("D",read("hash_text.js")+"\nreturn hashText;")(D);
 const parse=new Function(read("LEAN_TEXT.js")+"\nreturn declarations;")();
 const U=new Function(read("source_helpers.js")+"\nreturn {same,fullAudit,explicitArguments};")();
 const m=JSON.parse(read("AUTHOR_INPUTS_MANIFEST.json"));
 let serialized="";
 for(let i=0;i<m.parts.length;i++){
  const p=m.parts[i],text=read(p.path),pin=H(text);
  if(p.index!==i||pin.bytes!==p.bytes||pin.sha256!==p.sha256||pin.git_blob!==p.git_blob)throw Error("input part mismatch "+p.path);
  serialized+=text;
 }
 const whole=H(serialized);
 if(whole.bytes!==m.whole.bytes||whole.sha256!==m.whole.sha256||whole.git_blob!==m.whole.git_blob)throw Error("whole input mismatch");
 const I=JSON.parse(serialized);
 const check=new Function(read("check_source_packet.js")+"\nreturn checkComposition;")();
 const result=check(I,H,parse,U),expected=JSON.parse(read("AUTHOR_CHECKS.json"));
 if(result.checks_failed||!U.same(result,expected))throw Error("author result mismatch");
 const build=new Function(read("build_completion.js")+"\nreturn buildCompositionDocuments;")();
 const files=build(I,result,H);
 for(const [name,content] of Object.entries(files))if(read(name)!==content)throw Error("generated documentary bytes differ "+name);
 return{schema:"p196-thirteen-sixteen-nine-completion-reproduction-v1",checks_passed:result.checks_passed,checks_failed:result.checks_failed,input_parts:m.parts.length,whole_input:whole,generated_documents:Object.keys(files).length,all_generated_documents_exact:true,source_audit_unchanged:true,lean_invoked:false,scalar_census:false,native_invoked:false};
}
