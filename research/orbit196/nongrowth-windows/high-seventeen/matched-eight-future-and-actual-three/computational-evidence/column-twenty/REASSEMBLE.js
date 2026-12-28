function reassembleColumn20(parts,manifest,engine){
 const H=new Function(engine+"return H;")();
 if(parts.length!==manifest.parts.length)throw Error("part count");
 const receipts=[];
 for(let i=0;i<parts.length;i++){
  const expected=manifest.parts[i],actual=H.textPin(parts[i]);
  for(const k of ["bytes","sha256","git_blob"])if(actual[k]!==expected[k])throw Error("part "+i+" "+k);
  receipts.push({path:expected.path,...actual});
 }
 const raw=parts.join(""),pin=H.textPin(raw);
 if(pin.bytes!==manifest.whole.bytes||pin.sha256!==manifest.whole.sha256||pin.git_blob!==manifest.whole.computed_git_blob)throw Error("whole result");
 const result=JSON.parse(raw);
 return {raw,receipt:{schema:"p196-column20-lossless-reassembly-check-v1",status:"PASS_EXACT_WHOLE_READBACK_AND_REASSEMBLY",parts:receipts,whole:pin,mathematical_reexecutions:0,native_calls:0,logical_new_extensions:manifest.logical_new_extensions,actual_prior_math_executions:manifest.actual_math_executions,full_git_blob_present:false}};
}
