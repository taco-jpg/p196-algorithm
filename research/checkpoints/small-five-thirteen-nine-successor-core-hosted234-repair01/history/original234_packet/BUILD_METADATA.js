function apply234Metadata(files,delta,reverse=false){
 const out={};
 for(const d of delta.documents){
  const input=reverse?files[d.path]:files[d.baseline_path];
  const old=reverse?d.operation.after:d.operation.before;
  const value=reverse?d.operation.before:d.operation.after;
  const p=d.operation.offset_utf16_code_units;
  if(typeof input!=="string"||input.slice(p,p+old.length)!==old)throw Error("Exact metadata span mismatch: "+d.path);
  out[reverse?d.baseline_path:d.path]=input.slice(0,p)+value+input.slice(p+old.length);
 }
 return out;
}
return {apply234Metadata};