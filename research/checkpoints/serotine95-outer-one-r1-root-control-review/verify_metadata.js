function verifyRetryMetadata(input,U){
 const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
 const b=U.utf8encode,hash=s=>U.sha256(b(s));
 const frame=v=>JSON.stringify(v,null,2)+"\n";
 const canonical=v=>JSON.stringify(v,(_,x)=>x&&typeof x==="object"&&!Array.isArray(x)?Object.fromEntries(Object.keys(x).sort().map(k=>[k,x[k]])):x);
 const beforeMap=new Map(input.beforeDirectory.map(x=>[x.path,x])),afterMap=new Map(input.afterDirectory.map(x=>[x.path,x]));
 for(const [i,f] of input.metadata.files.entries()){
  const tag="metadata_"+i+"_"+f.path.split("/").pop();
  for(const side of ["before","after"]){
   const text=frame(f[side+"_value"]),pin=f[side],leaf=(side==="before"?beforeMap:afterMap).get(f.path);
   check(tag+"_"+side+"_bytes",b(text).length===pin.bytes);
   check(tag+"_"+side+"_sha256",hash(text)===pin.sha256);
   check(tag+"_"+side+"_actual_git_metadata",leaf?.sha===pin.git_blob_sha1&&leaf?.size===pin.bytes);
  }
  const apply=(start,patches,inverse)=>{
   const value=JSON.parse(JSON.stringify(start));
   for(const p of patches){
    let parent=value;for(const k of p.path.slice(0,-1))parent=parent[k];const k=p.path.at(-1);
    const from=inverse?"after":"before",to=inverse?"before":"after";
    const present=Object.prototype.hasOwnProperty.call(parent,k);
    if(present!==p[from+"_present"]||present&&canonical(parent[k])!==canonical(p[from]))return null;
    if(p[to+"_present"])parent[k]=p[to];else delete parent[k];
   }return value;
  };
  check(tag+"_all_fields_forward_exact",canonical(apply(f.before_value,f.patches,false))===canonical(f.after_value));
  check(tag+"_all_fields_inverse_exact",canonical(apply(f.after_value,[...f.patches].reverse(),true))===canonical(f.before_value));
 }
 check("exact_twelve_metadata_files",input.metadata.files.length===12);
 check("exact_forty_four_field_patches",input.metadata.files.reduce((n,f)=>n+f.patches.length,0)===44);
 check("all_changes_stay_in_retry_prefix",input.compare.files.every(f=>f.filename.startsWith(input.prefix+"/")));
 check("no_original_evidence_change",input.compare.files.every(f=>!f.filename.includes("/evidence/")&&!/original92|original_provider|original-foundation/.test(f.filename)));
 check("no_workflow_change",input.compare.files.every(f=>!f.filename.endsWith(".yml")&&!f.filename.endsWith(".yml.txt")));
 return {checks,checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length};
}
