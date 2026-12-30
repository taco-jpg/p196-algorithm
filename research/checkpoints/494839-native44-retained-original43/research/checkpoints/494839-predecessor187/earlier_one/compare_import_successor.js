function compareImportSuccessor(before,after,oldApi,newApi,refs,idx,inverse,H){
 const checks=[];function ck(name,pass,details=null){checks.push({name,pass:!!pass,details});if(!pass)throw Error(name);}
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const op=inverse.operations[0],i=op.character_offset;
 ck("one operation",inverse.operations.length===1);
 ck("whole forward",before.text.slice(0,i)+op.after+before.text.slice(i)===after.text);
 ck("whole inverse",after.text.slice(0,i)+after.text.slice(i+op.after.length)===before.text);
 ck("inserted block equals explicit phases",op.after===Array.from({length:14},(_,j)=>"import P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+(j+22)+"\n").join(""));
 ck("exact 854-byte import addition",after.pin.bytes-before.pin.bytes===854);
 ck("before pin",equal(H.pin(before.text),before.pin));
 ck("after pin",equal(H.pin(after.text),after.pin));
 ck("native uninvoked",newApi.status==="SOURCE_ONLY_NOT_INVOKED");
 ck("all full API counts unchanged",equal(oldApi.counts,newApi.counts));
 const rr=new Map(refs.map(d=>[d.module,d]));rr.set(newApi.source_identities[0].module,{...after,module:newApi.source_identities[0].module});
 const oldRecords=[...oldApi.own,...oldApi.called],records=[...newApi.own,...newApi.called];
 for(let j=0;j<records.length;j++){
  const a=oldRecords[j],b=records[j],d=rr.get(b.module);
  ck("same name "+b.qualified_name,a.qualified_name===b.qualified_name);
  for(const key of ["full","type","separator","body"])ck("same "+key+" "+b.qualified_name,a[key]===b[key]);
  for(const key of ["full_pin","type_pin","body_pin"])ck("same "+key+" "+b.qualified_name,equal(a[key],b[key]));
  ck("current source interval "+b.qualified_name,d.text.slice(b.char_start,b.char_end)===b.full);
  ck("current byte interval "+b.qualified_name,H.utf8(d.text.slice(0,b.char_start)).length===b.byte_start&&H.utf8(d.text.slice(0,b.char_end)).length===b.byte_end);
  ck("current source identity "+b.qualified_name,equal(d.pin,b.source));
  ck("reconstruction "+b.qualified_name,b.type+b.separator+b.body===b.full);
 }
 const currentSuffix=refs.find(d=>d.module.endsWith("ResidualPhase36Reuse"));
 ck("canonical suffix has no early step import",!/^import .+EarlierStep(?:2[2-9]|3[0-5])$/m.test(currentSuffix.text));
 ck("canonical suffix omits EarlierFinite",!/^import .+EarlierFinite$/m.test(currentSuffix.text));
 for(let s=22;s<=35;s++){
  const module="P196.W20ScalarT240.Terminal22Preimage171EarlierStep"+s;
  ck("direct import "+s,after.text.includes("import "+module+"\n"));
  ck("current imported source pin "+s,equal(rr.get(module).pin,idx.records.find(r=>r.module===module).pin));
 }
 ck("same exact print commands",equal(before.text.match(/^#print .+$/gm),after.text.match(/^#print .+$/gm)));
 ck("same namespace through end",before.text.slice(before.text.indexOf("namespace "))===after.text.slice(after.text.indexOf("namespace ")));
 return {schema:"p196-earlier-one22-import-successor-comparison-v1",status:"PASS_STATIC_SOURCE_ONLY",before:before.pin,after:after.pin,canonical_suffix:currentSuffix.pin,counts:{checks:checks.length,failed:0,import_insertions:14,unchanged_own_declarations:1,unchanged_reference_records:55},checks,qualification:{new_finite_evaluation:0,native_invocation:0,source_invocation:0,previous_native_qualifications:"UNCHANGED"}};
}
