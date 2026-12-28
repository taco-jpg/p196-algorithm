function deriveRepairProgram(s,D,H,path,extra=[],unchanged=false){
 if(s.derivations[path])throw Error("Already derived "+path);
 const f=s.files,original=D[path].raw;if(typeof original!=="string")throw Error("Missing exact donor program "+path);
 let raw=original;const operations=[];
 function rep(before,after,label,required=true){
  if(before===after)return;const count=raw.split(before).length-1;if(!count){if(required)throw Error("Missing exact span "+path+" "+label);return;}
  const offsets=[];let i=0;while((i=raw.indexOf(before,i))!==-1){offsets.push(i);i+=before.length;}
  const before_pin=H.describe(raw);raw=raw.split(before).join(after);
  operations.push({kind:"exact_literal_substitution",label,before,after,count,utf16_offsets_before:offsets,before_pin,after_pin:H.describe(raw)});
 }
 if(!unchanged){for(const[a,b]of s.replacements)rep(a,b,"Current changed source or isolated scope",false);for(const a of extra)rep(...a);}
 let inverse=raw;
 for(const op of operations.slice().reverse()){let delta=0;const offsets=op.utf16_offsets_before.map(x=>{const y=x+delta;delta+=op.after.length-op.before.length;return y;});
 for(const at of offsets.reverse()){if(inverse.slice(at,at+op.after.length)!==op.after)throw Error("Inverse span "+path);inverse=inverse.slice(0,at)+op.before+inverse.slice(at+op.after.length);}}
 if(inverse!==original)throw Error("Inverse mismatch "+path);
 f["donor_inputs/"+path]={pin:D[path].pin,raw:original,existing:true};f[path]={raw,pin:H.describe(raw),existing:unchanged};
 const rec={schema:"p196.nine_alias.repair1.exact_program_derivative.v1",source_path:path,donor_commit:s.config.donor_commit,donor_pin:D[path].pin,current_pin:f[path].pin,operation_count:operations.length,substitutions:operations.reduce((n,x)=>n+x.count,0),operations,inverse_exact:true,unchanged,subject_program_evaluated:false};
 s.derivations[path]=rec;const rr=JSON.stringify(rec,null,2)+"\n";f["derivations/"+path.replaceAll("/","__")+".json"]={raw:rr,pin:H.describe(rr),existing:false};return rec;
}
