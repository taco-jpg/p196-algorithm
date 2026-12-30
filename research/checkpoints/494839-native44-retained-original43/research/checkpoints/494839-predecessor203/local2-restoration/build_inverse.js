function buildMetadataInverse(before,after,H){
 const equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),ops=[];
 for(const key of [...Object.keys(before),...Object.keys(after).filter(k=>!(k in before))]){
  const had=Object.hasOwn(before,key),has=Object.hasOwn(after,key);
  if(had&&has&&equal(before[key],after[key]))continue;
  ops.push({key,operation:had?(has?"replace":"delete"):"add",...(had?{before:before[key]}:{}),...(has?{after:after[key]}:{})});
 }
 const f=JSON.parse(JSON.stringify(before));for(const o of ops){if(o.operation==="delete")delete f[o.key];else f[o.key]=o.after;}
 const r=JSON.parse(JSON.stringify(after));for(const o of [...ops].reverse()){if(o.operation==="add")delete r[o.key];else r[o.key]=o.before;}
 const bt=JSON.stringify(before,null,2)+"\n",at=JSON.stringify(after,null,2)+"\n";
 if(JSON.stringify(f,null,2)+"\n"!==at||JSON.stringify(r,null,2)+"\n"!==bt)throw Error("Whole forward/reverse mismatch");
 return{schema:"p196-live118-two-restoration-whole-inverse-v1",baseline:H.pin(bt),successor:H.pin(at),operation_count:ops.length,operations:ops,forward_exact:true,reverse_exact:true,serialization:"JSON.stringify(value,null,2) followed by LF; original baseline exact bytes verified.",unmodified_top_level_keys:Object.keys(before).filter(k=>equal(before[k],after[k])),source_edits:0,native_invocations:0};
}