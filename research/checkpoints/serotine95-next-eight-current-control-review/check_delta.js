function checkDelta(input,H) {
 const results=[]; const record=(name,ok,details)=>results.push({name,passed:!!ok,...(details?{details}:{} )});
 const files={...input.baseline};
 record("exact58 sequential frames",input.delta.frames.length===58);
 const occurrence=(s,v)=>v.length?s.split(v).length-1:0;
 for(const [i,f] of input.delta.frames.entries()){
   const n=occurrence(files[f.file],f.before);
   record("forward frame "+i+": "+f.label,n===f.count,{observed:n,expected:f.count});
   if(n!==f.count)throw new Error("Forward frame occurrence mismatch at "+i);
   files[f.file]=files[f.file].split(f.before).join(f.after);
 }
 for(const k of Object.keys(files))record("whole current "+k,files[k]===input.current[k],H(files[k]));
 for(let i=input.delta.frames.length-1;i>=0;i--){
   const f=input.delta.frames[i],n=occurrence(files[f.file],f.after);
   record("inverse frame "+i+": "+f.label,n===f.count,{observed:n,expected:f.count});
   if(n!==f.count)throw new Error("Inverse frame occurrence mismatch at "+i);
   files[f.file]=files[f.file].split(f.after).join(f.before);
 }
 for(const k of Object.keys(files))record("whole baseline restored "+k,files[k]===input.baseline[k],H(files[k]));
 const blocks=s=>{const a=[...s.matchAll(/^(?:def|class) ([A-Za-z0-9_]+).*$/gm)];return Object.fromEntries(a.map((m,i)=>[m[1],s.slice(m.index,i+1<a.length?a[i+1].index:s.length)]));};
 const a=blocks(input.baseline.controller),b=blocks(input.current.controller),eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 record("exact ordered28 top-level blocks",Object.keys(a).length===28&&eq(Object.keys(a),Object.keys(b))&&eq(Object.keys(a),input.functions.blocks.map(x=>x.name)));
 const changed=[],literal=[];
 for(const p of input.functions.blocks){record("block "+p.name+" whole before/after/literal",eq(H(a[p.name]),p.before)&&eq(H(b[p.name]),p.after)&&(a[p.name]===b[p.name])===p.literal);(p.literal?literal:changed).push(p.name);}
 record("exact5 changed blocks",eq(changed,input.delta.changed_top_level_blocks)&&changed.length===5);
 record("exact23 literal blocks",eq(literal,input.delta.unchanged_top_level_blocks)&&literal.length===23);
 const method=(s,n)=>{const m=s.match(new RegExp("^    def "+n+"\\(.*$","m"));if(!m)throw Error("missing method");const rest=s.slice(m.index),end=rest.slice(1).search(/^    def /m);return end<0?rest:rest.slice(0,end+1);};
 const before=method(a.NativeGate,"stage"),after=method(b.NativeGate,"stage");
 record("strict native stage whole5290 bytes literal",before===after&&eq(H(before),input.functions.native_stage.before)&&eq(H(after),input.functions.native_stage.after)&&H(after).bytes===5290);
 const methods=[...b.NativeGate.matchAll(/^    def ([A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 record("NativeGate exact7 methods",eq(methods,["__init__","sources","objects","require_integrity","direct_dependencies","stage","execute"]));
 return {schema:"p196-root95-next-eight-exact-delta-review-v1",status:results.every(x=>x.passed)?"PASS":"FAIL",checks_passed:results.filter(x=>x.passed).length,checks_failed:results.filter(x=>!x.passed).length,results,original_endpoint_requests:0,native_processes:0,qualification:"Whole ordinary Git text reconstruction and source equivalence checks; no Python or Lean runtime execution."};
}
