function peerRepair04Custody(i, fingerprint) {
 const checks=[], eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const C=(name,ok,details)=>checks.push({name,status:ok?"PASS":"FAIL",...(details?{details}:{})});
 const doc=k=>JSON.parse(i[k].body), pin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob_sha1===b.git_blob_sha1;
 const count=(s,t)=>s.split(t).length-1;
 const target=s=>{const l=s.split("\n").find(x=>x.startsWith("TARGETS = json.loads("));return JSON.parse(JSON.parse(l.slice("TARGETS = json.loads(".length,-1)));};
 const commands=s=>s.split("\n").filter(x=>x.trimStart().startsWith("#"));
 const imports=s=>[...s.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(x=>x[1]);
 function replaceGroups(s,groups,reverse) {
  for(const g of (reverse?[...groups].reverse():groups)) {
   const a=reverse?g.new_text:g.old_text,b=reverse?g.old_text:g.new_text;
   if(count(s,a)!==g.occurrences)throw Error("Context count: "+g.label);
   s=s.split(a).join(b);
  } return s;
 }
 function jsonPatch(body,delta,reverse) {
  let v=JSON.parse(body);const at=p=>p.reduce((x,k)=>x[k],v);
  for(const o of (reverse?[...delta.operations].reverse():delta.operations)){
   if(!o.path.length)throw Error("Root metadata replacement");
   const p=at(o.path.slice(0,-1)),k=o.path.at(-1),a=reverse?"after":"before",b=reverse?"before":"after",exists=Object.hasOwn(p,k);
   if(exists!==o[a+"_exists"]||(exists&&!eq(p[k],o[a])))throw Error("Metadata preimage: "+o.path.join("."));
   if(o[b+"_exists"])p[k]=JSON.parse(JSON.stringify(o[b]));else delete p[k];
  }
  for(const o of delta.orders){
   const old=at(o.path),keys=reverse?o.before:o.after;
   if(Array.isArray(old)||!eq(Object.keys(old).sort(),[...keys].sort()))throw Error("Metadata keyset");
   const n=Object.fromEntries(keys.map(k=>[k,old[k]]));
   if(!o.path.length)v=n;else at(o.path.slice(0,-1))[o.path.at(-1)]=n;
  }return JSON.stringify(v,null,2)+"\n";
 }
 try {
  const pre=i.prelabel,pc=JSON.parse(pre.carrier.body),pi=JSON.parse(pre.index.body),pr=JSON.parse(pre.readback.body);
  const d=doc("successor_descriptor"),c=doc("successor_carrier"),ix=doc("successor_index"),rb=doc("successor_readback"),delta=doc("delta");
  const incr=delta.current_peer_locator_correction.exact_incremental;
  C("Original eleven-body carrier remains exact",pc.files.length===11&&pc.files.every(x=>pin(fingerprint(x.text),x.pin)));
  const aliases={baseline_runner:"old_runner",baseline_workflow:"old_workflow",baseline_template:"old_template",baseline_closure:"old_closure",baseline_installation:"old_installation",baseline_manifest:"manifest",baseline_identities:"identities",baseline_peer:"old_control_peer",source:"source",audit:"audit",peer:"source_peer"};
  C("Original eleven direct origins bind independent complete inputs",pi.direct_origins.length===11&&pi.direct_origins.every(x=>pin(x.pin,i[aliases[x.key]].pin)));
  C("Original whole-readback remains exact",pr.entries.length===14&&pr.entries.every(x=>{const member=pc.files.find(f=>f.key===x.key);return pin(x.pin,member?member.pin:pre[x.key].pin);}));
  C("Current descriptor binds all five operative files",["runner","workflow","template","closure","installation"].every(k=>pin(d.current_files[k],i[k].pin)));
  C("Current descriptor binds current custody and historical predecessor",pin(d.main,i.author_main.pin)&&pin(d.delta,i.delta.pin)&&pin(d.index,i.successor_index.pin)&&pin(d.carrier,i.successor_carrier.pin)&&pin(d.source_peer,i.source_peer.pin)&&pin(d.prior_descriptor,pre.descriptor.pin));
  C("Additive carrier binds exact historical carrier and four bodies",pin(c.baseline_carrier,pre.carrier.pin)&&c.files.length===4&&c.files.every(x=>pin(fingerprint(x.text),x.pin)));
  const current=Object.fromEntries(c.exact_new_files.map(x=>[x.key,x.pin]));
  const map={evidence:"author_evidence",main:"author_main"};
  C("Additive carrier binds all nine current bodies",c.exact_new_files.length===9&&c.exact_new_files.every(x=>{const member=c.files.find(y=>y.key===x.key);return pin(x.pin,member?fingerprint(member.text):i[map[x.key]||x.key].pin);}));
  C("Current bounded index retains old descriptor/carrier/index",eq(ix.current_files,c.exact_new_files)&&pin(ix.original_complete_descriptor,pre.descriptor.pin)&&pin(ix.original_carrier,pre.carrier.pin)&&pin(ix.original_index,pre.index.pin));
  C("Current readback binds its twelve complete entries",rb.all_exact&&rb.entries.length===12&&rb.entries.every(x=>pin(x.pin,current[x.key]||i["successor_"+x.key].pin)));
  for(const k of ["runner","workflow"])C(k+" incremental label correction exact both directions",replaceGroups(pre[k].body,incr[k].groups,false)===i[k].body&&replaceGroups(i[k].body,incr[k].groups,true)===pre[k].body);
  for(const x of incr.documents)C(x.key+" incremental metadata correction exact both directions",jsonPatch(pre[x.key].body,x.delta,false)===i[x.key].body&&jsonPatch(i[x.key].body,x.delta,true)===pre[x.key].body);
  C("Correction is metadata-only with original source authority retained",delta.current_peer_locator_correction.source_or_proof_changed===false&&delta.current_peer_locator_correction.gate_changed===false&&pin(delta.current_peer_locator_correction.before_descriptor,pre.descriptor.pin)&&pin(delta.current_peer_locator_correction.before_main,pre.author_main.pin));
  C("Author checks remain separately labelled retained58 plus focused25",d.retained_comparisons===58&&d.focused_correction_comparisons===25&&doc("old_control_peer").current_comparisons===50&&d.native===0);
 }catch(e){C("Independent custody exception",false,{error:String(e)});}
 return {schema:"p196-independent-lower8-repair04-custody-comparisons-v1",comparisons:checks.length,passed:checks.filter(x=>x.status==="PASS").length,failed:checks.filter(x=>x.status==="FAIL"),checks,old_suites_repeated:0,author_suites_repeated:0,native_executions:0};
}
