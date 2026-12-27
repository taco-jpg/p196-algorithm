function verifyImmutableCustody(H,F,b,h,index,commits,trees,texts,binary) {
 const checks=[];const ck=(name,condition)=>checks.push({name,pass:!!condition});
 const fields=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
 const samePin=(a,c)=>a&&c&&a.git_blob===c.git_blob&&a.bytes===c.bytes&&a.sha256===c.sha256;
 const entries=t=>t.tree.map(e=>[e.path,e.mode,e.type,e.sha]).sort();
 function b64(s){
  const clean=s.replace(/[\r\n]/g,"");
  if(clean.length%4 || !/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(clean))throw new Error("invalid base64");
  const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
  const out=new Uint8Array(clean.length/4*3-(clean.endsWith("==")?2:clean.endsWith("=")?1:0));
  let k=0;
  for(let i=0;i<clean.length;i+=4){
   const x=(alphabet.indexOf(clean[i])<<18)|(alphabet.indexOf(clean[i+1])<<12)|
     ((clean[i+2]==="="?0:alphabet.indexOf(clean[i+2]))<<6)|
     (clean[i+3]==="="?0:alphabet.indexOf(clean[i+3]));
   if(k<out.length)out[k++]=(x>>>16)&255;
   if(k<out.length)out[k++]=(x>>>8)&255;
   if(k<out.length)out[k++]=x&255;
  }
  return out;
 }
 function pinBytes(a){
  const pre=H.utf8("blob "+a.length+"\0"),whole=new Uint8Array(pre.length+a.length);
  whole.set(pre);whole.set(a,pre.length);
  return {git_blob:H.sha1Bytes(whole),bytes:a.length,sha256:H.sha256Bytes(a)};
 }
 ck("candidate binding",h.commit===b.commit&&h.tree===b.tree&&h.sole_parent===b.sole_parent);
 const c=commits[b.commit],p=commits[b.sole_parent];
 ck("actual candidate commit",c&&c.sha===b.commit&&c.tree.sha===b.tree&&c.parents.length===1&&c.parents[0].sha===b.sole_parent);
 ck("actual parent tree",p&&p.tree.sha===b.parent_tree);
 ck("owned prefix and reference",h.owned_prefix===b.owned_prefix&&h.reserved_reference===b.reserved_reference);
 ck("exact addition count",b.exact_additions.length===b.exact_additions_count&&b.exact_additions_count>=1);
 ck("unique addition paths",new Set(b.exact_additions.map(x=>x.path)).size===b.exact_additions_count);
 for(const [sha,t]of Object.entries(trees)){
  ck("actual tree identity:"+sha,t.sha===sha&&!t.truncated);
  ck("independent tree hash:"+sha,F.checkpointTreeHash(H,t.tree)===sha);
 }
 for(const [sha,es]of Object.entries(b.expected_complete_trees))
  ck("complete tree:"+sha,JSON.stringify(entries(trees[sha]))===JSON.stringify(es.map(e=>[e.path,e.mode,e.type,e.sha]).sort()));
 const leaves=b.exact_additions.map(a=>({path:a.path.slice(b.owned_prefix.length+1),sha:a.pin.git_blob,mode:a.mode,type:"blob"}));
 ck("owned subtree hash",F.checkpointNestedTree(H,leaves).sha===b.owned_tree);
 let child=b.owned_tree;
 for(const a of b.old_ancestor_boundaries.slice().reverse()){
  const old=trees[a.tree_sha],m=new Map(old.tree.map(e=>[e.path,e]));
  ck("existing owned path absent at deepest",a.path!=="research/checkpoints"||!m.has(a.target_child));
  m.set(a.target_child,{path:a.target_child,mode:"040000",type:"tree",sha:child});
  child=F.checkpointTreeHash(H,[...m.values()]);
  ck("only authorized ancestor substitution:"+a.path,!!trees[child]);
 }
 ck("exact reconstructed root",child===b.tree);
 ck("index self excluded",index.index_self_excluded===true&&index.files.length===b.exact_additions_count-1);
 for(const f of index.files){
  const a=b.exact_additions.find(x=>x.path===f.path);
  ck("index entry:"+f.path,!!a&&samePin(a.pin,f.pin)&&a.encoding===f.encoding&&a.mode===f.mode);
 }
 const compressed=b.exact_additions.filter(a=>a.encoding==="base64");
 ck("one compressed original",compressed.length===1);
 for(const a of b.exact_additions){
  ck("addition namespace:"+a.path,a.path.startsWith(b.owned_prefix+"/")&&a.mode==="100644");
  if(a.encoding!=="base64")ck("complete original text:"+a.path,typeof texts[a.pin.git_blob]==="string"&&samePin(H.pin(texts[a.pin.git_blob]),a.pin));
 }
 const raw=b64(binary.content),compressedPin=pinBytes(raw);
 ck("compressed metadata binding",binary.sha===compressed[0].pin.git_blob&&binary.encoding==="base64");
 ck("compressed full bytes",samePin(compressedPin,compressed[0].pin));
 const loc=JSON.parse(texts[h.object_locators.git_blob]);
 const auth=JSON.parse(texts[h.authentication.git_blob]);
 const result=JSON.parse(texts[h.result.git_blob]);
 ck("one original object",loc.objects.length===1);
 const obj=loc.objects[0],env=JSON.parse(texts[obj.original_envelope.git_blob]);
 ck("original envelope compressed",samePin(pinBytes(b64(env.data)),compressedPin));
 ck("locator exact committed path",obj.retained_path===compressed[0].path);
 ck("locator compressed identity",samePin(obj.compressed,compressedPin));
 ck("source immutable",samePin(obj.source,b.exact_additions.find(x=>x.path.endsWith("/SOURCE.lean.txt")).pin));
 ck("successful original process",obj.original_execution.returncode===0&&obj.original_execution.termination===null);
 ck("three exact original print rows",obj.printed_axioms.length===3&&obj.printed_axioms.every(p=>p.axioms.every(a=>["propext","Classical.choice","Quot.sound"].includes(a))));
 ck("pending raw identity mandatory",obj.raw_decode_and_identity_verification==="PENDING_REQUIRED_BEFORE_INSTALL"&&h.raw_decode_and_installation==="MANDATORY_PENDING_BEFORE_REUSE");
 ck("no canonical or ledger adoption",!obj.canonical_acceptance&&!obj.ledger_adoption&&!h.canonical_acceptance&&!h.ledger_adoption);
 ck("original run binding",h.original_run.run_id===loc.original_run.run_id&&h.original_run.job_id===loc.original_run.job_id&&h.original_run.head_sha===b.sole_parent);
 ck("no extra original or native",b.custody_raw_gzip_decodes===0&&b.custody_native_invocations===0&&b.custody_original_acquisitions===0&&b.reference_mutations===0);
 ck("Forward qualification preserved",h.inherited_forward_qualification==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY"&&b.qualification.inherited_forward==="QUALIFIED_LOCAL_DIAGNOSTIC_ONLY");
 ck("official authentication status",auth.status==="OFFICIAL_PROCESS_AND_THREE_AXIOM_PRINTS_AUTHENTICATED_RAW_OBJECT_PENDING");
 return {schema:"p196-independent-immutable-custody-metadata-review-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks,failures:checks.filter(x=>!x.pass),candidate:b.commit,tree:b.tree,parent:b.sole_parent,full_text_count:b.exact_additions_count-1,compressed:compressedPin,scope:{raw_gzip_decodes:0,native_invocations:0,original_endpoint_requests:0}};
}
