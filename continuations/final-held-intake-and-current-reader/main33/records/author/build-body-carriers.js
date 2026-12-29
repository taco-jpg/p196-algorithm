return function(H,P,B,store,load){
 const prefix="research/checkpoints/2fda-native-symbolic/checkpoint161_continuation/";
 const selected=load("Main33:original:selected");
 const mf=JSON.parse(load("Main33:context:d2c45dcfd4b3a654d1ece0a833fb9696e241abe7").text);
 const expected=new Map(Object.entries(mf.files).map(([p,v])=>[prefix+p,v]));
 const protectedBodies=new Set((load("Main33:context-paths")||[]).map(r=>r.after?.sha||r.sha));
 let state=load("Main33:body-custody:state")||{schema:"main33-complete-literal-body-custody-v1",next:0,parts:[],records:[],pending:[],pending_bytes:0,checks:0};
 const J=x=>JSON.stringify(x,null,2)+"\n";
 function summarize(v,row){
  const t=v.text,meta={path:row.path,identity:v.identity,mode:row.after.mode};
  if(row.path.endsWith(".lean.txt")){
   meta.imports=[...t.matchAll(/^import\s+([^\n]+)$/gm)].map(m=>m[1]);
   meta.public_declaration_lines=t.split("\n").filter(s=>/^(?:(?:protected|noncomputable)\s+)*(?:theorem|def|abbrev|structure|inductive|class|instance|axiom|opaque)\b/.test(s.trim())&&!/^\s*private\b/.test(s));
  }
  if(row.path.endsWith(".json")){const x=JSON.parse(t);meta.json_shape={schema:x.schema??null,status:x.status??x.verdict??null,keys:Object.keys(x).slice(0,50)};}
  if(/\.(py|js)$/.test(row.path))meta.executable_snapshot={standalone_source:true,inert_destination_required:true,first_lines:t.split("\n").slice(0,8)};
  return meta;
 }
 async function flush(){
  if(!state.pending.length)return;
  const index=state.parts.length,body=J({schema:"main33-complete-original-body-part-v1",index,original_tip:"9b8209e865bf78c5108dc6fa548de3c27adde983",records:state.pending});
  const key="Main33:bodies:part-"+index;
  const held=load(key);
  let rec;
  if(held?.identity&&held.whole_literal_readback){if(H.pin(body).git_blob!==held.identity.git_blob)throw Error("Sealed part mismatch");rec=held;}
  else{rec=await P.publish(body,key);}
  const desc={index,identity:rec.identity,count:state.pending.length,records:state.pending.map(r=>({path:r.original_path,identity:r.identity,mode:r.mode}))};
  state.parts.push(desc);store(key,{identity:rec.identity,whole_literal_readback:true,complete_body_hosted:true});
  store(key+":intent",null);store(key+":create-provider",null);
  for(const r of state.pending){if(!protectedBodies.has(r.identity.git_blob)&&!r.original_path.endsWith(".lean.txt")&&!/\.(py|js)$/.test(r.original_path))store("Main33:body:"+r.identity.git_blob,null);}
  state.pending=[];state.pending_bytes=0;store("Main33:body-custody:state",state);
 }
 async function batch(n=12){
  const chunk=selected.slice(state.next,state.next+n);
  const rs=await Promise.allSettled(chunk.map(r=>B.fetch(r)));
  for(let i=0;i<rs.length;i++){if(rs[i].status!=="fulfilled")throw rs[i].reason;
   const r=chunk[i],v=rs[i].value,e=expected.get(r.path);
   if(e&&(e.blob!==v.identity.git_blob||e.bytes!==v.identity.bytes||e.sha256!==v.identity.sha256))throw Error("Original manifest differs: "+r.path);
   const partRecord={original_path:r.path,original_commit:"9b8209e865bf78c5108dc6fa548de3c27adde983",mode:r.after.mode,identity:v.identity,complete_utf8:v.text};
   const size=H.utf8(J(partRecord)).length;
   if(size>3*1024*1024)throw Error("Body part too large");
   if(state.pending.length&&state.pending_bytes+size>2*1024*1024)await flush();
   const meta=summarize(v,r);meta.manifest_expectation=e||null;meta.part_index=state.parts.length;
   state.records.push(meta);state.pending.push(partRecord);state.pending_bytes+=size;state.next++;state.checks+=e?4:3;
   store("Main33:body-custody:state",state);
  }
  if(state.next===selected.length)await flush();
  return {next:state.next,total:selected.length,parts:state.parts.length,pending:state.pending.length,pending_bytes:state.pending_bytes,checks:state.checks};
 }
 return {batch,flush};
}