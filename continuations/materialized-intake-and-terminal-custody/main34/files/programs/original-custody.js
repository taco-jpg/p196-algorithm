return async function(H,P,tools,store,load,maximumParts=1){
 const domain=load("Main34:nongenerated-domain"),expected=load("Main34:expected-body-pins");
 const reuse=new Map(load("Main34:prior-matching-candidates").map(r=>[r.identity.git_blob,r]));
 let state=load("Main34:body-custody-state")||{schema:"p196.Main34.complete-body-custody-state.v1",cursor:0,parts:[],records:[],reused:[],failures:[]};
 const keep=new Set((load("Main34:root-metadata-rows")||[]).concat(load("Main34:selected-context-rows")||[]).map(r=>r.after.sha));
 for(const r of domain)if(r.occurrences.some(o=>/\/checkpoint162_native\/(README\.md|native162_driver\.py|runtime_bootstrap\.py|native162-inputs\.json)$/.test(o.path)))keep.add(r.sha);
 const same=(a,b)=>a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 function analysis(text,row){
  const paths=[...new Set(row.occurrences.map(x=>x.path))],lean=paths.some(p=>/\.lean(?:\.txt)?$/.test(p));
  const exec=paths.some(p=>/\.(?:py|sh|js|yml|yaml)$/.test(p));
  const a={opaque_base64_transport:paths.some(p=>/\.b64(?:\.txt)?$/.test(p)),inert_destination_required:exec,archived_Lean:lean};
  if(lean){a.imports=text.split("\n").filter(x=>/^import\s/.test(x));a.namespaces=text.split("\n").filter(x=>/^namespace\s/.test(x));a.declaration_headers=text.split("\n").filter(x=>/^(?:noncomputable\s+)?(?:private\s+)?(?:theorem|def|lemma|structure|inductive|abbrev)\s/.test(x));}
  if(paths.some(p=>p.endsWith(".json"))){try{const j=JSON.parse(text);a.JSON_schema=j?.schema??null;a.JSON_status=j?.status??null;a.top_level_keys=typeof j==="object"&&j!==null?Object.keys(j):[];}catch(e){a.JSON_parse_observation=String(e);}}
  return a;
 }
 let published=0;
 while(state.cursor<domain.length&&published<maximumParts){
  const chosen=[];let bytes=0,start=state.cursor,at=state.cursor;
  while(at<domain.length){
   const row=domain[at];if(reuse.has(row.sha)){const r=reuse.get(row.sha);if(r.identity.bytes!==row.bytes)throw Error("Exact previous reuse size");
    state.reused.push({...r,occurrences:row.occurrences,source:"0b60c72a1fd4547e944fe6ff28c16f07f32aa77c",basis:"Accepted complete Main33 source/body custody; fresh selected canonical typed-path join is separately required."});at++;continue;}
   if(chosen.length&&bytes+row.bytes>1500000)break;
   chosen.push({row,index:at});bytes+=row.bytes;at++;
   if(bytes>=1500000)break;
  }
  if(!chosen.length){state.cursor=at;store("Main34:body-custody-state",state);continue;}
  const complete=[];
  for(let k=0;k<chosen.length;k+=8){
   const batch=chosen.slice(k,k+8);
   const results=await Promise.allSettled(batch.map(async({row,index})=>{
    let held=load("Main34:body:"+row.sha),fresh=false;
    if(!held){const z=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:row.sha});
     const text=z.structuredContent?.content;if(typeof text!=="string")throw Error("Missing full UTF8 original "+row.sha);
     held={identity:H.pin(text),text};fresh=true;
    }
    const actual=H.pin(held.text);
    if(actual.git_blob!==row.sha||actual.bytes!==row.bytes)throw Error("Complete original Git/size mismatch "+row.sha);
    if(expected[row.sha]&&!same(actual,expected[row.sha]))throw Error("Original manifest expectation mismatch "+row.sha);
    return {index,identity:actual,complete_utf8:held.text,occurrences:row.occurrences,expected_identity:expected[row.sha]||null,custody:fresh?"fresh ordinary immutable Git whole body":"already held exact whole original body",analysis:analysis(held.text,row)};
   }));
   for(let i=0;i<results.length;i++){const x=results[i];if(x.status!=="fulfilled"){state.failures.push({cursor:start,sha:batch[i].row.sha,error:String(x.reason),no_source_change:true});store("Main34:body-custody-state",state);throw x.reason;}complete.push(x.value);}
  }
  complete.sort((a,b)=>a.index-b.index);
  const part={schema:"p196.Main34.complete-original-bodies.v1",base:"9b8209e865bf78c5108dc6fa548de3c27adde983",head:"7f5b07e918a796f320152df49987aa22bf8cdeca",part_index:state.parts.length,records:complete};
  const raw=JSON.stringify(part,null,2)+"\n",key="Main34:body-part:"+state.parts.length;
  const pub=await P.publish(raw,key);
  state.parts.push({index:part.part_index,identity:pub.identity,records:complete.length,original_bytes:complete.reduce((s,r)=>s+r.identity.bytes,0)});
  for(const c of complete){const {complete_utf8,...metadata}=c;state.records.push({...metadata,part_index:part.part_index});
   if(keep.has(c.identity.git_blob))store("Main34:body:"+c.identity.git_blob,{identity:c.identity,text:c.complete_utf8});
   else store("Main34:body:"+c.identity.git_blob,null);
  }
  state.cursor=at;store("Main34:body-custody-state",state);
  store(key,{identity:pub.identity,whole_hosted_readback:true});store(key+":intent",{identity:pub.identity,status:"PUBLISHED_COMPLETE_READBACK"});
  published++;
 }
 return {cursor:state.cursor,total:domain.length,complete_new_records:state.records.length,reused:state.reused.length,parts:state.parts.length,original_bytes:state.records.reduce((s,r)=>s+r.identity.bytes,0),complete:state.cursor===domain.length};
};