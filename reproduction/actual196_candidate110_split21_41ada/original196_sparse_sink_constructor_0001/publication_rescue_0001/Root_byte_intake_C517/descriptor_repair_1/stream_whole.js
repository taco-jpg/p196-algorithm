async function executeOneRescueStreamingWhole(o){
 const H=eval(load("rootHashModuleCode")+";({describe})"),P=eval("("+load("rootPublishTextsFn")+")");
 const group=load(o.groups_key).find(x=>x.index===o.index);if(!group)throw Error("Unknown multipart group");
 const d=group.descriptor,key=o.key+":stream_fixed:"+String(o.index).padStart(3,"0");
 if(load(key+"Closed"))throw Error("Whole stream scope already closed");
 if(load("rootOriginal196RescueStreaming0001RootAdoption")?.status!=="PASS_ROOT_ORIGINAL196_RESCUE_STREAMING_SOURCE_ONLY")throw Error("Helper acceptance");
 const source=load("rootOriginal196RescueStreaming0001SourceRaw"),sourcePin=H.describe(source);
 if(sourcePin.bytes!==12822||sourcePin.git_blob!=="1200363d83697c20b41f337379d8e1435e6b755a"||sourcePin.sha256!=="f0798e5bd9ef88b0c480a4ab5e92cf620a25b8094a6fff96f478c1ce1279000c")throw Error("Exact helper source");
 const f=load("rootOriginal196RescueManifestReader0001ActualResult").ordered_files.find(f=>f.logical_path===d.path);
 const projection={path:f.logical_path,bytes:f.bytes,sha256:f.sha256,computed_git_blob:f.computed_git_blob,git_blob:f.git_blob,representation:f.representation,parts:f.parts.map(({ordinal,offset,bytes,sha256,git_blob,path})=>({ordinal,offset,bytes,sha256,git_blob,path})),semantic_acceptance:f.semantic_acceptance};
 if(JSON.stringify(projection)!==JSON.stringify(d))throw Error("Saved descriptor mismatch");
 store(key+"Closed",true);store(key+"Invocation",{checkpoint:o.checkpoint,adoption:"ccd9b54d97c5212133de04c8b548e6842407f5c8",source:sourcePin,file:d,aliases:group.aliases,factory_calls:1,begin_calls:1,append_limit:d.parts.length,decode_limit:d.parts.length,finish_limit:1,new_acquisitions:0,subjects:0});
 const api=eval(source+";makeRescueOrderedBinaryWholeFileVerifier")();let state=api.beginFile(d),previous=o.parent,tree=o.tree,lastStatePin=null;
 async function preserve(ordinal,receipt){
  const stateRaw=JSON.stringify(state)+"\n",stateName="part_"+String(ordinal).padStart(3,"0")+".state.json",texts={[stateName]:stateRaw};
  if(ordinal===0)texts["invocation.json"]=JSON.stringify(load(key+"Invocation"))+"\n";
  if(receipt)texts["part_"+String(ordinal).padStart(3,"0")+".receipt.json"]=JSON.stringify(receipt)+"\n";
  const po={key:key+"State"+ordinal+"Publication",parent:previous,base_tree:tree,prefix:o.prefix+"/file_"+String(o.index).padStart(3,"0"),texts,message:"Preserve exact rescue byte stream "+o.index+" part "+ordinal};
  store(po.key+"Options",po);const p=await P(po);previous=p.commit;tree=p.tree;lastStatePin=p.rows.find(r=>r.path===stateName);
  store(key+"State",state);store(key+"StateRaw",stateRaw);store(key+"LastPublication",{...p,prefix:po.prefix,ordinal,state_pin:lastStatePin});
 }
 await preserve(0,null);
 for(const p of d.parts){
  if(H.describe(JSON.stringify(state)+"\n").sha256!==lastStatePin.sha256)throw Error("Saved state authentication");
  const sk=key+"Part"+p.ordinal;if(load(sk+"Closed"))throw Error("Part stream slot closed");store(sk+"Closed",true);
  const part=load(o.key+":part:"+p.git_blob+"Verified");if(!part||part.bytes!==p.bytes||part.sha256!==p.sha256||part.git_blob!==p.git_blob)throw Error("Part not fully acquired");
  let bytes;if(part.raw_encoding==="base64")bytes=api.decodeBase64Part(load(part.raw_storage_key),p.bytes);else{const v=unescape(encodeURIComponent(load(part.raw_storage_key)));if(v.length!==p.bytes)throw Error("UTF8 part length");bytes=new Uint8Array(v.length);for(let j=0;j<v.length;j++)bytes[j]=v.charCodeAt(j);}
  const result=api.appendPart(d,state,bytes);bytes=null;state=result.state;store(sk+"Receipt",result.receipt);store(sk+"State",state);await preserve(p.ordinal,result.receipt);
 }
 store(key+"FinishClosed",true);const receipt=api.finishFile(d,state),accepted={...receipt,logical_paths:group.aliases,source_descriptor:d,helper_source:sourcePin,helper_adoption:"ccd9b54d97c5212133de04c8b548e6842407f5c8",checkpoint:o.checkpoint,complete_part_states_parent:previous,actual_factory_calls:1,actual_begin_calls:1,actual_finish_calls:1};
 store(key+"WholeReceipt",accepted);store(key+"WholeReceiptRaw",JSON.stringify(accepted)+"\n");
 const po={key:key+"WholePublication",parent:previous,base_tree:tree,prefix:o.prefix+"/file_"+String(o.index).padStart(3,"0"),texts:{"whole_receipt.json":load(key+"WholeReceiptRaw")},message:"Verify complete original196 rescue multipart file "+o.index};
 store(po.key+"Options",po);const p=await P(po);store(o.key+"LastWholePublication",{...p,prefix:po.prefix,index:o.index,receipt:accepted});return {index:o.index,bytes:d.bytes,status:receipt.status,publication:p};
}
