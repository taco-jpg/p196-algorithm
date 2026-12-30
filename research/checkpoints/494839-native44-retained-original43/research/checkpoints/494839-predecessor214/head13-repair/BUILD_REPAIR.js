function repairHead13Native33Projection(load,store,H) {
  const before=load("head13/controller"),helper=load("head13/compat_helper").raw;
  const anchor="def authenticate_forward_official_originals(manifest, gate, output):\n";
  const oldCall='        result["authenticated_recent_originals"] = authenticate_recent_originals(\n            manifest, recent_api, recent_metadata)\n';
  const newCall='        result["authenticated_recent_originals"] = authenticate_head13_native33_originals(\n            manifest, recent_api, recent_metadata)\n';
  const operations=[
    {reason:"Add strict current57-to-historical55 metadata-only projection with both legacy rows and official Forward same-object binding.",before:anchor,after:helper+anchor,count:1},
    {reason:"Use the corrected wrapper at the sole main authentication call. Restoration still uses the complete unchanged current57 manifest.",before:oldCall,after:newCall,count:1}
  ];
  let raw=before.raw;
  for(const op of operations){if(raw.split(op.before).length!==2)throw Error("Repair region not unique");raw=raw.replace(op.before,op.after);}
  let back=raw;for(const op of [...operations].reverse()){if(back.split(op.after).length!==2)throw Error("Repair inverse region not unique");back=back.replace(op.after,op.before);}
  if(back!==before.raw)throw Error("Projection repair whole inverse");
  const pin=H.pin(raw);store("head13/controller_compat",{raw,pin,status:"PREPARED"});
  const inverse={schema:"p196-head13-native33-compatibility-repair-whole-inverse-v1",status:"SOURCE_ONLY_NOT_INVOKED",baseline:before.pin,current:pin,operations,whole_forward_exact:true,whole_inverse_exact:true,restoration:load("head13/restoration").pin,scope_unchanged:true,actual_function_invocations:0,original_unchanged_authentication_contract:{current_objects:55,selected_prior:53,complete_prior_history:153},current_outer_scope:{originals:57,subjects:2,prints:6,fixtures:37}};
  const ir=JSON.stringify(inverse,null,2)+"\n";store("head13/controller_compat_inverse",{raw:ir,value:inverse,pin:H.pin(ir),status:"PREPARED"});
  function blocks(text){const starts=[...text.matchAll(/^(?:def|class)\s+([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return starts.map((m,i)=>({name:m[1],raw:text.slice(m.index,i+1<starts.length?starts[i+1].index:text.length)}));}
  const oldBlocks=blocks(before.raw),newBlocks=blocks(raw),oldMap=new Map(oldBlocks.map(x=>[x.name,x.raw]));
  const unchanged=[],changed=[],added=[];
  for(const b of newBlocks){if(!oldMap.has(b.name))added.push(b.name);else if(oldMap.get(b.name)===b.raw)unchanged.push(b.name);else changed.push(b.name);}
  if(oldBlocks.length!==40||newBlocks.length!==41||unchanged.length!==39||changed.join()!=="main"||added.join()!=="authenticate_head13_native33_originals")throw Error("Exact controller body change set");
  const api={schema:"p196-head13-native33-compatibility-repair-complete-api-v1",baseline:before.pin,current:pin,restoration:load("head13/restoration").pin,unchanged_complete_blocks:unchanged,changed_complete_blocks:changed,added_complete_blocks:added,before_blocks:oldBlocks.map(b=>({name:b.name,pin:H.pin(b.raw),complete_text:b.raw})),after_blocks:newBlocks.map(b=>({name:b.name,pin:H.pin(b.raw),complete_text:b.raw})),new_helper_signature:"authenticate_head13_native33_originals(manifest, api, metadata)",new_helper_calls:["require","dict","len","set","list","all","authenticate_recent_originals"],controller_or_helper_invocations:0};
  const ar=JSON.stringify(api,null,2)+"\n";store("head13/controller_compat_api",{raw:ar,value:api,pin:H.pin(ar),status:"PREPARED"});
  return{controller:pin,inverse:load("head13/controller_compat_inverse").pin,api:load("head13/controller_compat_api").pin,unchanged:unchanged.length,changed,added};
}
