async function(key,title,limit){
 const H=eval(load("RootRecoveryUtilitiesSource"));
 const fs=load(key+"LibraryFragments"),pages=load(key+"LibraryPages")??[],total=Math.ceil(fs.length/20),stop=Math.min(total,pages.length+limit);
 for(let pi=pages.length;pi<stop;pi++){
  const part=fs.slice(pi*20,(pi+1)*20),blocks=["# "+title+" — full payload "+(pi+1)+"/"+total,...part.map(x=>"```json\n"+JSON.stringify(x)+"\n```")];
  let made=load(key+"LibraryPageCreated:"+pi);
  if(!made){const z=await tools.mcp__codex_apps__chatgpt_space_create_page({title:title+" — Full Payload "+String(pi+1).padStart(2,"0"),idempotency_key:key+"-full-"+pi+"-"+load(key+"Pin").git_blob,initial_blocks:blocks});const o=H.unwrap(z);made={page_id:o.metadata.page_id};store(key+"LibraryPageCreated:"+pi,made);}
  const rd=H.unwrap(await tools.mcp__codex_apps__chatgpt_space_read_page({page_id:made.page_id,view:"editing",include_content:true}));
  const b=rd.content.blocks.filter(x=>x.markdown.startsWith("```json\n"));if(b.length!==part.length)throw Error("Library fragment count "+pi);
  const coords=[];
  for(let j=0;j<b.length;j++){if(b[j].markdown!=="```json\n"+JSON.stringify(part[j])+"\n```")throw Error("Library full fragment "+pi+"/"+j);const x=part[j];coords.push({artifact:x.artifact,index:x.index,count:x.count,offset_utf16:x.offset_utf16,fragment_pin:x.fragment_pin,page_id:made.page_id,block_id:b[j].id,block_hash:b[j].hash});}
  pages.push({page_id:made.page_id,part:pi,fragments:coords});store(key+"LibraryPages",pages);
 }
 return{closed_pages:pages.length,total_pages:total,complete:pages.length===total};
}