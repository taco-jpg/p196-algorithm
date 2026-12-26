async function fetchSavedSixBase64Part(part,tools,D,carrier) {
 const raw=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",ref:carrier.commit,path:carrier.prefix+"/"+part.path,encoding:"base64"});
 const reply=D(raw);
 if(reply.encoding!=="base64"||reply.sha!==part.git_blob||reply.git_lfs_pointer===true||typeof reply.content!=="string")throw Error("SAVED_PART_BASE64_ENVELOPE");
 const text=reply.content.replace(/\s/g,"");
 if(text.length%4!==0||text.length>4*Math.ceil(part.bytes/3))throw Error("SAVED_PART_BASE64_BOUND");
 const padding=text.endsWith("==")?2:text.endsWith("=")?1:0;
 return {...reply,content:text,size:text.length/4*3-padding,metadata_size_source:"actual returned base64 length and padding; reviewed reader.append independently authenticates raw identity"};
}
