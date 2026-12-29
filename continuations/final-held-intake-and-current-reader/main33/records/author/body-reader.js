return function(H,tools,store,load){
 function unbase64(s){s=s.replace(/\s+/g,"");if(s.length%4!==0||!/^[A-Za-z0-9+/]*={0,2}$/.test(s))throw Error("Invalid base64");const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",n=s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0),a=new Uint8Array(n);let k=0;for(let i=0;i<s.length;i+=4){const v=(tab.indexOf(s[i])<<18)|(tab.indexOf(s[i+1])<<12)|((s[i+2]==="="?0:tab.indexOf(s[i+2]))<<6)|(s[i+3]==="="?0:tab.indexOf(s[i+3]));if(k<n)a[k++]=v>>>16&255;if(k<n)a[k++]=v>>>8&255;if(k<n)a[k++]=v&255;}return a;}
 async function fetch(row,ref="9b8209e865bf78c5108dc6fa548de3c27adde983"){
  const tuple=row.after||row,sha=tuple.sha||tuple.git_blob,key="Main33:body:"+sha;let held=load(key);
  if(held){if(held.identity.bytes!==(tuple.size??tuple.bytes))throw Error("Held size differs");return held;}
  const binary=/\.(gz|zip|tar|xz|bin|part\d+)$/.test(row.path);let body,provider;
  if(binary){const r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path:row.path,ref,encoding:"base64"});const d=r.structuredContent;if(!d||typeof d.content!=="string"||d.sha!==sha||d.encoding!=="base64"||d.git_lfs_pointer)throw Error("Binary provider differs: "+row.path);const pin=H.identity(unbase64(d.content));if(pin.git_blob!==sha||pin.bytes!==(tuple.size??tuple.bytes))throw Error("Binary whole identity differs");body={identity:pin,base64:d.content,provider_metadata:{...d,content:undefined},path:row.path,ref};}
  else{const r=await tools.mcp__codex_apps__github_fetch_blob({repository_full_name:"taco-jpg/p196-algorithm",blob_sha:sha});const t=r.structuredContent?.content;if(typeof t!=="string")throw Error("Whole UTF8 provider absent: "+row.path);const pin=H.pin(t);if(pin.git_blob!==sha||pin.bytes!==(tuple.size??tuple.bytes))throw Error("UTF8 whole identity differs: "+row.path);body={identity:pin,text:t,path:row.path,ref};}
  store(key,body);const a=load("Main33:body-shas")||[];if(!a.includes(sha)){a.push(sha);store("Main33:body-shas",a);}return body;
 }
 return {fetch,unbase64};
}