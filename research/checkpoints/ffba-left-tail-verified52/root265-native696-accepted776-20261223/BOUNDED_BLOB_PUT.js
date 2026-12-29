async function putBounded(key,value,raw,tools,store,load,H,J,U){
 const text=raw?value:J(value),expected=H.id(text),old=load(key+"Blob");
 if(load(key+"Readback")&&load(key+"Text")===text&&old?.git_blob===expected.git_blob)return expected;
 const base=new Function("return ("+load("rootPutLiteralSource")+")")();
 if(expected.bytes<=4000000)return base(key,value,raw,tools,store,load,H,J,U);
 if(load(key+"Text")!==text||old?.git_blob!==expected.git_blob){
  const created=U(await tools.mcp__codex_apps__github_create_blob({repository_full_name:"taco-jpg/p196-algorithm",content:text,encoding:"utf-8"}));
  if(created.sha!==expected.git_blob)throw Error("Full blob creation identity differs");
  store(key,raw?text:value);store(key+"Text",text);store(key+"Blob",expected);
 }
 const parts=[];let off=0,index=0;
 while(off<text.length){let end=Math.min(text.length,off+2000000);
  if(end<text.length&&text.charCodeAt(end-1)>=0xD800&&text.charCodeAt(end-1)<=0xDBFF)end--;
  const content=text.slice(off,end),pk=key+":transportPart:"+(++index),pid=H.id(content);
  if(!(load(pk+"Readback")&&load(pk+"Text")===content&&load(pk+"Blob")?.git_blob===pid.git_blob))await base(pk,content,true,tools,store,load,H,J,U);
  parts.push({index,key:pk,start_utf16:off,end_utf16:end,...pid});off=end;
 }
 const assembled=parts.map(p=>load(p.key+"Text")).join("");
 if(assembled!==text||J(H.id(assembled))!==J(expected))throw Error("Full transport reconstruction differs");
 const manifest={schema:"p196-exact-split-git-blob-transport/v1",full_blob:expected,mode:"Complete UTF-8 contents read back through ordered content-addressed Git blobs; reconstructed contents and full Git/SHA256 identities exactly match the original created full blob.",parts,full_input_unchanged:true,proof_program_unchanged:true};
 await base(key+":transportManifest",manifest,false,tools,store,load,H,J,U);
 store(key+"TransportManifestKey",key+":transportManifest");store(key+"ReadbackMode","exact-full-contents-via-ordered-git-blob-parts");store(key+"Readback",true);return expected;
}