function decodeStrictBase64(text){
 const s=text.replace(/\s/g,"");if(s.length%4!==0||!(/^[A-Za-z0-9+/]*={0,2}$/).test(s))throw Error("Invalid base64");
 const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",pad=s.endsWith("==")?2:s.endsWith("=")?1:0,out=new Uint8Array(s.length/4*3-pad);let k=0;
 for(let i=0;i<s.length;i+=4){const a=chars.indexOf(s[i]),b=chars.indexOf(s[i+1]),c=s[i+2]==="="?0:chars.indexOf(s[i+2]),d=s[i+3]==="="?0:chars.indexOf(s[i+3]);if(a<0||b<0||c<0||d<0)throw Error("Invalid base64 digit");const v=(a<<18)|(b<<12)|(c<<6)|d;if(k<out.length)out[k++]=(v>>>16)&255;if(k<out.length)out[k++]=(v>>>8)&255;if(k<out.length)out[k++]=v&255;if(i+4===s.length&&((pad===2&&(b&15)!==0)||(pad===1&&(c&3)!==0)))throw Error("Noncanonical base64 tail");}
 return out;
}
function pinBytes(H,b){const h=H.utf8("blob "+b.length+"\0"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return {git_blob:H.sha1(all),bytes:b.length,sha256:H.sha256(b)};}
function createNative43MemberReader(tools,IO,inventory){
 const H=IO.H(),members=new Map(inventory.files.map(x=>[x.path,x.pin])),cache=new Map(),counts={network_reads:0,unique_members:0};
 async function readMember(path,pin){
  if(!members.has(path)||!H.equal(members.get(path),pin))throw Error("Noninventory member");
  if(cache.has(pin.git_blob))return cache.get(pin.git_blob);
  let bytes;
  if(path.endsWith(".olean")){
   const r=await tools.mcp__codex_apps__github_fetch_file({repository_full_name:"taco-jpg/p196-algorithm",path:"research/checkpoints/494839-finite196-native43/original/"+path,ref:"f40eab35dfac6141a0ab6a871ed45af3205a22ed",encoding:"base64"});
   if(r.isError)throw Error("Binary member transport");
   const v=r.structuredContent;if(v.encoding!=="base64"||v.sha!==pin.git_blob||v.git_lfs_pointer)throw Error("Binary member contract");bytes=decodeStrictBase64(v.content);
  }else bytes=H.utf8((await IO.raw(pin)).raw);
  counts.network_reads++;if(!H.equal(pinBytes(H,bytes),pin))throw Error("Member bytes mismatch");cache.set(pin.git_blob,bytes);counts.unique_members=cache.size;return bytes;
 }
 return{readMember,counts};
}
