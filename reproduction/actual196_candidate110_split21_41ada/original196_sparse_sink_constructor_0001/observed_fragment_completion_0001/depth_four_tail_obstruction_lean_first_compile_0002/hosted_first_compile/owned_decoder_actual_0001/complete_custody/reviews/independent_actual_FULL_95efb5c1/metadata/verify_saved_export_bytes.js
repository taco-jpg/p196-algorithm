function verifySavedExports(decoded,manifest,metadata,H){
 const abc="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function bytesOfBase64(s){
  if(typeof s!=="string"||s.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(s))throw Error("Invalid saved base64");
  const out=new Uint8Array(s.length/4*3-(s.endsWith("==")?2:s.endsWith("=")?1:0));let j=0;
  for(let i=0;i<s.length;i+=4){const a=abc.indexOf(s[i]),b=abc.indexOf(s[i+1]),c=s[i+2]==="="?0:abc.indexOf(s[i+2]),d=s[i+3]==="="?0:abc.indexOf(s[i+3]);const w=(a<<18)|(b<<12)|(c<<6)|d;if(j<out.length)out[j++]=(w>>>16)&255;if(j<out.length)out[j++]=(w>>>8)&255;if(j<out.length)out[j++]=w&255;if(i+4===s.length&&((s[i+2]==="="&&(b&15)!==0)||(s[i+3]==="="&&s[i+2]!=="="&&(c&3)!==0)))throw Error("Noncanonical saved base64 padding");}
  return out;
 }
 function utf8Text(b){
  let out="",chunk=[];
  for(let i=0;i<b.length;){const x=b[i++];let cp,count,min;if(x<128){cp=x;count=0;min=0;}else if(x>=194&&x<=223){cp=x&31;count=1;min=128;}else if(x>=224&&x<=239){cp=x&15;count=2;min=2048;}else if(x>=240&&x<=244){cp=x&7;count=3;min=65536;}else throw Error("Invalid saved UTF8 lead");
   if(i+count>b.length)throw Error("Short saved UTF8");for(let k=0;k<count;k++){const y=b[i++];if((y&192)!==128)throw Error("Invalid saved UTF8 continuation");cp=(cp<<6)|(y&63);}if(cp<min||cp>1114111||(cp>=55296&&cp<=57343))throw Error("Noncanonical saved UTF8");chunk.push(String.fromCodePoint(cp));if(chunk.length===8192){out+=chunk.join("");chunk=[];}}
  return out+chunk.join("");
 }
 const checks=[],texts={},pins={},canon=x=>JSON.stringify(x);
 function eq(id,actual,expected){const pass=canon(actual)===canon(expected);checks.push({id,actual,expected,pass});if(!pass)throw Error("Saved export mismatch "+id);}
 const roles=Object.keys(decoded.files);eq("exports.count",roles.length,34);eq("exports.manifest_count",manifest.files.length,34);
 for(const row of manifest.files){const f=decoded.files[row.role];if(!f)throw Error("Missing saved role "+row.role);
  eq(row.role+".status",f.status,"EXACT_RAW_BYTES");eq(row.role+".path",f.path,row.original_path);
  const b=bytesOfBase64(f.base64),head=H.utf8Bytes("blob "+b.length+"\0"),whole={bytes:b.length,sha256:H.sha256Bytes(b).sha256,git_blob:H.sha1Bytes(head.concat(Array.from(b)))};
  eq(row.role+".whole_pin",whole,{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob});
  eq(row.role+".decoder_pin",{bytes:f.bytes,sha256:f.sha256},{bytes:whole.bytes,sha256:whole.sha256});eq(row.role+".decoder_git_claim_absent",f.raw_git_blob,null);
  const leaf=metadata.rows.find(x=>x.path===row.path);
  eq(row.role+".published_path",{bytes:leaf?.bytes,git_blob:leaf?.git_blob,mode:leaf?.mode},{bytes:row.bytes,git_blob:row.git_blob,mode:"100644"});
  pins[row.original_path]=whole;
  if(!row.original_path.endsWith(".olean"))texts[row.original_path]=utf8Text(b);
 }
 return {checks,texts,pins,whole_binary_object_verified:true,original_body_reads:0,protocol_decoders_invoked:0};
}
