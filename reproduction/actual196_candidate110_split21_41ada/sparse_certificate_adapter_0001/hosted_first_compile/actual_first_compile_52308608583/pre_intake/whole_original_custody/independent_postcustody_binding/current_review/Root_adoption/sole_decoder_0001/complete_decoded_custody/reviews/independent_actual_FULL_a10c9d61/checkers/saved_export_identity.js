function(){
const K="Sparse10805Actual:",H=eval(load("rootHashModuleCode")+";({describe,sha256Bytes,sha1Bytes,utf8Bytes})"),d=load(K+"decoded_complete").data,m=load(K+"manifest").data;
if(load(K+"saved_body_unpack_entered"))throw Error("Saved-byte unpack already entered");store(K+"saved_body_unpack_entered",true);
function base64Bytes(s){
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 if(typeof s!=="string"||s.length%4)throw Error("Noncanonical saved base64 length");
 for(let i=0;i<s.length;i+=4){const last=i+4===s.length,c=s.slice(i,i+4),pad=c[2]==="="?2:c[3]==="="?1:0;
  if((pad&&!last)||c[0]==="="||c[1]==="="||(pad===2&&c[3]!=="="))throw Error("Saved base64 padding");
  const v=[alphabet.indexOf(c[0]),alphabet.indexOf(c[1]),pad===2?0:alphabet.indexOf(c[2]),pad?0:alphabet.indexOf(c[3])];if(v.some(n=>n<0))throw Error("Saved base64 alphabet");
  if((pad===2&&(v[1]&15)!==0)||(pad===1&&(v[2]&3)!==0))throw Error("Saved base64 unused bits");
  const n=(v[0]<<18)|(v[1]<<12)|(v[2]<<6)|v[3];out.push((n>>>16)&255);if(pad<2)out.push((n>>>8)&255);if(!pad)out.push(n&255);
 }return out;
}
function utf8(bytes){const chunks=[];for(let i=0;i<bytes.length;i+=32768)chunks.push(String.fromCharCode(...bytes.slice(i,i+32768)));return decodeURIComponent(escape(chunks.join("")));}
const checks=[],unique=new Map(),exports=[];
for(const row of m.files){
 const f=d.files[row.role];if(!f)throw Error("Missing saved role "+row.role);
 let b=unique.get(row.git_blob);
 if(!b){const bytes=base64Bytes(f.base64),pin={bytes:bytes.length,sha256:H.sha256Bytes(bytes).sha256,git_blob:H.sha1Bytes(H.utf8Bytes("blob "+bytes.length+"\0").concat(bytes))};b={bytes,pin,base64:f.base64};if(!row.original_path.endsWith(".olean"))b.raw=utf8(bytes);unique.set(row.git_blob,b);}
 const pass=b.pin.bytes===row.bytes&&b.pin.sha256===row.sha256&&b.pin.git_blob===row.git_blob&&f.bytes===row.bytes&&f.sha256===row.sha256&&f.path===row.original_path&&f.status==="EXACT_RAW_BYTES";
 checks.push({role:row.role,path:row.original_path,pass,expected:{bytes:row.bytes,sha256:row.sha256,git_blob:row.git_blob},actual:b.pin});
 if(!pass){store(K+"saved_body_checks_partial",checks);throw Error("Saved role identity "+row.role);}
 const v={row,pin:b.pin,bytes:b.bytes,base64:b.base64,raw:b.raw,whole_identity_verified:true};store(K+"export:"+row.original_path,v);exports.push({path:row.original_path,...b.pin,binary:row.original_path.endsWith(".olean")});
}
const result={schema:"p196.independent.sparse_certificate0001.saved_export_body_identities.v1",status:"PASS",decoded_carrier:load(K+"decoded_complete").pin,manifest:load(K+"manifest").pin,records:checks.length,unique_bodies:unique.size,successful_comparisons:checks.length,rows:checks,original_body_read:false,protocol_decoder_invoked:false,serialization_only:true,subject_calls:0};
store(K+"saved_body_checks",result);store(K+"exports_index",exports);return {status:"PASS",records:checks.length,unique_bodies:unique.size,object:exports.find(x=>x.path.endsWith(".olean"))};
}
