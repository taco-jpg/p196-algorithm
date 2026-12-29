'use strict';
const H=(function(){

function utf8(s){const out=new Uint8Array(s.length*3);let p=0;for(const c of s){let n=c.codePointAt(0);if(n<128)out[p++]=n;else if(n<2048){out[p++]=192|(n>>6);out[p++]=128|(n&63);}else if(n<65536){out[p++]=224|(n>>12);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}else{out[p++]=240|(n>>18);out[p++]=128|((n>>12)&63);out[p++]=128|((n>>6)&63);out[p++]=128|(n&63);}}return out.slice(0,p);}
function padded(s){const bits=s.length*8,a=new Uint8Array(Math.ceil((s.length+9)/64)*64);a.set(s);a[s.length]=128;const hi=Math.floor(bits/4294967296),lo=bits>>>0;for(let i=0;i<4;i++){a[a.length-8+i]=(hi>>>((3-i)*8))&255;a[a.length-4+i]=(lo>>>((3-i)*8))&255;}return a;}
function hex(x){return (x>>>0).toString(16).padStart(8,'0');}
function sha256(s){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],a=padded(s);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<64;j++){let x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(rr(x,7)^rr(x,18)^(x>>>3))+w[j-7]+(rr(y,17)^rr(y,19)^(y>>>10)))|0;}let [aa,b,c,d,e,f,g,h]=H;for(let j=0;j<64;j++){const t1=(h+(rr(e,6)^rr(e,11)^rr(e,25))+((e&f)^(~e&g))+K[j]+w[j])|0,t2=((rr(aa,2)^rr(aa,13)^rr(aa,22))+((aa&b)^(aa&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=aa;aa=(t1+t2)|0;}const z=[aa,b,c,d,e,f,g,h];for(let j=0;j<8;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function sha1(s){const H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0],a=padded(s),rl=(x,n)=>(x<<n)|(x>>>(32-n));for(let q=0;q<a.length;q+=64){const w=[];for(let j=0;j<16;j++)w[j]=(a[q+j*4]<<24)|(a[q+j*4+1]<<16)|(a[q+j*4+2]<<8)|a[q+j*4+3];for(let j=16;j<80;j++)w[j]=rl(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let [aa,b,c,d,e]=H;for(let j=0;j<80;j++){const f=j<20?((b&c)|(~b&d)):j<40?(b^c^d):j<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6,t=(rl(aa,5)+f+e+k+w[j])|0;e=d;d=c;c=rl(b,30);b=aa;aa=t;}const z=[aa,b,c,d,e];for(let j=0;j<5;j++)H[j]=(H[j]+z[j])|0;}return H.map(hex).join('');}
function identity(s){const n=s.length,h=utf8('blob '+n+'\0'),full=new Uint8Array(h.length+n);full.set(h);full.set(s,h.length);return {bytes:n,sha256:sha256(s),git_blob:sha1(full)};}
function pin(s){return identity(utf8(s));}
return {utf8,sha256,sha1,identity,pin};
})();
const SPEC_PIN={"bytes":117168,"sha256":"79f1fa5842e7424fb927a3726a521d9192e729a418c6d6c5d83970538a952bb9","git_blob":"aa3e5fd9a6bbc3a22198408840ecac9bd13b0a26"};

const MAX_BODY=16*1024*1024,MAX_TOTAL=32*1024*1024;
const own=(x,k)=>Object.prototype.hasOwnProperty.call(x,k);
function need(ok,message){if(!ok)throw new Error(message);}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function checkPin(raw,pin,label){
 need(typeof raw==="string",label+": complete UTF8 string required");
 const p=H.pin(raw);
 need(p.bytes===pin.bytes&&p.sha256===pin.sha256&&p.git_blob===pin.git_blob,label+": complete identity mismatch");
 return p;
}
function indexAtByte(raw,n){
 need(Number.isSafeInteger(n)&&n>=0,"invalid UTF8 offset");
 let bytes=0,i=0;
 while(i<raw.length&&bytes<n){const cp=raw.codePointAt(i);bytes+=cp<128?1:cp<2048?2:cp<65536?3:4;i+=cp>65535?2:1;}
 need(bytes===n,"UTF8 offset is not a scalar boundary");return i;
}
function splice(raw,h){
 const start=indexAtByte(raw,h.offset_utf8);
 need(raw.slice(start,start+h.before.length)===h.before,"exact byte-span preimage mismatch");
 return raw.slice(0,start)+h.after+raw.slice(start+h.before.length);
}
function difference(before,after){
 let i=0;while(i<before.length&&i<after.length&&before[i]===after[i])i++;
 if(i>0&&before.charCodeAt(i-1)>=0xd800&&before.charCodeAt(i-1)<=0xdbff)i--;
 let tail=0;while(tail<before.length-i&&tail<after.length-i&&before[before.length-1-tail]===after[after.length-1-tail])tail++;
 const cut=before.length-tail;
 if(tail>0&&cut>0&&before.charCodeAt(cut-1)>=0xd800&&before.charCodeAt(cut-1)<=0xdbff)tail--;
 return {offset_utf8:H.utf8(before.slice(0,i)).length,before:before.slice(i,before.length-tail),after:after.slice(i,after.length-tail)};
}
function segments(path){need(typeof path==="string"&&(path===""||path.startsWith("/")),"JSON pointer required");return path===""?[]:path.slice(1).split("/").map(s=>s.replace(/~1/g,"/").replace(/~0/g,"~"));}
function apply(doc,op){
 const keys=segments(op.path);need(keys.every(k=>!["__proto__","constructor","prototype"].includes(k)),"unsafe key");
 if(!keys.length){need(op.op==="replace"&&same(doc,op.before),"root preimage mismatch");return JSON.parse(JSON.stringify(op.after));}
 let parent=doc;for(const k of keys.slice(0,-1)){need(parent&&typeof parent==="object"&&own(parent,k),"missing pointer parent");parent=parent[k];}
 const key=keys[keys.length-1];need(parent&&typeof parent==="object","invalid pointer parent");
 if(op.op==="add"){need(!own(parent,key),"addition already present");parent[key]=JSON.parse(JSON.stringify(op.after));}
 else{need(own(parent,key)&&same(parent[key],op.before),"JSON preimage mismatch "+op.path);if(op.op==="replace")parent[key]=JSON.parse(JSON.stringify(op.after));else{need(op.op==="remove"&&!Array.isArray(parent),"unsupported removal");delete parent[key];}}
 return doc;
}
function encode(doc,mode){need(mode==="compact"||mode==="pretty","unsupported serialization");return (mode==="compact"?JSON.stringify(doc):JSON.stringify(doc,null,2))+"\n";}
function build(specRaw,inputs){
 checkPin(specRaw,SPEC_PIN,"transform specification");const spec=JSON.parse(specRaw);
 need(inputs&&typeof inputs==="object"&&!Array.isArray(inputs),"input object required");
 need(same(Object.keys(inputs).sort(),spec.inputs.map(x=>x.role).sort()),"exact seven input roles required");
 let total=0;const records=[],pairs=[],checks=[];
 for(const def of spec.inputs){
  const original=inputs[def.role];checkPin(original,def.before,def.role+" before");need(def.before.bytes<=MAX_BODY,"body bound");total+=def.before.bytes;need(total<=MAX_TOTAL,"aggregate bound");
  let current=original;const forward=[];
  if(def.kind==="text"){for(const span of def.spans){current=splice(current,span);forward.push(span);}}
  else{
   need(def.kind==="json","unsupported transform");let doc=JSON.parse(current);
   for(const op of def.operations){doc=apply(doc,op);const next=encode(doc,def.serialization);const span=difference(current,next);need(splice(current,span)===next,"span derivation");forward.push({...span,json_pointer:op.path,json_operation:op.op});current=next;}
  }
  checkPin(current,def.after,def.role+" after");
  const inverse=forward.slice().reverse().map(h=>({offset_utf8:h.offset_utf8,before:h.after,after:h.before}));
  let restored=current;for(const span of inverse)restored=splice(restored,span);need(restored===original,"whole inverse "+def.role);
  const pair={role:def.role,before:def.before,after:def.after,coordinate_system:"sequential current UTF8 bytes",forward,inverse};
  if(def.complete_body_custody)pair.complete_body_custody=def.complete_body_custody;
  else{pair.before_complete_utf8=original;pair.after_complete_utf8=current;}
  records.push({role:def.role,identity:def.after,complete_utf8:current});pairs.push(pair);checks.push({role:def.role,complete_before:true,complete_after:true,whole_forward:true,whole_inverse:true,forward_spans:forward.length,inverse_spans:inverse.length});
 }
 checkPin(spec.created.manifest.complete_utf8,spec.created.manifest.identity,"created manifest");
 records.push({role:"completion-manifest",...spec.created.manifest});
 return {schema:"p196.reserved-source.reproduction-result.v1",status:"EXACT_SOURCE_PREPARATION_REPRODUCED",records,pairs,checks,input_bytes:total,actual_native_values:null,actual_runtime:null,actual_authority:null,actual_final_fit:null};
}
return Object.freeze({build,policy:Object.freeze({SPEC_PIN,maximum_body_bytes:MAX_BODY,maximum_total_bytes:MAX_TOTAL,network:false,filesystem:false,authority:false,runtime:false})});
