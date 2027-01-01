return async function(H,read,envRaw,invRaw,receiptRaw){
"use strict";
const E=JSON.parse(envRaw),I=JSON.parse(invRaw),R=JSON.parse(receiptRaw),checks=[],memberChecks=[];
function need(v,label){if(!v)throw Error(label);checks.push(label);}
function equalPin(a,b){return a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;}
function decode(s){
 const chars="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",map=new Int16Array(128);map.fill(-1);for(let i=0;i<64;i++)map[chars.charCodeAt(i)]=i;
 if(s.length%4!==0||/[^A-Za-z0-9+/=]/.test(s))throw Error("BASE64_ALPHABET");
 const pad=s.endsWith("==")?2:s.endsWith("=")?1:0,first=s.indexOf("=");
 if(first!==-1&&first!==s.length-pad)throw Error("BASE64_PADDING");
 const out=new Uint8Array(s.length/4*3-pad);let at=0;
 for(let i=0;i<s.length;i+=4){const a=map[s.charCodeAt(i)],b=map[s.charCodeAt(i+1)],c=s[i+2]==="="?0:map[s.charCodeAt(i+2)],d=s[i+3]==="="?0:map[s.charCodeAt(i+3)];
 if(a<0||b<0||c<0||d<0)throw Error("BASE64_VALUE");const v=(a<<18)|(b<<12)|(c<<6)|d;if(at<out.length)out[at++]=v>>>16;if(at<out.length)out[at++]=(v>>>8)&255;if(at<out.length)out[at++]=v&255;
 if(i+4===s.length&&((pad===2&&(b&15)!==0)||(pad===1&&(c&3)!==0)))throw Error("BASE64_NONCANONICAL");}
 return out;
}
need(equalPin(E.binary,R.whole_archive)&&E.binary.git_blob==="576513f4c2e8ad45b19fa2a7abff8205e2f36ae2"&&E.binary.bytes===5770652,"Exact retained original archive");
need(I.members.length===121&&I.expanded_bytes===34675926&&I.all_regular_member_CRCs_read===true,"Exact completed reader census");
need(E.parts.length===30,"Exact 30 part envelope");
for(const [s,hex]of [["",""],["TQ==","4d"],["TWE=","4d61"],["TWFu","4d616e"]])need([...decode(s)].map(x=>x.toString(16).padStart(2,"0")).join("")===hex,"Base64 known bytes "+s);
for(const s of ["TR==","TWF=","TQ=","TQ===","T=Fu","TWFu\n"]){let rejected=false;try{decode(s);}catch{rejected=true;}need(rejected,"Noncanonical base64 rejected "+JSON.stringify(s));}
const archive=new Uint8Array(E.binary.bytes);let offset=0;const partChecks=[];
for(let n=0;n<E.parts.length;n+=3){
 const batch=await Promise.all(E.parts.slice(n,n+3).map(async p=>({p,r:await read(p.base64_identity.git_blob,p.base64_identity)})));
 for(const {p,r}of batch){need(equalPin(r.identity,p.base64_identity)&&r.body.endsWith("\n"),"Whole archive part "+p.role);const bytes=decode(r.body.slice(0,-1));need(equalPin(H.identity(bytes),p.raw_identity)&&p.offset===offset&&p.end===offset+bytes.length,"Exact contiguous decoded part "+p.role);archive.set(bytes,p.offset);offset=p.end;partChecks.push({role:p.role,encoded:p.base64_identity,decoded:p.raw_identity,offset:p.offset,end:p.end});}}
need(offset===archive.length&&equalPin(H.identity(archive),E.binary),"Complete binary inverse");
const u16=o=>{if(o<0||o+2>archive.length)throw Error("ZIP_BOUNDS");return archive[o]+256*archive[o+1];};
const u32=o=>{if(o<0||o+4>archive.length)throw Error("ZIP_BOUNDS");return(archive[o]+256*archive[o+1]+65536*archive[o+2]+16777216*archive[o+3])>>>0;};
function ascii(start,len){if(start<0||start+len>archive.length)throw Error("ZIP_NAME_BOUNDS");let s="";for(let n=start;n<start+len;n++){if(archive[n]>127)throw Error("ZIP_EXPECTED_ASCII_NAME");s+=String.fromCharCode(archive[n]);}return s;}
let end=-1;for(let o=archive.length-22;o>=Math.max(0,archive.length-65557);o--)if(u32(o)===0x06054b50&&o+22+u16(o+20)===archive.length){end=o;break;}
need(end>=0&&u16(end+4)===0&&u16(end+6)===0&&u16(end+8)===121&&u16(end+10)===121,"Exact single-disk ZIP central domain");
const centralStart=u32(end+16);need(u32(end+12)+centralStart===end,"Central extent exact");
const byPath={},central=[],seen=new Set();for(const m of I.members){need(!m.directory&&!byPath[m.path],"Unique regular inventory "+m.path);byPath[m.path]=m;}
let pos=centralStart;
for(let n=0;n<121;n++){
 need(u32(pos)===0x02014b50,"Central signature "+n);const nameLen=u16(pos+28),extra=u16(pos+30),comment=u16(pos+32),path=ascii(pos+46,nameLen),flags=u16(pos+8),method=u16(pos+10),compressed=u32(pos+20),bytes=u32(pos+24),crc32=u32(pos+16),local=u32(pos+42),member=byPath[path];
 need(member&&!seen.has(path)&&!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x===".."||x===""),"Safe exact member "+path);seen.add(path);
 need((flags&1)===0&&(method===0||method===8)&&member.compressed_bytes===compressed&&member.crc32===crc32&&member.identity.bytes===bytes,"Original central metadata "+path);
 need(u32(local)===0x04034b50&&u16(local+6)===flags&&u16(local+8)===method&&ascii(local+30,u16(local+26))===path,"Matching local header "+path);
 const data=local+30+u16(local+26)+u16(local+28);need(data+compressed<=centralStart,"Compressed extent "+path);
 const role="measurement/"+path,published=R.published[role];need(published&&equalPin(published.identity,member.identity),"Exact custody publication "+path);
 central.push({path,role,identity:member.identity,flags,method,crc32,compressed_bytes:compressed,local_offset:local,data_offset:data,data_end:data+compressed});
 pos+=46+nameLen+extra+comment;need(pos<=end,"Bounded central entry "+path);
}
need(pos===end&&seen.size===121,"Complete central directory");
const sorted=central.slice().sort((a,b)=>a.local_offset-b.local_offset);for(let n=1;n<sorted.length;n++)need(sorted[n-1].data_end<=sorted[n].local_offset,"Disjoint member extents "+n);
const table=new Uint32Array(256);for(let n=0;n<256;n++){let c=n;for(let k=0;k<8;k++)c=(c&1)?0xedb88320^(c>>>1):c>>>1;table[n]=c>>>0;}
function crc(bytes){let c=0xffffffff;for(const x of bytes)c=table[(c^x)&255]^(c>>>8);return(c^0xffffffff)>>>0;}
need(crc(H.utf8("123456789"))===0xcbf43926,"CRC-32 known vector");
let expanded=0;
for(let n=0;n<central.length;n+=3){
 const batch=await Promise.all(central.slice(n,n+3).map(async c=>({c,r:await read(c.identity.git_blob,c.identity)})));
 for(const {c,r}of batch){need(equalPin(r.identity,c.identity),"Whole immutable preserved member "+c.path);const bytes=H.utf8(r.body);need(crc(bytes)===c.crc32,"Preserved member CRC "+c.path);expanded+=bytes.length;memberChecks.push({path:c.path,identity:r.identity,crc32:c.crc32});}}
need(expanded===34675926,"Exact complete expanded byte census");
return{schema:"p196.Root.measurement09ba.binary-and-member-join.v1",status:"PASS_COMPLETE_BINARY_INVERSE_AND_121_CENTRAL_LOCAL_HEADERS_AND_PRESERVED_MEMBER_CRCS",archive:E.binary,envelope:H.pin(envRaw),inventory:H.pin(invRaw),receipt:H.pin(receiptRaw),conditions:checks.length,checks,parts:partChecks,central,members:memberChecks,expanded_bytes:expanded,Root_reinflation_performed:false,original_reader_all_regular_member_CRCs_read:true,new_original_requests:0,native_acceptance:false};
};