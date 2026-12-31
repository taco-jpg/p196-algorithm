return function(H,base,store,load){
const K="ULI:Ad249:deliveries",MAX_WHOLE=100663296,MAX_PART=650000,HOST_DIRECT=4000000;
const same=(a,b)=>a&&b&&a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
async function publish(role,raw){
 if(typeof raw!=="string")throw Error("TEXT_ONLY");
 const whole=H.pin(raw);if(whole.bytes>MAX_WHOLE)throw Error("FINITE_WHOLE_BOUND");
 if(whole.bytes<=HOST_DIRECT)return base.publish(role,raw);
 const parts=[];let offset=0,byteOffset=0;
 while(offset<raw.length){
  let end=Math.min(raw.length,offset+500000);
  if(end<raw.length&&raw.charCodeAt(end-1)>=0xD800&&raw.charCodeAt(end-1)<=0xDBFF)end--;
  let body=raw.slice(offset,end),bytes=H.utf8(body).length;
  while(bytes>MAX_PART){end=offset+Math.floor((end-offset)*3/4);if(end<=offset)throw Error("PART_PROGRESS");if(raw.charCodeAt(end-1)>=0xD800&&raw.charCodeAt(end-1)<=0xDBFF)end--;body=raw.slice(offset,end);bytes=H.utf8(body).length;}
  if(parts.length>=512)throw Error("FINITE_PART_COUNT");
  const name=role+".parts/part-"+String(parts.length+1).padStart(3,"0")+".txt",identity=await base.publish(name,body);
  parts.push({sequence:parts.length+1,role:name,utf16_start:offset,utf16_end:end,byte_offset:byteOffset,identity});
  offset=end;byteOffset+=bytes;
 }
 if(byteOffset!==whole.bytes||parts.map(p=>raw.slice(p.utf16_start,p.utf16_end)).join("")!==raw)throw Error("COMPLETE_PARTITION_INVERSE");
 const record={schema:"p196.lossless-bounded-UTF8-delivery.v1",role,whole,whole_hosted:false,encoding:"utf-8",maximum_part_bytes:MAX_PART,parts,complete_partition_inverse:true};
 const index=await base.publish(role+".delivery.json",JSON.stringify(record,null,2)+"\n");
 const all=load(K)||{};all[whole.git_blob]={role,identity:whole,index};store(K,all);
 const roles=load("ULI:Ad249:roles")||{};roles[role]=whole;store("ULI:Ad249:roles",roles);
 return whole;
}
async function blob(pin,retain=false){
 const d=(load(K)||{})[pin.git_blob];if(!d)return base.blob(pin,retain);
 if(!same(pin,d.identity))throw Error("DELIVERY_PIN_JOIN");
 const indexRaw=await base.blob(d.index),I=JSON.parse(indexRaw);
 if(I.schema!=="p196.lossless-bounded-UTF8-delivery.v1"||I.role!==d.role||!same(I.whole,pin)||I.whole_hosted!==false||I.encoding!=="utf-8"||I.parts.length>512)throw Error("DELIVERY_SCHEMA_DOMAIN");
 let offset=0,byteOffset=0;const raw=[];
 for(const p of I.parts){
  if(p.sequence!==raw.length+1||p.utf16_start!==offset||p.byte_offset!==byteOffset||!Number.isSafeInteger(p.utf16_end)||p.utf16_end<offset||p.identity.bytes>MAX_PART)throw Error("PART_EXACT_RANGE");
  const body=await base.blob(p.identity);if(body.length!==p.utf16_end-p.utf16_start)throw Error("PART_UTF16_WIDTH");
  raw.push(body);offset=p.utf16_end;byteOffset+=p.identity.bytes;
 }
 const whole=raw.join("");if(byteOffset!==pin.bytes||!same(H.pin(whole),pin))throw Error("WHOLE_DELIVERY_INVERSE");return whole;
}
return{...base,publish,blob};
};
