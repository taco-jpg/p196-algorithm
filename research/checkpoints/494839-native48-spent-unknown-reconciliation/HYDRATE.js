"use strict";
const NATIVE48_RECOVERY_HYDRATION_MAP={"git_blob":"c0ec2cc269a5d64dee688db5945a0498e68501e9","bytes":33357,"sha256":"ac093162df2ae28a59869ae8d82d02ce76cb4b9e038606577790662be44867b4"};
async function hydrateNative48SpentUnknownRecovery(readWrapper,H){
  const require=(ok,label)=>{if(!ok)throw Error("Native48 bounded recovery hydration: "+label);};
  let reads=0,bytes=0;
  const read=async pin=>{
    reads++;require(reads<=93,"bounded immutable wrapper count");
    const w=await readWrapper(pin);
    require(w&&typeof w.raw==="string","complete UTF8 wrapper");
    require(H.equal(w.pin,pin)&&H.equal(H.textPin(w.raw),pin),"all three immutable identities");
    bytes+=pin.bytes;require(bytes<=3706535,"bounded complete input byte count");
    return{pin:w.pin,raw:w.raw};
  };
  const mapWrapper=await read(NATIVE48_RECOVERY_HYDRATION_MAP),map=JSON.parse(mapWrapper.raw);
  require(map.input_schema==="P196_NATIVE48_SPENT_UNKNOWN_RECOVERY_INPUT_V1","exact input schema");
  const unique=new Map();
  for(const pin of Object.values(map.documents)){
    const old=unique.get(pin.git_blob);require(!old||H.equal(old,pin),"same SHA has one complete identity");
    unique.set(pin.git_blob,pin);
  }
  require(Object.keys(map.documents).length===100&&unique.size===92,"exact current bounded role set");
  require([...unique.values()].reduce((n,p)=>n+p.bytes,0)===3673178,"exact unique document bytes");
  const pins=[...unique.values()],cache=new Map();
  for(let i=0;i<pins.length;i+=4){
    const group=pins.slice(i,i+4),wrappers=await Promise.all(group.map(read));
    wrappers.forEach(w=>cache.set(w.pin.git_blob,w));
  }
  const documents=Object.fromEntries(Object.entries(map.documents).map(([role,pin])=>[role,cache.get(pin.git_blob)]));
  require(reads===93&&bytes===3706535,"complete current map and every unique whole wrapper");
  return{
    input:{schema:map.input_schema,input_map:mapWrapper,documents},
    report:{schema:"P196_NATIVE48_SPENT_UNKNOWN_RECOVERY_HYDRATION_V1",input_map:NATIVE48_RECOVERY_HYDRATION_MAP,
      roles:100,unique_documents:92,unique_document_bytes:3673178,map_bytes:33357,
      whole_wrapper_reads:93,whole_wrapper_bytes:3706535,maximum_parallel_reads:4,findings:[],
      original_or_retained_validator_builder_calls:0,observer_calls:0,native_source_type_calls:0,
      original_endpoint_calls:0,ref_calls:0,adoption_outputs_created:0}
  };
}
