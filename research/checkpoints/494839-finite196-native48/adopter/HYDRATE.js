"use strict";
const NATIVE48_HYDRATION_DESCRIPTOR = {"git_blob":"a180f4abe126140833dc450f8cbc3913bfdbe4ab","bytes":93109,"sha256":"44a968e7cf58ae82a7f4f2a59c3950777b84fda2233fccfa7a77241ffcafa0a1"};
const NATIVE48_HYDRATION_MAPS = [{"git_blob":"1f3f8a0f5f0e9dd561c1b518cb3de35f44c4b3fb","bytes":9713,"sha256":"283432056ea29db285608a11040ec73cdbf2d5dbd6cd76969bd75eb34e693372"},{"git_blob":"7e7e2d9dfd255134902060b35ead4b369956dd66","bytes":9257,"sha256":"ccf0260b942664730446e2a0389c1581b112876c566c0c72f45c829c02fd082d"},{"git_blob":"9a556985ce82debc59b6c82271267f1a23661176","bytes":9771,"sha256":"473a84566e79a9a0c3784a1f8462dbcbd4a5ca90f3720c81964c223688d4700d"},{"git_blob":"287cab38d435d791ae7489e82732b486621a18ba","bytes":58287,"sha256":"18b70b16c89b2ddbecbc1527080313d28ce2d1355d51e4a64b8c077614e442f8"}];
const NATIVE48_HYDRATION_COUNTS = {"role_occurrences":352,"unique_documents":349,"unique_bytes":74959209,"largest_document_bytes":4086092,"current_documents":37,"map_documents":4};

function describeNative48AdoptionInputHydration(descriptorWrapper,H){
  const need=(ok,label)=>{if(!ok)throw Error("Native48 immutable hydration: "+label);};
  need(descriptorWrapper && typeof descriptorWrapper.raw==="string","whole descriptor text");
  need(H.equal(H.textPin(descriptorWrapper.raw),NATIVE48_HYDRATION_DESCRIPTOR),"whole descriptor identity");
  need(H.equal(descriptorWrapper.pin,NATIVE48_HYDRATION_DESCRIPTOR),"descriptor wrapper pin");
  const d=JSON.parse(descriptorWrapper.raw);
  need(d.schema==="P196_NATIVE48_ADOPTION_EXACT_HYDRATION_DESCRIPTOR_V1","descriptor schema");
  need(H.equal(d.source_input_maps,NATIVE48_HYDRATION_MAPS),"four immutable map identities");
  need(d.input.schema==="P196_FINITE196_NATIVE48_ADOPTION_BUILDER_INPUT_V1","current input schema");
  const roles=[],unique=new Map();
  function docmap(m,path){
    need(m && typeof m==="object" && !Array.isArray(m),"document map "+path);
    for(const [role,pin] of Object.entries(m)){
      need(pin && /^[a-f0-9]{40}$/.test(pin.git_blob) && Number.isSafeInteger(pin.bytes) && pin.bytes>=0 && /^[a-f0-9]{64}$/.test(pin.sha256),"complete pin "+path+"."+role);
      const old=unique.get(pin.git_blob);
      need(!old || H.equal(old,pin),"unique identity "+pin.git_blob);
      if(!old)unique.set(pin.git_blob,pin);
      roles.push({path:path+"."+role,pin});
    }
  }
  function visit(n,path){
    need(n && typeof n==="object" && typeof n.schema==="string" && n.documents,"nested input "+path);
    for(const [key,value] of Object.entries(n)){
      if(key==="schema")continue;
      if(key==="documents" || key.endsWith("_documents"))docmap(value,path+"."+key);
      else if(/^retained_native[0-9]+$/.test(key))visit(value,path+"."+key);
      else throw Error("Native48 immutable hydration: unexpected input key "+path+"."+key);
    }
  }
  visit(d.input,"input");
  const pins=[...unique.values()];
  const counts={role_occurrences:roles.length,unique_documents:pins.length,unique_bytes:pins.reduce((s,p)=>s+p.bytes,0),largest_document_bytes:Math.max(...pins.map(p=>p.bytes)),current_documents:Object.keys(d.input.documents).length,map_documents:d.source_input_maps.length};
  need(H.equal(counts,NATIVE48_HYDRATION_COUNTS) && H.equal(d.counts,counts),"complete recursive descriptor counts");
  return{descriptor:d,pins,roles,counts};
}

async function hydrateNative48AdoptionInput(readWhole,H,descriptorWrapper){
  if(typeof readWhole!=="function")throw Error("Native48 immutable hydration: exact whole-blob reader required");
  const view=describeNative48AdoptionInputHydration(descriptorWrapper,H);
  const cache=new Map();let next=0,callbackReads=0;
  async function worker(){
    while(next<view.pins.length){
      const pin=view.pins[next++];
      callbackReads++;
      const w=await readWhole(pin);
      if(!w || typeof w.raw!=="string" || !H.equal(w.pin,pin) || !H.equal(H.textPin(w.raw),pin))
        throw Error("Native48 immutable hydration: whole byte identity "+pin.git_blob);
      cache.set(pin.git_blob,{pin,raw:w.raw});
    }
  }
  await Promise.all(Array.from({length:4},()=>worker()));
  function docmap(m){return Object.fromEntries(Object.entries(m).map(([role,pin])=>[role,cache.get(pin.git_blob)]));}
  function assemble(n){
    const out={};
    for(const [key,value] of Object.entries(n)){
      if(key==="schema")out[key]=value;
      else if(key==="documents" || key.endsWith("_documents"))out[key]=docmap(value);
      else out[key]=assemble(value);
    }
    return out;
  }
  if(callbackReads!==view.counts.unique_documents || cache.size!==view.counts.unique_documents)
    throw Error("Native48 immutable hydration: incomplete whole-document cache");
  return{
    input:assemble(view.descriptor.input),
    readback:{
      schema:"P196_NATIVE48_ADOPTION_EXACT_IMMUTABLE_HYDRATION_READBACK_V1",
      status:"ALL_RECURSIVE_WHOLE_INPUTS_VERIFIED_NO_VALIDATOR_ENTRY",
      descriptor:NATIVE48_HYDRATION_DESCRIPTOR,
      source_input_maps:NATIVE48_HYDRATION_MAPS,
      counts:view.counts,
      callback_reads:callbackReads,
      maximum_concurrent_callback_reads:4,
      automatic_retries:0,
      verified_documents:view.pins,
      findings:[],
      current_or_retained_validator_calls:0,
      current_or_retained_builder_calls:0,
      observer_readMember_native_original_endpoint_ref_calls:0
    }
  };
}
