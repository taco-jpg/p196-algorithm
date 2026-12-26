function remaining3ChunkedStoreAdapter(load, store) {
 const prefix="manager231_ng9_remaining3_attempt1_";
 const currentPrefix="manager231_ng9_remaining3_chunked_attempt1_";
 const keys=Object.freeze({
  manager231_ng9_remaining3_readiness_validator_source:"manager231_ng9_remaining3_chunked_readiness_validator_source",
  manager231_ng9_remaining3_candidate:"manager231_ng9_remaining3_chunked_candidate",
  manager231_ng9_remaining3_monitor_source:"manager231_ng9_remaining3_chunked_monitor_source",
  manager231_ng9_remaining3_activation_actual:"manager231_ng9_remaining3_chunked_activation_actual"
 });
 function mapped(k) {
  if(typeof k!=="string")throw Error("String store key required");
  return k.startsWith(prefix)?currentPrefix+k.slice(prefix.length):(keys[k]||k);
 }
 return {load:k=>load(mapped(k)),store:(k,v)=>store(mapped(k),v),mapped,keys,currentPrefix};
}

