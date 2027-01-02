function hydrateNative36StaticInput(map,documents,H){
 if(map.schema!=="P196_NATIVE36_FULL_STATIC_INPUTS_V1")throw Error("Native36 static input schema");
 const d={...map.scalars};
 for(const[k,row]of Object.entries(map.documents)){
  const value=documents[k],raw=typeof value==="string"?value:value.raw;
  if(typeof raw!=="string"||!H.equal(H.textPin(raw),row.pin))throw Error("Whole exact input "+k);
  d[k]={raw,pin:row.pin};if(row.format==="json")d[k].data=JSON.parse(raw);
 }
 return d;
}
