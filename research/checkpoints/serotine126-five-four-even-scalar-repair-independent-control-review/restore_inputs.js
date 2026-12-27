function restoreInput(value,files){
 if(value&&typeof value==="object"&&!Array.isArray(value)&&Object.keys(value).length===1&&typeof value.$text==="string"){
  if(typeof files[value.$text]!=="string")throw Error("Missing complete input asset: "+value.$text);
  return files[value.$text];
 }
 if(Array.isArray(value))return value.map(x=>restoreInput(x,files));
 if(value&&typeof value==="object")return Object.fromEntries(Object.entries(value).map(([k,v])=>[k,restoreInput(v,files)]));
 return value;
}

