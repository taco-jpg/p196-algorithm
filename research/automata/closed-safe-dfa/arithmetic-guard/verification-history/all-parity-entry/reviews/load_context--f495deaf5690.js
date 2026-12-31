async function loadGuard11StaticContext(input,readText,H){
 const context={...input.literals},read=async pin=>{const raw=await readText(pin.git_blob);if(!H.equal(H.textPin(raw),pin))throw Error("Static input identity "+pin.git_blob);return raw;};
 for(const[k,s]of Object.entries(input.fields)){const raw=await read(s.pin);context[k]=s.kind==="json"?JSON.parse(raw):raw;}
 for(const[k,s]of Object.entries(input.arrays)){context[k]=[];for(const pin of s.pins){const raw=await read(pin);context[k].push(s.kind==="json"?JSON.parse(raw):raw);}}
 context.members={};for(const pin of input.member_pins)context.members[pin.git_blob]=await read(pin);
 return context;
}
