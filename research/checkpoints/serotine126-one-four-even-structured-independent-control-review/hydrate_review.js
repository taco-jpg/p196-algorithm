async function hydrate14318(descriptor,refs,readText,H){
const texts=new Map();
await Promise.all(refs.map(async r=>{if(r.id<0||typeof r.commit!=="string"||!/^[0-9a-f]{40}$/.test(r.commit)||r.path.startsWith("/")||r.path.split("/").includes(".."))throw Error("Unsafe immutable reference");
const text=await readText(r);if(typeof text!=="string")throw Error("Expected complete UTF8 text");const p=H(text);if(p.bytes!==r.pin.bytes||p.sha256!==r.pin.sha256||p.git_blob!==r.pin.git_blob)throw Error("Immutable input mismatch "+r.id);texts.set(r.id,text);}));
function expand(x){if(x&&typeof x==="object"&&!Array.isArray(x)&&Object.keys(x).length===1&&Object.hasOwn(x,"$immutable_text")){if(!texts.has(x.$immutable_text))throw Error("Missing input");return texts.get(x.$immutable_text);}if(Array.isArray(x))return x.map(expand);if(x&&typeof x==="object")return Object.fromEntries(Object.entries(x).map(([k,v])=>[k,expand(v)]));return x;}
return expand(descriptor);
}
