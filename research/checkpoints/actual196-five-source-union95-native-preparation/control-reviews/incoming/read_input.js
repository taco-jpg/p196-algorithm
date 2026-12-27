function readReviewInput(read,H){
 const M=JSON.parse(read("INPUT_MANIFEST.json")),same=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
 let text="";for(const p of M.parts){const s=read(p.path);if(!same(H(s),p))throw Error("Input part "+p.path);text+=s;}
 if(!same(H(text),M.skeleton_pin))throw Error("Whole input skeleton");
 const allowed=new Map(M.text_files.map(x=>[x.path,x])),cache=new Map();
 function decode(v){if(v&&typeof v==="object"&&!Array.isArray(v)&&Object.hasOwn(v,"$review_text_reference")){
   const path=v.$review_text_reference,p=allowed.get(path);
   if(Object.keys(v).length!==4||!p||!same(v,p)||!/^inputs\/text\/[0-9a-f]{40}\.txt$/.test(path))throw Error("Invalid complete text reference");
   if(!cache.has(path)){const body=read(path);if(!same(H(body),p))throw Error("Complete text pin "+path);cache.set(path,body);}
   return cache.get(path);
 }
 if(Array.isArray(v))return v.map(decode);
 if(v&&typeof v==="object")return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,decode(x)]));
 return v;}
 const value=decode(JSON.parse(text));
 if(cache.size!==M.text_files.length)throw Error("Unused or missing complete text input");
 return value;
}
