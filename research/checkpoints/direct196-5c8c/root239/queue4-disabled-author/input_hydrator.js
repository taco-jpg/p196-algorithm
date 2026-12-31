return function hydrate(P,H){
if(P.schema!=="P196_QUEUE4_LOSSLESS_AUTHOR_DOCUMENT_SET_V1")throw Error("Author document schema");
const docs=new Map(),identities=new Map();
for(const row of P.documents){const pin=H.pin(row.body);if(docs.has(row.git_blob)||pin.git_blob!==row.git_blob)throw Error("Author document identity");docs.set(row.git_blob,row.body);identities.set(row.git_blob,pin);}
function walk(v){if(v===null||typeof v!=="object")return v;if(Array.isArray(v))return v.map(walk);
if(typeof v.$document==="string"){const body=docs.get(v.$document);if(typeof body!=="string")throw Error("Missing author document");const pin=identities.get(v.$document);if(pin.bytes!==v.pin.bytes||pin.sha256!==v.pin.sha256||pin.git_blob!==v.pin.git_blob)throw Error("Author full identity");const out={body,pin:v.pin};for(const[k,x]of Object.entries(v))if(k!=="$document"&&k!=="pin")out[k]=walk(x);return out;}
return Object.fromEntries(Object.entries(v).map(([k,x])=>[k,walk(x)]));}
return walk(P.root);
};