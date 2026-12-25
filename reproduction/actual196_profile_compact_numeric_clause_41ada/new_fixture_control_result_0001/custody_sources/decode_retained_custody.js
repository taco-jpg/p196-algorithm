function decodeFixtureCustody(bundle,shaText) {
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",seen=new Set(),out={};
 for(const row of bundle.files){
  if(seen.has(row.path)||row.encoding!=="base64"||typeof row.data!=="string"||row.data.length%4||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(row.data))throw Error("Canonical custody transport");
  seen.add(row.path);
  let binary="";
  for(let i=0;i<row.data.length;i+=4){const a=alphabet.indexOf(row.data[i]),b=alphabet.indexOf(row.data[i+1]),c=row.data[i+2]==="="?0:alphabet.indexOf(row.data[i+2]),d=row.data[i+3]==="="?0:alphabet.indexOf(row.data[i+3]),n=(a<<18)|(b<<12)|(c<<6)|d;binary+=String.fromCharCode((n>>>16)&255);if(row.data[i+2]!=="=")binary+=String.fromCharCode((n>>>8)&255);if(row.data[i+3]!=="=")binary+=String.fromCharCode(n&255);}
  const raw=decodeURIComponent(escape(binary)),pin=shaText(raw);
  if(pin.sha256!==row.sha256||pin.bytes!==row.bytes)throw Error("Original custody hash/size "+row.path);
  out[row.path]=raw;
 }
 return out;
}