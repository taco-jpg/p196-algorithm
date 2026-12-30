return function(H,I){
function pin(s){if(typeof s!=="string")throw Error("HASH_TEXT");if(s.length<262144)return H.pin(s);
let size=0;for(const c of s){const n=c.codePointAt(0);size+=n<128?1:n<2048?2:n<65536?3:4;}
const st=I.identityStart(size);for(let p=0;p<s.length;){let q=Math.min(p+65536,s.length);if(q<s.length&&s.charCodeAt(q-1)>=55296&&s.charCodeAt(q-1)<=56319&&s.charCodeAt(q)>=56320&&s.charCodeAt(q)<=57343)q--;I.identityUpdate(st,H.utf8(s.slice(p,q)));p=q;}return I.identityFinish(st);}
function identity(a){if(a.length<262144)return H.identity(a);const st=I.identityStart(a.length);for(let p=0;p<a.length;p+=65536)I.identityUpdate(st,a.subarray(p,Math.min(p+65536,a.length)));return I.identityFinish(st);}
return {...H,pin,identity};};