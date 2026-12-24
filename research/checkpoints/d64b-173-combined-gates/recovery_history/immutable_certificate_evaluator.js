function parseNatList(s){if(!/^[\d,\[\]\s]+$/.test(s))throw Error("not a numeric list");return JSON.parse(s);}
function parsePairs(s){if(!/^[\d,()\[\]\s]+$/.test(s))throw Error("not a pair list");return JSON.parse(s.replace(/\(/g,"[").replace(/\)/g,"]"));}
function defRhs(s,name){const re=new RegExp("def "+name+"[^\\n]*?:=\\s*([\\s\\S]*?)(?=\\n\\n|$)");const m=s.match(re);if(!m)throw Error("definition absent "+name);return m[1].trim();}
function parseFamilies(s){const out={};for(const m of s.matchAll(/^def prefixes(\d+)[^\n]*?:=\s*([^\n]+)/gm)){if(m[1]==="0"&&m[2].includes("rejectedPairs"))continue;out[+m[1]]=parseNatList(m[2].trim());}return out;}
function parseFrames(s){const at=s.indexOf("def frames : List Frame := [");const end=s.indexOf("\n]",at);const body=s.slice(at,end);const out=[];for(const m of body.matchAll(/\{([^{}]+)\}/g)){const f={};for(const kv of m[1].matchAll(/(\w+)\s*:=\s*(\[[\d,\s]*\]|true|false|\d+)/g)){const v=kv[2];f[kv[1]]=v[0]==="["?parseNatList(v):v==="true"?true:v==="false"?false:+v;}if(Object.keys(f).length!==15)throw Error("frame fields "+Object.keys(f).length);out.push(f);}if(out.length!==76)throw Error("frames "+out.length);return out;}
function norm(P,k){const ds=[];for(const x of P){const y=x+k;ds.push(y%10);k=Math.floor(y/10);}return {ds,carry:k};}
function pref(f,P,b){const lo=norm(P,f.lowIn),hi=norm([...P].reverse(),b);const high=[...(hi.carry===0?f.highLeft0:f.highLeft1),...hi.ds.reverse()];return {raw:lo.ds.map((x,j)=>x+high[j]),gate:hi.carry===0?f.prefix0:f.prefix1};}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function prefixOK(f,P,b){const x=pref(f,P,b);return x.gate&&equal(x.raw.slice(0,f.targetLeft.length),f.targetLeft);}
function choice(f,D,P,b){if(!prefixOK(f,P,b))return 0;const raw=pref(f,P,b).raw;const i=D.findIndex(U=>f.targetLeft.length+U.length<=P.length&&equal(raw.slice(0,f.targetLeft.length+U.length),[...f.targetLeft,...U]));if(i<0)throw Error("no existing target "+JSON.stringify({P,b,raw}));return i;}

