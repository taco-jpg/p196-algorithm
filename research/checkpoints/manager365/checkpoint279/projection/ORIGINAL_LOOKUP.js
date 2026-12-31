return function(treeFiles,words){
const defs=new Map(),cache=new Map();
for(const f of treeFiles){const re=/def\s+(\w+)\s*:\s*CodeTree\s*:=\s*([^\n]+)/g;let m;while((m=re.exec(f.body)))defs.set(m[1],m[2]);}
function tree(name){if(cache.has(name))return cache.get(name);const s=defs.get(name);if(!s)throw Error("Missing tree "+name);const ts=s.match(/\(|\)|\.node|\.empty|leaf\d{4}|\d+/g)||[];let i=0;function term(){const t=ts[i++];if(t==="("){const n=term();if(ts[i++]!==")")throw Error("close");return n;}if(t===".empty")return null;if(t===".node"){const k=Number(ts[i++]),r=Number(ts[i++]);return {k,r,l:term(),h:term()};}if(/^leaf\d{4}$/.test(t||""))return tree(t);throw Error("token "+t);}const v=term();if(i!==ts.length)throw Error("trailing");cache.set(name,v);return v;}
const root=tree("fset");
function member(w){const key=w.reduce((a,x)=>19*a+x,1),path=[];let t=root;while(t){path.push(t.k);if(key===t.k)return {word:w,code:key,rank:t.r,path};t=key<t.k?t.l:t.h;}return {word:w,code:key,rank:null,path};}

return words.map(member);
};