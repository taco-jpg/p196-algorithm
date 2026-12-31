function lookupExisting(I){
const defs=new Map(),memo=new Map();
for(const s of I.sources)for(const m of s.matchAll(/^def\s+(\w+)\s*:\s*CodeTree\s*:=\s*(.*)$/gm))defs.set(m[1],m[2]);
function parseDef(name){if(memo.has(name))return memo.get(name);const ts=defs.get(name).match(/\.node|\.empty|[()]|\d+|leaf\d+/g);let i=0;function tree(){const t=ts[i++];if(t==="("){const a=tree();if(ts[i++]!==")")throw Error("closing token");return a;}if(t===".empty")return null;if(t===".node"){const key=Number(ts[i++]),rank=Number(ts[i++]);return{key,rank,left:tree(),right:tree()};}if(/^leaf/.test(t))return parseDef(t);throw Error("token "+t);}const out=tree();if(i!==ts.length)throw Error("trailing tokens");memo.set(name,out);return out;}
const root=parseDef("fset");function lookup(n,k){while(n){if(k<n.key)n=n.left;else if(n.key<k)n=n.right;else return n.rank;}return null;}
return I.words.map(word=>{const key=word.reduce((a,x)=>19*a+x,1);return{word,key,rank:lookup(root,key)};});
}
