return function(H) {
function concat(parts){let n=0;for(const p of parts)n+=p.length;const out=new Uint8Array(n);let k=0;for(const p of parts){out.set(p,k);k+=p.length;}return out;}
function hexBytes(s){if(!/^[0-9a-f]{40}$/.test(s))throw Error("OID");return Uint8Array.from(s.match(/../g).map(v=>parseInt(v,16)));}
function bytesCompare(a,b){for(let i=0;i<Math.min(a.length,b.length);i++){if(a[i]!==b[i])return a[i]-b[i];}return a.length-b.length;}
function rawTree(rows){const items=rows.map(r=>{const mode=r.mode==="040000"?"40000":r.mode;if(!["40000","100644","100755","120000","160000"].includes(mode)||r.path.includes("/")||!r.path)throw Error("tree row");return {mode,name:r.path,sha:r.sha,sort:H.utf8(r.path+(mode==="40000"?"/":""))};}).sort((a,b)=>bytesCompare(a.sort,b.sort));
const names=new Set();return concat(items.map(r=>{if(names.has(r.name))throw Error("duplicate");names.add(r.name);return concat([H.utf8(r.mode+" "+r.name+"\0"),hexBytes(r.sha)]);}));}
function typed(kind,raw){return H.sha1(concat([H.utf8(kind+" "+raw.length+"\0"),raw]));}
function pinTree(rows){const raw=rawTree(rows);return {sha:typed("tree",raw),bytes:raw.length,sha256:H.sha256(raw)};}
function commitRaw(tree,parent,recipe){if(!/^[0-9a-f]{40}$/.test(tree)||!/^[0-9a-f]{40}$/.test(parent))throw Error("links");
return "tree "+tree+"\nparent "+parent+"\nauthor "+recipe.author+" "+recipe.timestamp+" "+recipe.timezone+"\ncommitter "+recipe.committer+" "+recipe.timestamp+" "+recipe.timezone+"\n\n"+recipe.message;}
return {concat,rawTree,typed,pinTree,commitRaw};
};