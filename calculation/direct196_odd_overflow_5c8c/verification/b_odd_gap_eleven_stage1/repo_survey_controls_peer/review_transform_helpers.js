function change(s,g,rev){const pos=rev?g.after_offsets:g.before_offsets,from=rev?g.after:g.before,to=rev?g.before:g.after;if(pos.length!==g.count||pos.some(n=>s.slice(n,n+from.length)!==from))throw Error("span mismatch "+g.label);for(const n of [...pos].sort((a,b)=>b-a))s=s.slice(0,n)+to+s.slice(n+from.length);return s;}

function clone(x){return JSON.parse(JSON.stringify(x));}

function norm(x){if(Array.isArray(x))return x.map(norm);if(x&&typeof x==="object")return Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])]));return x;}

function equal(a,z){return JSON.stringify(norm(a))===JSON.stringify(norm(z));}

function apply(x,op,rev){
 const path=op.path;let p=x;for(const k of path.slice(0,-1)){if(!p||!Object.prototype.hasOwnProperty.call(p,k))throw Error("missing parent "+path.join("."));p=p[k];}
 const k=path[path.length-1],action=rev?(op.op==="add"?"remove":op.op==="remove"?"add":"replace"):op.op,from=rev?op.after:op.before,to=rev?op.before:op.after,exists=Object.prototype.hasOwnProperty.call(p,k);
 if(action==="add"&&exists)throw Error("existing add "+path.join("."));
 if(action!=="add"&&(!exists||!equal(p[k],from)))throw Error("before mismatch "+path.join("."));
 if(action==="remove"){if(Array.isArray(p))p.splice(Number(k),1);else delete p[k];}
 else if(action==="add"&&Array.isArray(p))p.splice(Number(k),0,clone(to));
 else p[k]=clone(to);
 return x;
}

function ordered(x,rows){
 const map=new Map(rows.map(r=>[JSON.stringify(r.path),r.keys]));
 function go(x,path){if(Array.isArray(x))return x.map((v,i)=>go(v,[...path,i]));if(x&&typeof x==="object"){const ks=map.get(JSON.stringify(path))||Object.keys(x);if(ks.length!==Object.keys(x).length||ks.some(k=>!Object.prototype.hasOwnProperty.call(x,k)))throw Error("order keys "+path.join("."));return Object.fromEntries(ks.map(k=>[k,go(x[k],[...path,k])]));}return x;}return go(x,[]);
}

function patchBody(old,patch){const ol=old.split("\n"),pl=patch.split("\n");let out=[],cursor=0;for(let i=0;i<pl.length;i++){const h=pl[i].match(/^@@ -(\d+)(?:,\d+)? \+(\d+)(?:,\d+)? @@/);if(!h)continue;const at=Number(h[1])-1;out.push(...ol.slice(cursor,at));cursor=at;for(i++;i<pl.length&&!pl[i].startsWith("@@ ");i++){const l=pl[i];if(l.startsWith(" ")){if(ol[cursor]!==l.slice(1))throw Error("context mismatch");out.push(ol[cursor++]);}else if(l.startsWith("-")){if(ol[cursor]!==l.slice(1))throw Error("remove mismatch");cursor++;}else if(l.startsWith("+"))out.push(l.slice(1));else if(l.startsWith("\\")||l===""){}else throw Error("patch token");}i--;}out.push(...ol.slice(cursor));return out.join("\n");}
