function run(a,b,t){
const defs={};
function parse(s){const tok=s.match(/\.node|\.empty|leaf\d{4}|\(|\)|\d+/g)||[];if(tok.join("")!==s.replace(/\s/g,""))throw Error("token");let i=0;function e(){const x=tok[i++];if(x==="("){const n=e();if(tok[i++]!==")")throw Error("paren");return n;}if(x===".empty")return null;if(x===".node"){const k=Number(tok[i++]),r=Number(tok[i++]);if(!Number.isInteger(k)||!Number.isInteger(r))throw Error("number");return{k,r,l:e(),h:e()};}if(/^leaf\d{4}$/.test(x||""))return{ref:x};throw Error("expression");}const n=e();if(i!==tok.length)throw Error("trailing");return n;}
for(const s of[a,b])for(const m of s.matchAll(/^def (leaf\d{4}) : CodeTree := ([\s\S]*?)(?=\n\n\/--|\n\nend Agent124\.FwdW3)/gm))defs[m[1]]=parse(m[2].trim());
const m=t.match(/^def fset : CodeTree := ([\s\S]*?)\n\nend Agent124\.FwdW3/m);if(!m)throw Error("fset");const root=parse(m[1]);
return [[10,18,0],[10,18,9]].map(word=>{const code=word.reduce((a,d)=>19*a+d,1),path=[];let n=root;while(n){if(n.ref){if(!Object.hasOwn(defs,n.ref))throw Error("leaf");path.push({leaf:n.ref});n=defs[n.ref];continue;}path.push({key:n.k,rank:n.r});if(code<n.k)n=n.l;else if(n.k<code)n=n.h;else return{word,code,result:{some:n.r},path};}return{word,code,result:{none:true},path};});
}
return run;
