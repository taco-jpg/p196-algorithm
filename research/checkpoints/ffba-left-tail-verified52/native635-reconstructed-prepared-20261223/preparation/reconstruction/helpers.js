
function need(x,m){if(!x)throw Error(m);}
function cp(x){return JSON.parse(JSON.stringify(x));}
function identity(s){let p=pin(s);return {bytes:p.bytes,sha256:p.sha256,git_blob:p.computed_git_blob};}
function literalMap(s,m){const esc=x=>x.replace(/[\^$.*+?()[\]{}|\\]/g,"\\$&");const re=new RegExp(Object.keys(m).sort((a,b)=>b.length-a.length).map(esc).join("|"),"g");return s.replace(re,x=>m[x]);}
function integerMap(s,m){return s.replace(/\b[0-9]+\b/g,x=>Object.prototype.hasOwnProperty.call(m,x)?String(m[x]):x);}
function lineInverse(before,after){const a=before.match(/[^\n]*\n|[^\n]+$/g)||[],b=after.match(/[^\n]*\n|[^\n]+$/g)||[];need(a.length===b.length,"Line counts differ");let edits=[];for(let i=0;i<a.length;i++)if(a[i]!==b[i])edits.push({line:i+1,before:a[i],after:b[i]});let f=a.slice(),r=b.slice();for(const e of edits){need(f[e.line-1]===e.before&&r[e.line-1]===e.after,"Line mismatch");f[e.line-1]=e.after;r[e.line-1]=e.before;}need(f.join("")===after&&r.join("")===before,"Whole inverse");return {before:identity(before),after:identity(after),edits,forward_exact:true,inverse_exact:true};}
