return function build(H,T,F,O){
const checks=[],ck=(id,p)=>{checks.push({id,pass:!!p});if(!p)throw Error(id);},clean=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.size===undefined?{}:{size:e.size})}),same=(a,b)=>a&&b&&a.mode===b.mode&&a.type===b.type&&a.sha===b.sha;
const dirs=new Set([""]),leaves={},children={},seen=new Set();
for(const o of O){ck("typed-unique-addition/"+o.path,o.status==="A"&&o.before===null&&o.after.type==="blob"&&o.after.mode==="100644"&&Number.isSafeInteger(o.after.size)&&o.after.size>=0&&!seen.has(o.path)&&!o.path.startsWith("/")&&!o.path.split("/").includes(".."));seen.add(o.path);const i=o.path.lastIndexOf("/"),par=i<0?"":o.path.slice(0,i);(leaves[par]??=[]).push(o);let p=par;while(p){dirs.add(p);const j=p.lastIndexOf("/");p=j<0?"":p.slice(0,j);}}
for(const p of dirs)if(p){const i=p.lastIndexOf("/"),par=i<0?"":p.slice(0,i);(children[par]??=[]).push(p);}
const out={},recipes=[],boundaries=[];
for(const p of [...dirs].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length||a.localeCompare(b))){
ck("frontier/"+p,Object.hasOwn(F,p));const f=F[p],old=f?.tree||[],es=new Map(old.map(e=>[e.path,clean(e)]));if(f)ck("before-tree/"+p,T(H,old).sha===f.sha);
for(const o of leaves[p]||[]){const n=o.path.split("/").at(-1);ck("absent-new-path/"+o.path,!es.has(n));es.set(n,{path:n,...o.after});}
for(const c of children[p]||[]){const n=c.split("/").at(-1),e=es.get(n);ck("before-child/"+c,F[c]===null?!e:e?.type==="tree"&&e.sha===F[c].sha);ck("after-child/"+c,!!out[c]);es.set(n,{path:n,mode:"040000",type:"tree",sha:out[c].sha});}
const tree=[...es.values()].sort((a,b)=>a.path.localeCompare(b.path)),sha=T(H,tree).sha;out[p]={sha,tree};
const inv=new Map(tree.map(e=>[e.path,clean(e)]));for(const o of leaves[p]||[])inv.delete(o.path.split("/").at(-1));for(const c of children[p]||[]){const n=c.split("/").at(-1);if(F[c]===null)inv.delete(n);else inv.set(n,{path:n,mode:"040000",type:"tree",sha:F[c].sha});}
const invsha=T(H,[...inv.values()]).sha;ck("complete-inverse/"+p,f?invsha===f.sha:inv.size===0);
for(const e of old){const n=es.get(e.path);if(same(e,n)){if(e.size!==undefined)ck("unchanged-size/"+p+"/"+e.path,e.size===n.size);boundaries.push({...clean(e),path:p?p+"/"+e.path:e.path,basename:e.path});}}
recipes.push({path:p,before:f?{sha:f.sha,tree:old.map(clean)}:null,after:out[p],inverse_tree:f?invsha:null,inverse_empty:f===null});
}
recipes.sort((a,b)=>a.path.localeCompare(b.path));boundaries.sort((a,b)=>a.path.localeCompare(b.path));
return{schema:"p196.fixed9040-a-only-forward-inverse.v2",status:"PASS",base_tree:F[""].sha,candidate_tree:out[""].sha,counts:{added:O.length,modified:0,deleted:0,changed_directories:recipes.length,new_directories:recipes.filter(r=>!r.before).length,unchanged_boundaries:boundaries.length,conditions:checks.length},recipes,unchanged_boundaries:boundaries,checks};
};