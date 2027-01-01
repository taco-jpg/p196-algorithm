return function(H,T,base,operations,providers){
"use strict";
const need=(x,s)=>{if(!x)throw Error(s);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),dirs={},paths=new Set([""]),seen=new Set();
need(base&&/^[0-9a-f]{40}$/.test(base.commit)&&/^[0-9a-f]{40}$/.test(base.tree)&&Number.isSafeInteger(base.files),"Exact base");
const counts={A:0,M:0,D:0,R:0};
for(const op of operations){
 need(typeof op.path==="string"&&op.path.length>0&&!op.path.startsWith("/")&&!/[\\\u0000-\u001f\u007f]/.test(op.path)&&op.path.split("/").every(x=>x&&x!=="."&&x!==".."),"Safe exact path");
 need(!seen.has(op.path),"Distinct operation path");seen.add(op.path);
 need(op.after&&op.after.type==="blob"&&["100644","100755"].includes(op.after.mode)&&/^[0-9a-f]{40}$/.test(op.after.git_blob)&&Number.isSafeInteger(op.after.bytes)&&op.after.bytes>=0,"Exact regular after leaf");
 if(op.before===null)counts.A++;else{need(op.before&&op.before.type==="blob"&&["100644","100755"].includes(op.before.mode)&&/^[0-9a-f]{40}$/.test(op.before.git_blob)&&Number.isSafeInteger(op.before.bytes)&&op.before.bytes>=0,"Exact regular before leaf");need(op.before.git_blob!==op.after.git_blob||op.before.mode!==op.after.mode,"Real modification");counts.M++;}
 const ps=op.path.split("/");for(let i=1;i<ps.length;i++)paths.add(ps.slice(0,i).join("/"));
}
need(same([...paths].sort(),Object.keys(providers).sort()),"Exact affected provider domain");
for(const path of paths){
 const p=providers[path];
 if(p===null)dirs[path]={path,children:{},leaves:{},before_sha:null,provider:null,before_entries:[],after_entries:[]};
 else{need(p&&typeof p.complete_provider_utf8==="string"&&same(H.pin(p.complete_provider_utf8),p.identity),"Whole provider body");const b=JSON.parse(p.complete_provider_utf8);need(b.truncated===false&&same(b,p.parsed)&&T(H,b.tree).sha===b.sha,"Complete native provider");dirs[path]={path,children:{},leaves:{},before_sha:b.sha,provider:p.complete_provider_utf8,before_entries:b.tree,after_entries:[]};}
}
need(dirs[""].before_sha===base.tree,"Exact native base root");
for(const path of paths){if(path==="")continue;const a=path.split("/"),name=a.pop(),parent=a.join("/"),d=dirs[path],pd=dirs[parent],e=pd.before_entries.find(x=>x.path===name);need(d.before_sha===null?!e:e&&e.mode==="040000"&&e.type==="tree"&&e.sha===d.before_sha,"Exact parent beforeimage or absent new directory");pd.children[name]=path;}
for(const op of operations){const a=op.path.split("/"),name=a.pop(),d=dirs[a.join("/")],e=d.before_entries.find(x=>x.path===name);need(op.before===null?!e:e&&e.mode===op.before.mode&&e.type==="blob"&&e.sha===op.before.git_blob&&e.size===op.before.bytes,"Exact sized beforeimage or absence");d.leaves[name]=op;}
const order=[...paths].sort((a,b)=>b.split("/").filter(Boolean).length-a.split("/").filter(Boolean).length||a.localeCompare(b));
for(const path of order){const d=dirs[path],m=new Map(d.before_entries.map(e=>[e.path,{...e}]));for(const [name,op]of Object.entries(d.leaves))m.set(name,{path:name,mode:op.after.mode,type:"blob",sha:op.after.git_blob,size:op.after.bytes});for(const [name,ch]of Object.entries(d.children))m.set(name,{path:name,mode:"040000",type:"tree",sha:dirs[ch].after_sha});d.after_entries=[...m.values()];d.after_sha=T(H,d.after_entries).sha;
 const inv=new Map(d.after_entries.map(e=>[e.path,{...e}]));for(const name of [...Object.keys(d.leaves),...Object.keys(d.children)]){const old=d.before_entries.find(x=>x.path===name);if(old)inv.set(name,old);else inv.delete(name);}need(d.before_sha===null?inv.size===0:T(H,[...inv.values()]).sha===d.before_sha,"Whole native inverse");
}
return{schema:"p196.bounded-native-tree-work.v1",base,operations,expected_tree:dirs[""].after_sha,expected_files:base.files+counts.A,counts,directories:dirs};
};