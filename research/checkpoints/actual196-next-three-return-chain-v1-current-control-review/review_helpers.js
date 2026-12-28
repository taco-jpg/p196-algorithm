function receiverBlocks(s){const d=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],s.slice(m.index,d[i+1]?.index??s.length)]));}
function zeroBranchBlocks(source){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)],out={};
 for(let i=0;i<ds.length;i++)out[ds[i][2]]=source.slice(ds[i].index,i+1<ds.length?ds[i+1].index:source.lastIndexOf("\nend ")).trimEnd();
 return out;
}
function extractNative119(source,audit,namespace){
 const ds=[...source.matchAll(/^(?:(private) )?(?:theorem|def) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];
 const pubs=ds.filter(x=>!x[1]),examples=[...audit.matchAll(/^example\b/gm)];
 const rawPublic={},rawExpanded={},fullPublic={},fullExpanded={},order={},counts={},calls={};
 function binders(type){
  let i=0,names=[];
  while(i<type.length){while(i<type.length&&/\s/.test(type[i]))i++;if(type[i]!=="(")break;const start=++i;let depth=1,colon=-1;
   while(i<type.length&&depth){if(type[i]==="(")depth++;if(type[i]===")")depth--;if(type[i]===":"&&depth===1&&colon<0)colon=i;i++;}
   if(depth||colon<0)throw Error("Unbalanced explicit binder");
   const ns=type.slice(start,colon).trim().split(/\s+/);if(ns.some(n=>!/^[A-Za-z_][A-Za-z0-9_]*$/.test(n)))throw Error("Unexpected explicit binder");names.push(...ns);
  }if(type[i]!==":")throw Error("Missing result separator");return names;
 }
 for(let i=0;i<pubs.length;i++){
  const d=pubs[i],n=namespace+"."+d[2],start=d.index+d[0].length,end=source.indexOf(":=",start);
  if(end<0||!examples[i])throw Error("Incomplete source/audit");
  const es=examples[i].index+examples[i][0].length,ee=audit.indexOf(":=",es);
  rawPublic[n]=source.slice(start,end);rawExpanded[n]=audit.slice(es,ee);fullPublic[n]=rawPublic[n].trim();fullExpanded[n]=rawExpanded[n].trim();
  order[n]=binders(rawPublic[n]);counts[n]=order[n].length;
  const next=i+1<examples.length?examples[i+1].index:audit.length;
  const body=audit.slice(ee,next).split(/^(?:#print|end\s)/m)[0].trim();
  const m=/^:=\s*(?:by\s+exact\s+)?([A-Za-z0-9_.]+)\s+([\s\S]*?)\s*$/.exec(body);
  if(!m)throw Error("Missing exact imported caller");
  calls[n]={endpoint:m[1],args:m[2].trim().split(/\s+/)};
 }
 return {namespace,blocks:zeroBranchBlocks(source),public_names:Object.keys(rawPublic),example_count:examples.length,
  full_public_types:fullPublic,full_expanded_types:fullExpanded,raw_public_types:rawPublic,raw_expanded_types:rawExpanded,
  argument_order:order,explicit_argument_counts:counts,calls,private_names:ds.filter(x=>x[1]).map(x=>x[2])};
}


function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function same(a,b){return JSON.stringify(stable(a))===JSON.stringify(stable(b));}
function jsonBytes(x){return JSON.stringify(stable(x),null,2).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";}


function pythonJSON(code,name){
 const m=new RegExp("^\\s*"+name+"\\s*=\\s*","m").exec(code);if(!m)throw Error("No constant "+name);
 let i=m.index+m[0].length,start=i,depth=0,quote=false,esc=false;
 if(!"{[\"".includes(code[i]))throw Error("NonJSON assignment "+name);
 if(code[i]==='"'){i++;for(;i<code.length;i++){if(esc)esc=false;else if(code[i]==="\\")esc=true;else if(code[i]==='"')return JSON.parse(code.slice(start,i+1));}throw Error("Unclosed string");}
 for(;i<code.length;i++){const c=code[i];if(quote){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')quote=false;}else if(c==='"')quote=true;else if(c==="["||c==="{")depth++;else if(c==="]"||c==="}"){depth--;if(!depth)return JSON.parse(code.slice(start,i+1));}}
 throw Error("Unclosed JSON "+name);
}
function methods(code){const m=[...code.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],code.slice(x.index,m[i+1]?.index??code.length)]));}
function canonical(value){return JSON.stringify(stable(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
function projectDataValid(p,u,targets){
 const fields=["module","imports","source","object","restoration","accepted_key","acceptance_kind"];
 if(!same(p.old_modules,u.providers.map(x=>Object.fromEntries(fields.map(k=>[k,x[k]])))))return false;
 if(!same(p.new_modules,targets.map(x=>Object.fromEntries(["module","imports","endpoints"].map(k=>[k,x[k]])))))return false;
 if(!same(p.project_order,[...u.order,...targets.map(x=>x.module)]))return false;
 const seen=new Set();for(const node of [...p.old_modules,...p.new_modules]){const deps=node.imports.filter(x=>x.startsWith("P196."));if(!same(p.project_edges[node.module],deps)||deps.some(d=>!seen.has(d)))return false;seen.add(node.module);}return seen.size===p.project_order.length&&Object.keys(p.project_edges).length===seen.size;
}
function reverseMetadata(current,pair,ck){
 let obj=JSON.parse(current);
 function target(root,path){let t=root;for(const k of path.slice(0,-1)){if(!t||!Object.hasOwn(t,k))throw Error("Missing frame path");t=t[k];}return t;}
 for(const f of [...pair.frames].reverse()){const t=target(obj,f.path),key=f.path.at(-1);ck("metadata current frame "+pair.file+"/"+f.path.join("."),Object.hasOwn(t,key)===f.after_exists&&(!f.after_exists||same(t[key],f.after)));if(f.before_exists)t[key]=structuredClonePortable(f.before);else delete t[key];}
 for(const order of pair.object_key_orders||[]){let o=order.path.length?order.path.reduce((v,k)=>v[k],obj):obj;ck("metadata key set "+pair.file+"/"+order.path.join("."),same(Object.keys(o).sort(),[...order.before].sort()));const reordered=Object.fromEntries(order.before.map(k=>[k,o[k]]));if(!order.path.length)obj=reordered;else target(obj,order.path)[order.path.at(-1)]=reordered;}
 return JSON.stringify(obj,null,2)+"\n";
}
function structuredClonePortable(x){return JSON.parse(JSON.stringify(x));}
