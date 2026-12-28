function stable(x){return Array.isArray(x)?x.map(stable):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,stable(x[k])])):x;}
function canonical(value){return JSON.stringify(stable(value)).replace(/[\u007f-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));}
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

function receiverBlocks(s){const d=[...s.matchAll(/^(?:def|class) ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],s.slice(m.index,d[i+1]?.index??s.length)]));}
function methods(s){const b=receiverBlocks(s).NativeGate,d=[...b.matchAll(/^    def ([A-Za-z_][A-Za-z0-9_]*)\b/gm)];return Object.fromEntries(d.map((m,i)=>[m[1],b.slice(m.index,d[i+1]?.index??b.length)]));}
function diffJson(b,a,p=[]){if(JSON.stringify(b)===JSON.stringify(a))return[];const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);if(obj(b)&&obj(a)){let out=[];for(const k of new Set([...Object.keys(b),...Object.keys(a)])){const be=Object.hasOwn(b,k),ae=Object.hasOwn(a,k);if(!be||!ae)out.push({path:p.concat(k),before_exists:be,after_exists:ae,...(be?{before:b[k]}:{}),...(ae?{after:a[k]}:{})});else out.push(...diffJson(b[k],a[k],p.concat(k)));}return out;}return[{path:p,before_exists:true,after_exists:true,before:b,after:a}];}
function applyFrames(input,frames,inverse=false){let x=JSON.parse(JSON.stringify(input));for(const f of inverse?[...frames].reverse():frames){const from=inverse?"after":"before",to=inverse?"before":"after";if(!f.path.length){if(JSON.stringify(x)!==JSON.stringify(f[from]))throw Error("Root frame");x=JSON.parse(JSON.stringify(f[to]));continue;}let at=x;for(const k of f.path.slice(0,-1))at=at[k];const k=f.path.at(-1);if(Object.hasOwn(at,k)!==f[from+"_exists"]||(f[from+"_exists"]&&JSON.stringify(at[k])!==JSON.stringify(f[from])))throw Error("Frame precondition");if(f[to+"_exists"])at[k]=JSON.parse(JSON.stringify(f[to]));else delete at[k];}return x;}
function objectOrders(b,a,p=[]){const obj=x=>x&&typeof x==="object"&&!Array.isArray(x);if(!obj(b)||!obj(a))return[];const out=[];if(JSON.stringify(Object.keys(b))!==JSON.stringify(Object.keys(a)))out.push({path:p,before:Object.keys(b),after:Object.keys(a)});for(const k of Object.keys(b))if(Object.hasOwn(a,k))out.push(...objectOrders(b[k],a[k],p.concat(k)));return out;}
function restoreOrders(input,orders,inverse=false){const key=inverse?"before":"after",by=new Map(orders.map(o=>[JSON.stringify(o.path),o[key]]));function walk(x,p=[]){if(Array.isArray(x))return x.map((v,i)=>walk(v,p.concat(i)));if(!x||typeof x!=="object")return x;const order=by.get(JSON.stringify(p))||Object.keys(x);if(order.length!==Object.keys(x).length||order.some(k=>!Object.hasOwn(x,k)))throw Error("Order keys");return Object.fromEntries(order.map(k=>[k,walk(x[k],p.concat(k))]));}return walk(input);}
function pyAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m"),m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 const start=m.index+m[0].length;let end=start,quote=null,escape=false,depth=0,started=false;
 for(;end<source.length;end++){const c=source[end];
  if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;continue;}
  if(c==='"'||c==="'"){quote=c;started=true;continue;}
  if("([{".includes(c)){depth++;started=true;}else if(")]}".includes(c)){depth--;if(depth===0){end++;break;}}
  else if(c==="\n"&&depth===0)break;else if(!/\s/.test(c))started=true;
 }
 const raw=source.slice(start,end).trimEnd();return{name,from:m.index,to:start+raw.length,raw,whole:source.slice(m.index,start+raw.length)};
}
function pyJSON(raw){return JSON.parse(raw.replace(/\bNone\b/g,"null").replace(/\bTrue\b/g,"true").replace(/\bFalse\b/g,"false"));}
function pyDump(v,indent=1){return JSON.stringify(v,null,indent).replace(/\bnull\b/g,"None").replace(/\btrue\b/g,"True").replace(/\bfalse\b/g,"False");}

module.exports={stable,canonical,receiverBlocks,methods,pyAssignment,pyJSON};

module.exports={canonical,pyAssignment,pyJSON,receiverBlocks,methods,diffJson,applyFrames,objectOrders,restoreOrders,extractNative119};
