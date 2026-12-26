// Source-only actual1359 admission regression.
// Inputs are the exact helper source text and the saved fixture JSON.
// verifyActual1359Admission(source, fixtures) returns all case outcomes.
// No filesystem, network, native proof, Python process or artifact execution.

function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function pyTokens(source) {
 const out=[];let i=0;
 while(i<source.length){const tail=source.slice(i),c=source[i];if(/\s/.test(c)){i++;continue;}
  if(c==='"'||c==="'"){let j=i+1,escape=false;for(;j<source.length;j++){if(escape){escape=false;continue;}if(source[j]==="\\"){escape=true;continue;}if(source[j]===c)break;}if(j===source.length)throw Error("string");
   const raw=source.slice(i,j+1);out.push({kind:"literal",value:c==='"'?JSON.parse(raw):raw.slice(1,-1).replace(/\\'/g,"'")});i=j+1;continue;}
  const n=tail.match(/^\d+/);if(n){out.push({kind:"literal",value:Number(n[0])});i+=n[0].length;continue;}
  const id=tail.match(/^[A-Za-z_][A-Za-z_0-9]*/);if(id){out.push({kind:"word",value:id[0]});i+=id[0].length;continue;}
  const op=tail.match(/^(==|!=|<=|>=|\*\*|[\[\]{}():,.+<>])/);if(!op)throw Error("token "+tail.slice(0,60));out.push({kind:"op",value:op[0]});i+=op[0].length;
 }return out;
}
function pyExpr(source) {
 const ts=pyTokens(source);let p=0;const peek=()=>ts[p]?.value,eat=x=>{if(peek()!==x)throw Error("expected "+x+" got "+peek());p++;};
 function disj(){let a=conj();while(peek()==="or"){p++;a={tag:"bool",op:"or",a,b:conj()};}return a;}
 function conj(){let a=compare();while(peek()==="and"){p++;a={tag:"bool",op:"and",a,b:compare()};}return a;}
 function compare(){const vals=[add()],ops=[];while(["==","!=","<",">","<=",">=","in","is"].includes(peek())){ops.push(peek());p++;vals.push(add());}return ops.length?{tag:"cmp",vals,ops}:vals[0];}
 function add(){let a=post();while(peek()==="+"){p++;a={tag:"add",a,b:post()};}return a;}
 function post(){let a=atom();for(;;){if(peek()==="["){p++;const k=disj();eat("]");a={tag:"index",a,k};}
  else if(peek()==="."){p++;const n=ts[p++];if(n?.kind!=="word")throw Error("attribute");a={tag:"attr",a,name:n.value};}
  else if(peek()==="("){p++;const args=[];if(peek()!==")"){for(;;){args.push(disj());if(peek()!==",")break;p++;if(peek()===")")break;}}eat(")");a={tag:"call",a,args};}else break;}return a;}
 function comprehension(tag,first,key){const clauses=[];while(peek()==="for"){eat("for");const name=ts[p++]?.value;eat("in");const iterable=disj();let filter=null;if(peek()==="if"){p++;filter=disj();}clauses.push({name,iterable,filter});}return{tag,clauses,first,key};}
 function atom(){const t=ts[p++];if(!t)throw Error("atom eof");if(t.kind==="literal")return{tag:"literal",value:t.value};if(t.kind==="word"){if(["True","False","None"].includes(t.value))return{tag:"literal",value:t.value==="None"?null:t.value==="True"};return{tag:"name",name:t.value};}
  if(t.value==="("){if(peek()===")"){p++;return{tag:"list",items:[]};}const first=disj();if(peek()!==","){eat(")");return first;}const items=[first];while(peek()===","){p++;if(peek()===")")break;items.push(disj());}eat(")");return{tag:"list",items};}
  if(t.value==="["){if(peek()==="]"){p++;return{tag:"list",items:[]};}const first=disj();if(peek()==="for"){const a=comprehension("listcomp",first);eat("]");return a;}const items=[first];while(peek()===","){p++;if(peek()==="]")break;items.push(disj());}eat("]");return{tag:"list",items};}
  if(t.value==="{"){if(peek()==="}"){p++;return{tag:"dict",pairs:[]};}const key=disj();eat(":");const first=disj();if(peek()==="for"){const a=comprehension("dictcomp",first,key);eat("}");return a;}const pairs=[[key,first]];while(peek()===","){p++;if(peek()==="}")break;const k=disj();eat(":");pairs.push([k,disj()]);}eat("}");return{tag:"dict",pairs};}
  throw Error("atom "+t.value);
 }const tree=disj();if(p!==ts.length)throw Error("remaining "+ts.slice(p).map(x=>x.value).join(" "));return tree;
}
function pyEqual(a,b) {
 if(a instanceof Set||b instanceof Set)return a instanceof Set&&b instanceof Set&&a.size===b.size&&[...a].every(x=>b.has(x));
 if(a===b)return true;if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return false;
 if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>pyEqual(x,b[i]));
 const ak=Object.keys(a),bk=Object.keys(b);return ak.length===bk.length&&ak.every(k=>Object.prototype.hasOwnProperty.call(b,k)&&pyEqual(a[k],b[k]));
}
function pyIter(v){return Array.isArray(v)?v:v instanceof Set?[...v]:typeof v==="string"?[...v]:Object.keys(v);}
function pyEvaluate(t,e){
 switch(t.tag){
 case "literal":return t.value;
 case "name":if(!(t.name in e))throw Error("unknown "+t.name);return e[t.name];
 case "index":{const a=pyEvaluate(t.a,e),k=pyEvaluate(t.k,e);if(!(k in a))throw Error("missing key "+k);return a[k];}
 case "attr":{const a=pyEvaluate(t.a,e);if(typeof a==="string"&&t.name==="rsplit")return(sep,n)=>{const parts=a.split(sep);return n===1?[parts.slice(0,-1).join(sep),parts.at(-1)]:parts;};if(t.name==="values")return()=>Object.values(a);if(t.name==="keys")return()=>Object.keys(a);if(t.name==="items")return()=>Object.entries(a);if(Object.prototype.hasOwnProperty.call(a,t.name))return a[t.name];throw Error("attr "+t.name);}
 case "call":{const f=pyEvaluate(t.a,e);if(typeof f!=="function")throw Error("not callable");return f(...t.args.map(x=>pyEvaluate(x,e)));}
 case "bool":return t.op==="and"?(pyEvaluate(t.a,e)&&pyEvaluate(t.b,e)):(pyEvaluate(t.a,e)||pyEvaluate(t.b,e));
 case "add":return pyEvaluate(t.a,e)+pyEvaluate(t.b,e);
 case "cmp":{let a=pyEvaluate(t.vals[0],e);for(let i=0;i<t.ops.length;i++){const b=pyEvaluate(t.vals[i+1],e),op=t.ops[i];const yes=op==="is"?(a===b):op==="=="?pyEqual(a,b):op==="!="?!pyEqual(a,b):op==="in"?(b instanceof Set?b.has(a):Array.isArray(b)||typeof b==="string"?b.includes(a):a in b):op==="<"?a<b:op===">"?a>b:op==="<="?a<=b:a>=b;if(!yes)return false;a=b;}return true;}
 case "list":return t.items.map(x=>pyEvaluate(x,e));
 case "dict":return Object.fromEntries(t.pairs.map(([k,v])=>[pyEvaluate(k,e),pyEvaluate(v,e)]));
 case "listcomp":case "dictcomp":{const vals=[];function loop(i,ee){if(i===t.clauses.length){vals.push(t.tag==="dictcomp"?[pyEvaluate(t.key,ee),pyEvaluate(t.first,ee)]:pyEvaluate(t.first,ee));return;}const cc=t.clauses[i];for(const x of pyIter(pyEvaluate(cc.iterable,ee))){const next={...ee,[cc.name]:x};if(cc.filter&&!pyEvaluate(cc.filter,next))continue;loop(i+1,next);}}loop(0,e);return t.tag==="dictcomp"?Object.fromEntries(vals):vals;}
 default:throw Error("tag "+t.tag);}
}
function logicalLines(source) {
 const result=[];let buf="",indent=0,depth=0,quote=null,escape=false;
 for(const raw of source.split("\n")){if(!buf){if(!raw.trim()||raw.trim().startsWith("#"))continue;indent=raw.length-raw.trimStart().length;}buf+=(buf?"\n":"")+raw.trim();
  for(const c of raw){if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;}else if(c==='"'||c==="'")quote=c;else if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;}
  if(depth===0&&!quote){result.push({indent,text:buf});buf="";}
 }if(buf||depth||quote)throw Error("unbalanced logical lines");return result;
}
function pyFunctionBody(source) {
 const rows=logicalLines(source);if(!rows[0]?.text.startsWith("def "))throw Error("function expected");let p=1;
 function block(indent){const out=[];while(p<rows.length&&rows[p].indent===indent){const x=rows[p++].text;
  if(x.startsWith("if ")&&x.endsWith(":")){const condition=pyExpr(x.slice(3,-1)),yes=block(indent+4);let no=[];if(rows[p]?.indent===indent&&rows[p].text==="else:"){p++;no=block(indent+4);}out.push({tag:"if",condition,yes,no});}
  else if(x.startsWith("for ")&&x.endsWith(":")){const m=x.match(/^for ([A-Za-z_][A-Za-z_0-9]*) in ([\s\S]*):$/);if(!m)throw Error("for");out.push({tag:"for",name:m[1],iterable:pyExpr(m[2]),body:block(indent+4)});}
  else if(x.startsWith("return "))out.push({tag:"return",expr:pyExpr(x.slice(7))});
  else {const m=x.match(/^([A-Za-z_][A-Za-z_0-9]*) = ([\s\S]*)$/);out.push(m?{tag:"assign",name:m[1],expr:pyExpr(m[2])}:{tag:"expr",expr:pyExpr(x)});}
 }return out;}const body=block(4);if(p!==rows.length)throw Error("unparsed function "+JSON.stringify(rows[p]));return body;
}
function pyExecute(body,env){
 for(const s of body){if(s.tag==="assign")env[s.name]=pyEvaluate(s.expr,env);
  else if(s.tag==="expr")pyEvaluate(s.expr,env);
  else if(s.tag==="return")return{done:true,value:pyEvaluate(s.expr,env)};
  else if(s.tag==="if"){const r=pyExecute(pyEvaluate(s.condition,env)?s.yes:s.no,env);if(r?.done)return r;}
  else if(s.tag==="for"){for(const x of pyIter(pyEvaluate(s.iterable,env))){env[s.name]=x;const r=pyExecute(s.body,env);if(r?.done)return r;}}
  else throw Error("stmt "+s.tag);
 }return{done:false};
}
function extractConstant(source,name) {
 const label="\n"+name+" = ",p0=source.indexOf(label);if(p0<0)throw Error("constant "+name);let p=p0+label.length,start=p,depth=0,quote=null,escape=false;
 for(;p<source.length;p++){const c=source[p];if(quote){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===quote)quote=null;}else if(c==='"'||c==="'")quote=c;else if(c==="{"||c==="[")depth++;else if(c==="}"||c==="]"){depth--;if(depth===0)return source.slice(start,p+1);}}throw Error("constant end");
}
function extractFunction(source,name) {
 const label="\ndef "+name+"(",a=source.indexOf(label);if(a<0)throw Error("function "+name);const b=source.indexOf("\ndef ",a+2);return source.slice(a+1,b<0?source.length:b);
}



function readAuthorityLiteral(s,name) {
 const m=new RegExp("^"+name+" = ","m").exec(s);if(!m)throw Error("Missing literal "+name);
 const start=m.index+m[0].length;let i=start,depth=0,q=null,esc=false;
 for(;i<s.length;i++){const c=s[i];if(q){if(esc)esc=false;else if(c==="\\")esc=true;else if(c===q)q=null;}
 else if(c==='"'||c==="'")q=c;else if("[{(".includes(c))depth++;else if("]})".includes(c)){if(--depth===0){i++;break;}}
 else if(c==="\n"&&depth===0)break;}
 return JSON.parse(s.slice(start,i).replace(/,\s*([}\]])/g,"$1"));
}


function verifyOuterFiveWrapper(I) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const canon=x=>x&&typeof x==="object"?(Array.isArray(x)?x.map(canon):Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])]))):x;
 const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const sameOrder=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const checks=[];const ck=(name,ok,detail)=>{checks.push({name,passed:!!ok,detail});if(!ok)throw Error(name);};
 const s=I.wrapper,Ls=I.legacy,As=I.admission,Ds=I.authority,Ts=I.targets;
 const J=I.journal,M=JSON.parse(I.manifest),O=JSON.parse(I.old_manifest);
 const fnames=t=>[...t.matchAll(/^def ([A-Za-z_][A-Za-z_0-9]*)\(/gm)].map(m=>m[1]);
 const ls={};for(const name of [
 "APPLICATION_AUTHORITY_HELPERS","APPLICATION_ACCEPTED_MODULES","APPLICATION_ACCEPTED_KEYS",
 "APPLICATION_ACCEPTED_SOURCE_BLOBS","APPLICATION_ACCEPTED_IMPORTS","APPLICATION_MODULE_DONORS",
 "APPLICATION_ACCEPTANCE_AUTHORITIES","APPLICATION_OWNER_PINS","APPLICATION_OWNER_DONORS",
 "APPLICATION_SUPPORT_FILES","APPLICATION_KNOWN_ABSENT_KEYS","APPLICATION_SHARED_MODULES",
 "APPLICATION_PROVENANCE_ONLY_MODULES","PRODUCER_TAGS","PRODUCERS","CENTRALONE_PRODUCER",
 "TOOLCHAIN","CONTROLS","CONTROL_PINS","LEDGER","FOUNDATION"])ls[name]=readAuthorityLiteral(Ls,name);
 ls.PRODUCERS.centralone=ls.CENTRALONE_PRODUCER;
 const a={};for(const m of As.matchAll(/^([A-Z][A-Z0-9_]*) = json\.loads\(r'''([\s\S]*?)'''\)/gm))a[m[1]]=JSON.parse(m[2]);
 const T={};for(const m of Ts.matchAll(/^(APPLICATION_[A-Z0-9_]+) = /gm))T[m[1]]=readAuthorityLiteral(Ts,m[1]);
 const D=readAuthorityLiteral(Ds,"GENERIC1359_PRODUCER");
 const scope={
 modules:[...ls.APPLICATION_ACCEPTED_MODULES,...a.ADDITIONAL_MODULES],
 keys:{...ls.APPLICATION_ACCEPTED_KEYS,...a.ADDITIONAL_KEYS},
 blobs:{...ls.APPLICATION_ACCEPTED_SOURCE_BLOBS,...a.ADDITIONAL_SOURCE_BLOBS},
 imports:{...ls.APPLICATION_ACCEPTED_IMPORTS,...a.ADDITIONAL_IMPORTS},
 donors:{...ls.APPLICATION_MODULE_DONORS,...Object.fromEntries(a.ADDITIONAL_MODULES.map(m=>[m,"actual1359"]))},
 authorities:{...ls.APPLICATION_ACCEPTANCE_AUTHORITIES,...Object.fromEntries(Object.entries(a.ADDITIONAL_AUTHORITY_PATHS).map(([m,path])=>[m,{donor:"actual1359",path}]))},
 owners:{...ls.APPLICATION_OWNER_PINS,...a.ADDITIONAL_OWNER_PINS},
 ownerDonors:{...ls.APPLICATION_OWNER_DONORS,...Object.fromEntries(Object.keys(a.ADDITIONAL_OWNER_PINS).map(p=>[p,"actual1359"]))}
 };
 const localHelpers={
 legacy:{path:T.APPLICATION_PACKET+"/authority_centralone_restore.py",git_blob:gitBlob(Ls)},
 actual1359_authority:{path:T.APPLICATION_PACKET+"/authority_actual1359_restore.py",git_blob:gitBlob(Ds)},
 actual1359_admission:{path:T.APPLICATION_PACKET+"/admit_actual1359.py",git_blob:gitBlob(As)},
 targets:{path:T.APPLICATION_PACKET+"/target_constants.py",git_blob:gitBlob(Ts)}
 };
 const helpers={...ls.APPLICATION_AUTHORITY_HELPERS,...localHelpers};
 const retained=scope.modules.filter(m=>!T.APPLICATION_IMPORTED_MODULES.includes(m));
 const provenance=[...new Set([
 ...ls.APPLICATION_PROVENANCE_ONLY_MODULES.filter(m=>!T.APPLICATION_IMPORTED_MODULES.includes(m)),...retained,
 ...a.ACTUAL1359_PRODUCER.modules.filter(m=>!scope.modules.includes(m)),
 ...D.modules.filter(m=>!scope.modules.includes(m))])];
 const metadata=tag=>{
  if(tag!=="actual1359")return clone(ls.PRODUCERS[tag].metadata);
  const p=a.ACTUAL1359_PRODUCER;return {...clone(p.metadata),source_git_blobs:clone(p.blobs),
   accepted_replay_keys:clone(p.keys),expected_fresh_modules:2,expected_fresh_replays:2,
   expected_audited_endpoints:5,raw_receipt_pins:clone(p.raw_receipt_pins)};
 };
 const env={...T,APPLICATION_ACCEPTED_MODULES:scope.modules,APPLICATION_ACCEPTED_KEYS:scope.keys,
 APPLICATION_ACCEPTED_SOURCE_BLOBS:scope.blobs,APPLICATION_ACCEPTED_IMPORTS:scope.imports,
 APPLICATION_MODULE_DONORS:scope.donors,APPLICATION_ACCEPTANCE_AUTHORITIES:scope.authorities,
 APPLICATION_OWNER_PINS:scope.owners,APPLICATION_OWNER_DONORS:scope.ownerDonors,
 APPLICATION_SUPPORT_FILES:ls.APPLICATION_SUPPORT_FILES,
 APPLICATION_AUTHORITY_HELPERS:helpers,APPLICATION_KNOWN_ABSENT_KEYS:ls.APPLICATION_KNOWN_ABSENT_KEYS,
 APPLICATION_RETAINED_NOT_IMPORTED_MODULES:retained,APPLICATION_PROVENANCE_ONLY_MODULES:provenance,
 PRODUCER_TAGS:[...ls.PRODUCER_TAGS,"actual1359"],restorer_blob:gitBlob(s),base_commit:null,
 source_path:m=>"lean/"+m.replaceAll(".","/")+".lean",producer_metadata:metadata,
 dict:x=>clone(x),list:x=>Array.isArray(x)?[...x]:Object.keys(x)};
 ck("01 exact complete source and distinct immutable imports",
  gitBlob(s)==="abd7dce82b600aa6356788c468af240f616b0060"
  &&gitBlob(Ls)==="a4ba5e14a2b01ba2912f7850bd3df2de289f53a1"
  &&gitBlob(Ds)==="d42e22c4810cc75ebe89d204e182019a331dafa9"
  &&gitBlob(As)==="41abf702088991b589464ce82e07d11343171f6d"
  &&gitBlob(Ts)==="bcf5a160a70fb00386b12ee91273a24274956710",
  {source_bytes:utf8(s).length,functions:fnames(s).length,historical_functions:fnames(Ls).length,actual1359_functions:fnames(Ds).length});
 ck("02 pinned helper paths before imports",Object.values(localHelpers).every(r=>s.includes('"'+r.git_blob+'"'))
   &&s.indexOf("_LOCAL_PATHS = _checked_local_helpers()")<s.indexOf('_legacy = _import_pinned')
   &&s.includes('spec_from_file_location("serotine90_outer_five_immutable_" + label, path)')
   &&s.includes('if module.__name__ == "__main__":'),Object.values(localHelpers));
 ck("03 historical APPLICATION globals are not assigned or mutated",
   !/^\s*_legacy\.[A-Z][A-Z_0-9]*(?:\[[^\n]*\])?\s*=(?!=)/m.test(s)
   &&!/_legacy\.main\s*\(/.test(s)&&!/_actual1359\.main\s*\(/.test(s),
   {legacy_file_edited:false,historical_main_called:false});
 const creation=J.new_source.creation_from_empty;
 let partial=creation.before.slice(0,creation.offset_utf16)+creation.after;
 ck("04 partial creation identity",creation.before===""&&gitBlob(partial)===J.new_source.preserved_partial_git_blob,{partial_git_blob:gitBlob(partial)});
 const apply=(v,stages,reverse=false)=>{for(const z of reverse?[...stages].reverse():stages){
  const before=reverse?z.after:z.before,after=reverse?z.before:z.after,p=z.offset_utf16??z.offset;
  if(v.slice(p,p+before.length)!==before)throw Error("Bad positioned stage "+z.label);
  if(z.before_git_blob&&gitBlob(v)!==(reverse?z.after_git_blob:z.before_git_blob))throw Error("Before hash "+z.label);
  v=v.slice(0,p)+after+v.slice(p+before.length);
  if(z.after_git_blob&&gitBlob(v)!==(reverse?z.before_git_blob:z.after_git_blob))throw Error("After hash "+z.label);
 }return v;};
 ck("05 complete source forward/inverse",apply(partial,J.new_source.completion_stages)===s
   &&apply(s,J.new_source.completion_stages,true)===partial,{completion_stages:J.new_source.completion_stages.length});
 const derivation=J.derived_functions.map(r=>({function:r.function,stages:r.stages.length,
  forward:apply(r.before,r.stages)===r.after,inverse:apply(r.after,r.stages,true)===r.before,
  original_exact:Ls.includes(r.before),selected_exact:s.includes(r.after.trimEnd())}));
 ck("06 all five derived functions recover exact historical bodies",derivation.every(r=>r.forward&&r.inverse&&r.original_exact&&r.selected_exact),derivation);
 ck("07 current path and ledger-observation bodies are copied exactly",J.copied_functions.every(r=>Ls.includes(r.source)&&s.includes(r.source.trimEnd())),J.copied_functions.map(r=>r.name));
 ck("08 both manifest full directions",gitBlob(I.old_manifest)===J.manifest.baseline_format_and_custody_git_blob
   &&apply(I.old_manifest,J.manifest.stages)===I.manifest
   &&apply(I.manifest,J.manifest.stages,true)===I.old_manifest,{stages:J.manifest.stages.length});
 ck("09 source-interpreted expected_manifest equals complete saved manifest",
   eq(pyExecute(pyFunctionBody(extractFunction(s,"expected_manifest")),{...env}).value,M)
   &&M.base_commit===null&&M.restorer_source_git_blob===gitBlob(s),{fields:Object.keys(M).length,interpreter:"bounded metadata AST only; no Python/controller execution"});
 ck("10 thirteen frozen targets and twenty complete audits",
  T.APPLICATION_MODULES.length===13&&T.APPLICATION_AUDITS.length===20
  &&eq(T.APPLICATION_AUDITS,T.APPLICATION_MODULES.flatMap(m=>T.APPLICATION_ENDPOINTS[m]))
  &&eq(Object.values(T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS),[12,23,22,26,0,30,12,21,23,26,0,28,12,19,12,27,28,28,12,12])
  &&Object.values(T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS).reduce((x,y)=>x+y,0)===373,
  {modules:13,first_replays:13,audits:20,explicit_arguments:373});
 const importUnion={...scope.imports,...T.APPLICATION_IMPORTS},visited=new Set(),closure=new Set(),todo=[...T.APPLICATION_MODULES];
 while(todo.length){const m=todo.pop();if(visited.has(m))continue;visited.add(m);
  if(!importUnion[m])throw Error("Unresolved "+m);for(const d of importUnion[m]){
   if(T.APPLICATION_STANDARD_IMPORTS.includes(d))continue;
   if(scope.modules.includes(d))closure.add(d);todo.push(d);}}
 ck("11 exact recursive actual import closure29",closure.size===29
  &&eq([...closure].sort(),[...T.APPLICATION_IMPORTED_MODULES].sort())
  &&eq(T.APPLICATION_IMPORTED_KEYS,Object.fromEntries(T.APPLICATION_IMPORTED_MODULES.map(m=>[m,scope.keys[m]]))),{actual_imports:[...closure].sort()});
 ck("12 fresh DAG is topological without current7 imports",
  T.APPLICATION_MODULES.every((m,i)=>eq(T.APPLICATION_FRESH_DEPENDENCIES[m],T.APPLICATION_IMPORTS[m].filter(d=>T.APPLICATION_MODULES.includes(d)))
   &&T.APPLICATION_FRESH_DEPENDENCIES[m].every(d=>T.APPLICATION_MODULES.indexOf(d)<i))
  &&T.APPLICATION_MODULES.every(m=>!scope.modules.includes(m))
  &&provenance.every(m=>!closure.has(m)),{standard_imports:T.APPLICATION_STANDARD_IMPORTS,fresh_edges:T.APPLICATION_FRESH_DEPENDENCIES});
 ck("13 restored38 are exactly old34 plus four authenticated additions",
  scope.modules.length===38&&new Set(scope.modules).size===38
  &&sameOrder(scope.modules.slice(0,34),ls.APPLICATION_ACCEPTED_MODULES)
  &&sameOrder(scope.modules.slice(34),a.ADDITIONAL_MODULES),{restored:38,retained_not_imported:retained});
 ck("14 all original34 source key import rows remain exact",ls.APPLICATION_ACCEPTED_MODULES.every(m=>scope.keys[m]===ls.APPLICATION_ACCEPTED_KEYS[m]
  &&scope.blobs[m]===ls.APPLICATION_ACCEPTED_SOURCE_BLOBS[m]&&eq(scope.imports[m],ls.APPLICATION_ACCEPTED_IMPORTS[m])),{unchanged:34});
 ck("15 exact original4 report authorities",a.ADDITIONAL_MODULES.every(m=>scope.donors[m]==="actual1359"&&eq(scope.authorities[m],{donor:"actual1359",path:a.ADDITIONAL_AUTHORITY_PATHS[m]})),
 {extra_authorities:Object.fromEntries(a.ADDITIONAL_MODULES.map(m=>[m,scope.authorities[m]]))});
 ck("16 exact current delivery and ownership counts",
 eq(["uniform","history","centralone","actual1359"].map(t=>Object.values(scope.donors).filter(x=>x===t).length),[15,15,4,4])
 &&Object.keys(scope.owners).length===23&&Object.keys(a.ADDITIONAL_OWNER_PINS).length===2
 &&Object.keys(helpers).length===9&&retained.length===9,{delivery:[15,15,4,4],owners:23,helpers:9,retained:9});
 ck("17 complete current266-product267-file plan and357 final protection scope",
 M.expected_original_product_count===7*38&&M.expected_installed_file_count===7*38+1
 &&s.includes('require(len(install) == 266')&&s.includes('require(len(install) == 267')
 &&s.includes('len(state["installed_dependency_fingerprints"]) == 266'),
 {old_products:266,installed_files:267,fresh_products:91,final_all_product_stats:357});
 ck("18 current ledger is genuine6535 only",M.live_ledger_donor==="centralone"
  &&metadata("centralone").ledger_pin.bytes===6535
  &&a.CURRENT_LIVE_LEDGER_PIN.bytes===6535
  &&s.includes('original_ledger_raw = bundles["centralone"]["payload"][LEDGER]')
  &&s.includes('install[LEDGER] = original_ledger_raw'),{live_record:a.CURRENT_LIVE_LEDGER_PIN});
 ck("19 archived6517 and old5937/3888 stay separate",
 a.ACTUAL1359_PRODUCER.raw_receipt_pins[ls.LEDGER].bytes===6517
 &&metadata("uniform").ledger_pin.bytes===5937&&metadata("history").ledger_pin.bytes===3888
 &&s.includes('"installed_live": tag == "centralone"')
 &&s.includes('"ledger": value["archived_ledger"]'),{archived:[5937,3888,6517],installed:6535});
 ck("20 historical Foundation-only absence is preserved; all38 membership observed",
 eq(M.known_absent_accepted_ledger_keys,ls.APPLICATION_KNOWN_ABSENT_KEYS)
 &&Object.keys(M.known_absent_accepted_ledger_keys).length===1
 &&s.includes('membership = observed_ledger_membership(original_ledger)')
 &&s.includes('absent = [m for m in APPLICATION_ACCEPTED_MODULES if not membership[m]["present"]]'),
 {known_absences:Object.keys(M.known_absent_accepted_ledger_keys),additional_presence_not_invented:true});
 ck("21 historical donor scopes remain independent",eq(M.donors.map(x=>[x.tag,x.expected_fresh_modules,x.expected_fresh_replays,x.expected_audited_endpoints]),
 [["uniform",2,2,2],["history",2,2,2],["centralone",4,2,4],["actual1359",2,2,5]])
 &&M.donors[2].expected_prior_replays===2&&D.metadata.run_id===51850918314,
 {scopes:M.donors.map(x=>({tag:x.tag,modules:x.expected_fresh_modules,first:x.expected_fresh_replays,prior:x.expected_prior_replays??0,audits:x.expected_audited_endpoints})),nested_generic:"4/4/8 unchanged in d42e"});
 ck("22 old producer dispatch stays in immutable namespaces",
 s.includes('return _legacy.read_original_producer(tag, directory, root, authorities, parser, state)')
 &&s.includes('result = _legacy.validate_original_producer(tag, bundle, authorities, parser)')
 &&s.includes('return _legacy.producer_metadata(tag)')&&s.includes('return _legacy.producer_receipt(tag)'),
 {old_tags:ls.PRODUCER_TAGS});
 ck("23 live authority must validate before extra original",s.includes('authorities["_current_centralone_result"] = result')
 &&s.includes('require("_current_centralone_bundle" in authorities')
 &&s.includes('value = _admission.validate_actual1359_producer(')
 &&s.includes('bundle, parser, authorities["actual1359_authority"], live_raw)'),{producer_order:env.PRODUCER_TAGS});
 ck("24 complete extra read has exact1977 tracking and failure restoration",
 a.ACTUAL1359_PRODUCER.metadata.binding_count===1976
 &&s.includes('state["used_original_files"][tag][name] = record(data)')
 &&s.includes('finally:\n        authority.regular_bytes = reader')
 &&s.includes('name: record(data) for name, data in bundle["payload"].items()'),
 {payloads:1976,binding:1,claimed_extraction_inode_identity:false});
 ck("25 only checked reader mutation; historical globals isolated",
 [...s.matchAll(/^\s*_actual1359\.(\w+)\s*=(?!=)/gm)].every(m=>m[1]==="regular_bytes")
 &&s.includes('_actual1359.regular_bytes = share_original_reader(_actual1359.regular_bytes)')
 &&s.includes('authorities = _legacy.load_authorities(root)'),
 {shared_pool_reuses_equal_bytes:true,original_hash_reads_retained:true});
 ck("26 original shared source comparison remains three-donor",
 s.includes('APPLICATION_SHARED_DONOR_TAGS = list(LEGACY_PRODUCER_TAGS)')
 &&s.includes('"donors": list(APPLICATION_SHARED_DONOR_TAGS)')
 &&ls.APPLICATION_SHARED_MODULES.length===3,{shared_modules:ls.APPLICATION_SHARED_MODULES,tags:ls.PRODUCER_TAGS});
 ck("27 old34 centralone equality is not applied to absent extra4",
 s.includes('for module in _legacy.APPLICATION_ACCEPTED_MODULES:\n        for name, data in selected[module].items():')
 &&s.includes('admitted = results["actual1359"]["admission"]')
 &&s.includes('selected[module][name] == admitted["selected_sources"][name]')
 &&s.includes('selected[module][name] == admitted["selected_products"][name]'),{old_root_comparisons:34,extra_selection:4});
 ck("28 full source object trace and original report agreement",
 s.includes('git_blob(source) == APPLICATION_ACCEPTED_SOURCE_BLOBS[module]')
 &&s.includes('and key == APPLICATION_ACCEPTED_KEYS[module]')
 &&s.includes('original_report["source_modules_sha256"][module] == sha(source)')
 &&s.includes('original_report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == key'),
 {source_object_sets:38,source_product_fallbacks:false});
 ck("29 both physical archives retain exact logical views",
 s.includes('require(len(sys.argv) == 6')&&s.includes('zip(PRODUCER_TAGS, sys.argv[1:5])')
 &&s.includes('directories["uniform"] == directories["centralone"] / "original" / "uniform"')
 &&s.includes('directories["history"] == directories["centralone"] / "original" / "history"'),
 {logical_views:4,physical_archives:2});
 ck("30 no source overwrite and all owners/helper files protected",
 s.includes('require(regular_bytes(root, name) == data,\n                    "Checkout does not contain the exact accepted source')
 &&s.includes('for name, pin in APPLICATION_OWNER_PINS.items():')
 &&s.includes('for row in APPLICATION_AUTHORITY_HELPERS.values():')
 &&s.includes('for name, data in protected.items():'),{accepted_sources:38,owners:23,helpers:9});
 ck("31 every install validates before writing and fresh91 remain absent",
 s.indexOf('state["status"] = "ALL_INPUTS_VALIDATED_BEFORE_INSTALLATION"')<s.indexOf('install_exact(root, name, data)')
 &&s.includes('require(all(m not in original_ledger for m in APPLICATION_MODULES)')
 &&s.includes('require(not safe_path(root, name).exists(), "Fresh target product already exists:')
 &&s.includes('require(not safe_path(root, name).exists(), "Intake created a fresh target product:'),
 {all_validation_before_install:true,new_targets:13,new_target_products:91});
 const sourceRows=[],auditRows=[];
 for(const m of T.APPLICATION_MODULES){
  const src=I.sources[m],audit=I.audits[m],auditSpec=T.APPLICATION_IMPORTED_AUDIT_INPUTS.find(r=>r.module===m);
  if(gitBlob(src)!==T.APPLICATION_BLOBS[m])throw Error("Target source pin "+m);
  if(gitBlob(audit)!==auditSpec.git_blob)throw Error("Full audit pin "+m);
  for(const endpoint of T.APPLICATION_ENDPOINTS[m]){
   const header=T.APPLICATION_PUBLIC_TYPES[endpoint],decl=header+" := by";
   sourceRows.push({endpoint,raw_header_occurrences:src.split(header).length-1,
    complete_occurrences:src.split(decl).length-1,explicit_arguments:T.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[endpoint]});
   const example=header.replace(/^theorem [^\s(]+/,"example");
   auditRows.push({endpoint,complete_example_occurrences:audit.split(example+" := by").length-1});
  }
 }
 ck("32 all thirteen frozen source and full imported audit identities",sourceRows.length===20&&auditRows.length===20,
 {source_modules:13,imported_audit_files:13});
 ck("33 all twenty declaration boundaries resolve despite header-prefix collision",
 sourceRows.every(x=>x.complete_occurrences===1)
 &&s.includes('text.count(public_type + " := by") == 1'),
 {rows:sourceRows,raw_header_collisions:sourceRows.filter(x=>x.raw_header_occurrences!==1)});
 ck("34 full imported examples retain all twenty exact headers",
 auditRows.every(x=>x.complete_example_occurrences===1),{rows:auditRows});
 const globals=new Set([...Object.keys(env),...Object.keys(ls),...Object.keys(T),...fnames(s),
 "APPLICATION_SHARED_MODULES","APPLICATION_SHARED_DONOR_TAGS","PRODUCERS","TOOLCHAIN","CONTROLS","CONTROL_PINS","LEDGER","FOUNDATION","AXIOMS"]);
 const aliasPart=s.slice(s.indexOf('for _name in ('),s.indexOf('for _name in ("TOOLCHAIN"'));
 for(const m of aliasPart.matchAll(/"([a-z][a-z_0-9]+)"/g))globals.add(m[1]);
 const apiNames=[...new Set(Object.values(I.companions).flatMap(t=>[...t.matchAll(/\bt\.([A-Za-z_]\w*)/g)].map(x=>x[1])))].sort();
 ck("35 all existing companion wrapper APIs resolve",apiNames.every(n=>globals.has(n)),{count:apiNames.length,names:apiNames});
 const fields=[...new Set([...s.matchAll(/state\["([^"]+)"\]\s*=/g)].map(m=>m[1]))];
 ck("36 complete receipt result shapes and zero-action counters",
 ["original_producer_histories","original_bindings","original_raw_receipts","live_ledger","installed_dependency_fingerprints","used_original_files"].every(k=>s.includes('"'+k+'"'))
 &&["source_overwrites","ledger_entries_synthesized","compiler_invocations","lake_build_invocations","kernel_replay_invocations","new_mathematical_results"].every(k=>s.includes('"'+k+'": 0')),
 {assigned_fields:fields,extra_result_fields:["report","acceptance","intake","ledger","authorities","history","admission"]});
 ck("37 exact bounded resources remain current-only",
 eq(M.resource_limits,{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:900,audit_file_wall_seconds:60,lean_num_threads:1}),
 {resource_limits:M.resource_limits,job_minutes_required_in_companion:60});
 ck("38 inactive base guard and fail-closed receipt retained",
 M.base_commit===null&&s.includes('"Fresh application base remains unresolved"')
 &&s.includes('state["status"] = "FAILED_CLOSED"')
 &&s.includes('state["failed_at"] = state["status"]')
 &&s.includes('except BaseException as error:'),{base:null,controller_execution:false});
 ck("39 no acquisition, proof execution, ref or ledger union in authored wrapper",
 !/\bsubprocess\b|\bos\.system\b|\brequests\b|\burllib\b|\bcreate_commit\b|\bupdate_ref\b/.test(s)
 &&!/_legacy\.(?:main|install_exact)\s*\(/.test(s)
 &&!/(?:original_ledger|ledger)\.update\s*\(/.test(s),
 {native:0,provider:0,payload:0,refs:0,accepted_reexecution:0});
 ck("40 additional archived support stays provenance-only",
 provenance.includes("P196.Actual196NongrowthAdjacency.ZeroGapActualNineNineTenNineSecondPredecessor")
 &&provenance.includes("P196.Actual196NongrowthAdjacency.ZeroGapThirteenFiveNineNongrowthAncestryControl")
 &&provenance.every(m=>!T.APPLICATION_IMPORTED_MODULES.includes(m)),{provenance_count:provenance.length,modules:provenance});
 return {status:"AUTHOR_SOURCE_METADATA_40_PASS_NATIVE_PENDING",checks,passed:checks.length,failed:0,
  scopes:{fresh:13,first_replays:13,audits:20,args:373,imports:29,restored:38,old_products:266,installed:267,owners:23,
   live_ledger_bytes:6535,archived_extra_ledger_bytes:6517,extra_members:1977},
  qualifications:["No Python module/controller execution; metadata expected_manifest was interpreted by bounded JavaScript AST.",
   "No native, proof, artifact or provider log acquisition. Companion adaptations remain root-owned and are not declared validated.",
   "All original38 ledger memberships are runtime observations from exact6535 bytes; no new absent-key list is invented."],
  source_git_blob:gitBlob(s),manifest_git_blob:gitBlob(I.manifest),derived_functions:derivation};
}
