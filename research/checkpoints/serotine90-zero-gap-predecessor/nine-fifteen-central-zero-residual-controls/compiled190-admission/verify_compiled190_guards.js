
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
 function atom(){if(peek()==="not"){p++;return {tag:"not",a:post()};}const t=ts[p++];if(!t)throw Error("atom eof");if(t.kind==="literal")return{tag:"literal",value:t.value};if(t.kind==="word"){if(["True","False","None"].includes(t.value))return{tag:"literal",value:t.value==="None"?null:t.value==="True"};return{tag:"name",name:t.value};}
  if(t.value==="("){if(peek()===")"){p++;return{tag:"list",items:[]};}const first=disj();if(peek()!==","){eat(")");return first;}const items=[first];while(peek()===","){p++;if(peek()===")")break;items.push(disj());}eat(")");return{tag:"list",items};}
  if(t.value==="["){if(peek()==="]"){p++;return{tag:"list",items:[]};}const first=disj();if(peek()==="for"){const a=comprehension("listcomp",first);eat("]");return a;}const items=[first];while(peek()===","){p++;if(peek()==="]")break;items.push(disj());}eat("]");return{tag:"list",items};}
  if(t.value==="{"){if(peek()==="}"){p++;return{tag:"dict",pairs:[]};}const key=disj();if(peek()!==":"){const items=[key];while(peek()===","){p++;if(peek()==="}")break;items.push(disj());}eat("}");return {tag:"set",items};}eat(":");const first=disj();if(peek()==="for"){const a=comprehension("dictcomp",first,key);eat("}");return a;}const pairs=[[key,first]];while(peek()===","){p++;if(peek()==="}")break;const k=disj();eat(":");pairs.push([k,disj()]);}eat("}");return{tag:"dict",pairs};}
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
 case "attr":{const a=pyEvaluate(t.a,e);if(t.name==="get")return(k,d=null)=>Object.prototype.hasOwnProperty.call(a,k)?a[k]:d;if(t.name==="encode")return(enc)=>{if(enc!=="utf-8")throw Error("encoding");return utf8(a);};if(t.name==="values")return()=>Object.values(a);if(t.name==="keys")return()=>Object.keys(a);if(t.name==="items")return()=>Object.entries(a);if(Object.prototype.hasOwnProperty.call(a,t.name))return a[t.name];throw Error("attr "+t.name);}
 case "call":{const f=pyEvaluate(t.a,e);if(typeof f!=="function")throw Error("not callable");return f(...t.args.map(x=>pyEvaluate(x,e)));}
 case "not":return !pyTruth(pyEvaluate(t.a,e));
 case "set":return new Set(t.items.map(x=>pyEvaluate(x,e)));
 case "bool":return t.op==="and"?(pyTruth(pyEvaluate(t.a,e))&&pyTruth(pyEvaluate(t.b,e))):(pyTruth(pyEvaluate(t.a,e))||pyTruth(pyEvaluate(t.b,e)));
 case "add":return pyEvaluate(t.a,e)+pyEvaluate(t.b,e);
 case "cmp":{let a=pyEvaluate(t.vals[0],e);for(let i=0;i<t.ops.length;i++){const b=pyEvaluate(t.vals[i+1],e),op=t.ops[i];const yes=op==="is"?(a===b):op==="=="?pyEqual(a,b):op==="!="?!pyEqual(a,b):op==="in"?(b instanceof Set?b.has(a):Array.isArray(b)||typeof b==="string"?b.includes(a):a in b):op==="<"?a<b:op===">"?a>b:op==="<="?(a instanceof Set&&b instanceof Set?[...a].every(v=>b.has(v)):a<=b):a>=b;if(!yes)return false;a=b;}return true;}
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

function pyTruth(x){return x!==null && x!==undefined && x!==false && x!==0 && (typeof x==="string"||Array.isArray(x)?x.length!==0:x instanceof Set?x.size!==0:typeof x==="object"?Object.keys(x).length!==0:true);}
function extractCalls(source,name){
 const rows=[];let pos=0;
 for(;;){const at=source.indexOf(name+"(",pos);if(at<0)break;let depth=1,q=null,escape=false,p=at+name.length+1;
  for(;p<source.length&&depth;p++){const c=source[p];if(q){if(escape)escape=false;else if(c==="\\")escape=true;else if(c===q)q=null;}else if(c==="'"||c==='"')q=c;else if(c==="(")depth++;else if(c===")")depth--;}
  if(depth)throw Error("unclosed call");rows.push(source.slice(at,p));pos=p;
 }return rows;
}
function runCompiled190Regression(source, fixtures) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const spec=fixtures.spec, fn=extractFunction(source,"validate_original190_failure_report");
 const calls=extractCalls(fn,"t.require"), primary=pyExpr(calls[0]), axiomGuard=pyExpr(calls[3]);
 const cases=[];
 function test(label,mutate,expected=true){
   const report=clone(fixtures.report_scope_fixture), checks=[];
   if(mutate)mutate(report);
   const t={
     TOOLCHAIN:fixtures.toolchain,CONTROL_PINS:fixtures.control_pins,AXIOMS:new Set(fixtures.allowed_axioms),
     require:(condition,message)=>{checks.push({message,passed:!!condition});if(!condition)throw Error(message);},
     git_blob:bytes=>typeof bytes==="string"?gitBlob(bytes):sha1Bytes([...utf8("blob "+bytes.length+"\0"),...bytes])
   };
   const env={SPEC:spec,t,report,phases:report.phases,build:report.phases.build,
     tail:report.phases.build.diagnostic_tail,
     set:x=>new Set(pyIter(x)),len:x=>x instanceof Set?x.size:typeof x==="string"||Array.isArray(x)?x.length:Object.keys(x).length,
     sorted:x=>[...pyIter(x)].sort(),str:String,isinstance:(x,kind)=>kind===String&&typeof x==="string"};
   let accepted=false,error=null;
   try{pyEvaluate(primary,env);accepted=true;}catch(e){error=String(e);}
   const row={label,expected_acceptance:expected,accepted,passed:accepted===expected,error,checks};
   cases.push(row);if(!row.passed)throw Error("Failure guard regression: "+JSON.stringify(row));
 }
 test("exact saved build phase within explicitly synthetic report envelope",null);
 const edits=[
  ["source commit",r=>r.source_commit="0".repeat(40)],
  ["base commit",r=>r.base="0".repeat(40)],
  ["passed status promotion",r=>r.status="passed"],
  ["schema",r=>r.schema=2],
  ["mode",r=>r.mode="all"],
  ["toolchain",r=>r.toolchain="unbound"],
  ["verifier",r=>r.verification_script_sha256="0".repeat(64)],
  ["source parser",r=>r.verification_support_sha256["lean_source.py"]="0".repeat(64)],
  ["allowed axioms",r=>r.allowed_axioms.push("sorryAx")],
  ["fresh build scope",r=>r.requested_build_modules.pop()],
  ["audit project",r=>r.requested_audit_projects=["unbound"]],
  ["extra official replay phase",r=>r.phases.kernel_replay={status:"passed"}],
  ["extra axiom phase",r=>r.phases.axioms={status:"passed"}],
  ["failed source rules",r=>r.phases.rules.status="failed"],
  ["source rule errors",r=>r.phases.rules.errors=["unbound"]],
  ["build passed",r=>r.phases.build.status="passed"],
  ["build exit",r=>r.phases.build.returncode=0],
  ["success-only selected-module field",r=>r.phases.build.selected_module_count=7],
  ["modified diagnostic tail",r=>r.phases.build.diagnostic_tail+="\n"],
  ["removed failure marker",r=>r.errors=[]],
  ["invented endpoint acceptance",r=>r.endpoint_audits={fake:{status:"passed"}}]
 ];
 for(const [label,mutate] of edits)test("reject "+label,mutate,false);
 const tail=fixtures.original_build_phase.build_phase.diagnostic_tail, prints={};
 for(const module of spec.selected_modules){
   for(const endpoint of fixtures.endpoints[module]){
     const escaped=("'"+endpoint+"'").replace(/[.*+?^$(){}|[\]\\]/g,"\\$&");
     const matches=[...tail.matchAll(new RegExp(escaped+" depends on axioms: \\[(.*?)\\]","gs"))];
     if(matches.length!==1)throw Error("Actual selected axiom print absent "+endpoint);
     const axioms=matches[0][1].split(",").map(x=>x.trim()).filter(Boolean);
     const t={AXIOMS:new Set(fixtures.allowed_axioms),require:(condition,message)=>{if(!condition)throw Error(message);}};
     pyEvaluate(axiomGuard,{t,axioms,endpoint,len:x=>x instanceof Set?x.size:x.length,set:x=>new Set(pyIter(x))});
     prints[endpoint]=axioms;
   }
 }
 if(Object.keys(prints).length!==6)throw Error("six original prints required");
 const bad=spec.failed_module+".actual_six_cell_and_next";
 const match=tail.match(new RegExp(("'"+bad+"'").replace(/[.*+?^$(){}|[\]\\]/g,"\\$&")+" depends on axioms: \\[(.*?)\\]","s"));
 if(!match||!match[1].includes("sorryAx"))throw Error("Failed Geometry not retained");
 let rejected=false;try{const t={AXIOMS:new Set(fixtures.allowed_axioms),require:(ok,msg)=>{if(!ok)throw Error(msg);}};
   pyEvaluate(axiomGuard,{t,axioms:["propext","sorryAx","Quot.sound"],endpoint:bad,
    len:x=>x instanceof Set?x.size:x.length,set:x=>new Set(pyIter(x))});
 }catch(e){rejected=true;}
 if(!rejected)throw Error("sorryAx accepted");
 cases.push({label:"exact failed Geometry axiom set rejected for pending selection",passed:true,accepted:false,expected_acceptance:false});
 return {schema:"serotine90-original190-source-guard-regression-v1",
   source_git_blob:gitBlob(source),method:"Exact source-extracted require expressions evaluated by a bounded JavaScript Python-expression interpreter. Actual canonical failed-build phase and all six printed axiom lists are retained. Surrounding report envelope is explicitly synthetic, derived from frozen verifier initialization; no raw report/artifact body or provider log was acquired.",
   cases,passed:cases.length,failed:0,selected_compile_axiom_prints:prints,
   geometry_failed_print:match[1],full_python_execution:false,native_execution:false};
}
