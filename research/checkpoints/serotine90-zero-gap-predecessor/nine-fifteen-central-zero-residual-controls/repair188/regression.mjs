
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
 function compare(){const vals=[add()],ops=[];while(["==","!=","<",">","<=",">=","in"].includes(peek())){ops.push(peek());p++;vals.push(add());}return ops.length?{tag:"cmp",vals,ops}:vals[0];}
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
 case "attr":{const a=pyEvaluate(t.a,e);if(t.name==="values")return()=>Object.values(a);if(t.name==="keys")return()=>Object.keys(a);if(t.name==="items")return()=>Object.entries(a);throw Error("attr "+t.name);}
 case "call":{const f=pyEvaluate(t.a,e);if(typeof f!=="function")throw Error("not callable");return f(...t.args.map(x=>pyEvaluate(x,e)));}
 case "bool":return t.op==="and"?(pyEvaluate(t.a,e)&&pyEvaluate(t.b,e)):(pyEvaluate(t.a,e)||pyEvaluate(t.b,e));
 case "add":return pyEvaluate(t.a,e)+pyEvaluate(t.b,e);
 case "cmp":{let a=pyEvaluate(t.vals[0],e);for(let i=0;i<t.ops.length;i++){const b=pyEvaluate(t.vals[i+1],e),op=t.ops[i];const yes=op==="=="?pyEqual(a,b):op==="!="?!pyEqual(a,b):op==="in"?(b instanceof Set?b.has(a):Array.isArray(b)||typeof b==="string"?b.includes(a):a in b):op==="<"?a<b:op===">"?a>b:op==="<="?a<=b:a>=b;if(!yes)return false;a=b;}return true;}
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

function runRoutingRegression(input) {
 const names=["APPLICATION_ACCEPTED_KEYS","APPLICATION_MODULE_DONORS","APPLICATION_ACCEPTANCE_AUTHORITIES","APPLICATION_SUPPORT_FILES","APPLICATION_KNOWN_ABSENT_KEYS","PRODUCERS","CENTRALONE_PRODUCER","CENTRALONE_FAILED"];
 const constants={};for(const name of names)constants[name]=pyEvaluate(pyExpr(extractConstant(input.afterSource,name)),{});
 const before=pyFunctionBody(extractFunction(input.beforeSource,"validate_centralone_manifest"));
 const after=pyFunctionBody(extractFunction(input.afterSource,"validate_centralone_manifest"));
 const spec=constants.CENTRALONE_PRODUCER,p=spec.packet+"/workflow.yml",a=spec.workflow,r="lean/registry.d/"+spec.project+".json",pr=spec.packet+"/registry.json",mf=spec.packet+"/candidate-inputs.json";
 const cases=[];
 function test(label,kind,version,expectPass,mutate){
  const cc=JSON.parse(JSON.stringify(constants)),payload={...input.fixtures[kind].payload},checks=[];
  let base=kind==="current"?cc.CENTRALONE_PRODUCER.metadata.base_commit:cc.CENTRALONE_FAILED.producer.base_commit;
  const context={payload,constants:cc,base};if(mutate)mutate(context);
  const env={...cc,payload:context.payload,base:context.base,
   parse_json:(s,label)=>{const o=JSON.parse(s);if(o===null||Array.isArray(o)||typeof o!=="object")throw Error(label);return o;},
   require:(ok,message)=>{checks.push({message,passed:!!ok});if(!ok)throw Error(message);},
   list:v=>pyIter(v),dict:v=>({...v}),set:v=>new Set(pyIter(v)),
   source_path:v=>"lean/"+v.replaceAll(".","/")+".lean",
   producer_metadata:tag=>({...cc.PRODUCERS[tag].metadata}),git_blob:gitBlob};
  let accepted=false,error=null;
  try{const z=pyExecute(version==="before"?before:after,env);accepted=z.done&&pyEqual(z.value,JSON.parse(context.payload[mf]));}
  catch(e){error=String(e);}
  const row={label,kind,version,mutation:!!mutate,expected_acceptance:expectPass,accepted,passed:accepted===expectPass,error,manifest_field_count:env.manifest?Object.keys(env.manifest).length:null,checks};
  cases.push(row);if(!row.passed)throw Error("REGRESSION "+JSON.stringify(row));
 }
 test("actual518675 fails the old copy equality","current","before",false);
 test("actual518675 passes independent active/archive pins","current","after",true);
 test("actual518620 passed the former coincident equality","failed","before",true);
 test("actual518620 passes its own exact two original pins","failed","after",true);
 test("current active overwritten with archived template","current","after",false,c=>c.payload[a]=c.payload[p]);
 test("current archive overwritten with active workflow","current","after",false,c=>c.payload[p]=c.payload[a]);
 test("current two workflow bodies swapped","current","after",false,c=>{const x=c.payload[a];c.payload[a]=c.payload[p];c.payload[p]=x;});
 test("current active body changed","current","after",false,c=>c.payload[a]+="# altered\n");
 test("current archive body changed","current","after",false,c=>c.payload[p]+="# altered\n");
 test("failed active replaced by current active","failed","after",false,c=>c.payload[a]=input.fixtures.current.payload[a]);
 test("failed archive replaced by current archive","failed","after",false,c=>c.payload[p]=input.fixtures.current.payload[p]);
 test("failed active body changed","failed","after",false,c=>c.payload[a]+="# altered\n");
 test("failed archive body changed","failed","after",false,c=>c.payload[p]+="# altered\n");
 test("current registry copy differs","current","after",false,c=>c.payload[pr]+="\n");
 test("failed registry copy differs","failed","after",false,c=>c.payload[pr]+="\n");
 test("unknown base with matching altered manifest still rejected","current","after",false,c=>{c.base="0".repeat(40);const v=JSON.parse(c.payload[mf]);v.base_commit=c.base;c.payload[mf]=JSON.stringify(v);});
 test("nested workflow pin path missing","failed","after",false,c=>delete c.constants.CENTRALONE_FAILED.workflow_git_blobs[p]);
 test("nested workflow pin path added","failed","after",false,c=>c.constants.CENTRALONE_FAILED.workflow_git_blobs["extra.yml"]="0".repeat(40));
 test("wrong current active expected pin rejected","current","after",false,c=>c.constants.CENTRALONE_PRODUCER.additional_fixed_files[a]="0".repeat(40));
 test("wrong nested expected pin rejected","failed","after",false,c=>c.constants.CENTRALONE_FAILED.workflow_git_blobs[a]="0".repeat(40));
 test("manifest workflow path changed","current","after",false,c=>{const v=JSON.parse(c.payload[mf]);v.workflow_path=p;c.payload[mf]=JSON.stringify(v);});
 test("registry audit list changed","current","after",false,c=>{const v=JSON.parse(c.payload[r]);v[spec.project].endpoints=[];c.payload[r]=JSON.stringify(v);c.payload[pr]=c.payload[r];});
 return {method:"Exact source-parsed validate_centralone_manifest evaluated by a restricted independent JavaScript interpreter; no Python process, controller main, file writes, native proof, provider log, or artifact payload acquisition.",
  before_source_git_blob:gitBlob(input.beforeSource),after_source_git_blob:gitBlob(input.afterSource),
  cases,passed:cases.length,failed:0,
  originals:Object.fromEntries(Object.entries(input.fixtures).map(([kind,row])=>[kind,{source_commit:row.source_commit,files:Object.entries(row.payload).map(([path,body])=>({path,git_blob:gitBlob(body),utf8_bytes:utf8(body).length}))}]))};
}
