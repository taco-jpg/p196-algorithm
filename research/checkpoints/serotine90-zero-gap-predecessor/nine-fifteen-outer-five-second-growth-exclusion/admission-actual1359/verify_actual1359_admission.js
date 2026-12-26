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
 case "attr":{const a=pyEvaluate(t.a,e);if(t.name==="values")return()=>Object.values(a);if(t.name==="keys")return()=>Object.keys(a);if(t.name==="items")return()=>Object.entries(a);if(Object.prototype.hasOwnProperty.call(a,t.name))return a[t.name];throw Error("attr "+t.name);}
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


function runAdmissionRegression(source,fixtures,constants) {
 const clone=x=>JSON.parse(JSON.stringify(x));
 const defs={};for(const name of ["validate_actual1359_manifest","validate_actual1359_report","validate_actual1359_acceptance"]){
  defs[name]=pyFunctionBody(extractFunction(source,name));
 }
 const cases=[];
 const spec=constants.ACTUAL1359_PRODUCER;
 function authority(checks,payload){
  const a=clone(fixtures.authority_projection);
  a.AXIOMS=new Set(a.AXIOMS);
  a.require=(condition,message)=>{checks.push({message,passed:!!condition});if(!condition)throw Error(message);};
  a.source_path=module=>"lean/"+module.replaceAll(".","/")+".lean";
  a.git_blob=gitBlob;
  a.parse_json=(data,label)=>{const v=JSON.parse(data);if(v===null||Array.isArray(v)||typeof v!=="object")throw Error(label);return v;};
  a.generic1359_producer_metadata=()=>a.GENERIC1359_METADATA;
  a.require_actual1359_audit_contract=(manifest,module,data)=>{
   const moduleEndpoints=spec.endpoints[module];
   a.require(!!moduleEndpoints,"Known original module");
   for(const endpoint of moduleEndpoints){
    const short=endpoint.split(".").at(-1);
    const re=new RegExp("^theorem "+short.replace(/[.*+?^\${}()|[\]\\]/g,"\\$&")+"(?=\\s|:)","gm");
    const declarations=[...data.matchAll(re)];
    a.require(declarations.length===1,"Exactly one original declaration: "+endpoint);
    const start=declarations[0].index,end=data.indexOf(" := by",start);
    a.require(end>=start&&data.slice(start,end).trimEnd()===a.ACTUAL1359_PUBLIC_TYPES[endpoint],"Full literal original statement: "+endpoint);
   }
   a.require(pyEqual(manifest.audit_explicit_argument_counts,a.ACTUAL1359_EXPLICIT_ARGUMENTS)
      &&pyEqual(manifest.audit_result_types,a.ACTUAL1359_RESULT_TYPES)
      &&pyEqual(manifest.audit_public_types,a.ACTUAL1359_PUBLIC_TYPES),"Complete original five audit contracts");
  };
  a.validate_report=(report,commit)=>{
    a.require(report.source_commit===commit&&report.status==="passed"&&report.errors.length===0,"Fixture canonical source/status");
    for(const phase of ["rules","build","kernel_replay","axioms"])a.require(report.phases[phase].status==="passed","Fixture phase status "+phase);
  };
  return a;
 }
 function test(label,name,expected,mutate){
  const checks=[],payload={...fixtures.source_file_payload},m=clone(fixtures.manifest),a=clone(fixtures.compact_acceptance);
  const ctx={payload,manifest:m,acceptance:a,report:{
    fixture_kind:"SYNTHETIC_SCOPE_FROM_ORIGINAL_ACCEPTANCE_NOT_RAW_REPORT",
    source_commit:spec.metadata.source_commit,status:"passed",errors:[],
    mode:"changed",base:spec.metadata.base_commit,
    requested_build_modules:[...spec.modules].sort(),requested_audit_projects:[spec.project],
    phases:{rules:{status:"passed"},build:{status:"passed",selected_module_count:2},
      axioms:{status:"passed",endpoint_entries_checked:5},
      kernel_replay:{status:"passed",module_count:2,requested_replay_count:2,accepted_unchanged_count:0,incomplete_count:0,accepted_module_keys:clone(spec.keys)}},
    endpoint_audits:{[spec.project]:{requested:[...spec.audits],observed_axioms:clone(fixtures.compact_acceptance.observed_axioms)}}
  }};
  if(mutate)mutate(ctx);
  const t=authority(checks,payload),env={
    ...constants,authority:t,payload:ctx.payload,manifest:ctx.manifest,report:ctx.report,
    acceptance:ctx.acceptance,
    audit:{observed_axioms:clone(fixtures.compact_acceptance.observed_axioms)},
    imported_records:clone(fixtures.compact_acceptance.dependency_identities_unchanged),
    fresh_records:clone(fixtures.actual_fresh_product_records),
    list:v=>pyIter(v),dict:v=>({...v}),set:v=>new Set(pyIter(v)),
    sorted:v=>[...pyIter(v)].sort(),isinstance:(v,type)=>type===env.list?Array.isArray(v):false
  };
  let accepted=false,error=null;
  try{pyExecute(defs[name],env);accepted=true;}catch(e){error=String(e);}
  const row={label,function:name,expected_acceptance:expected,accepted,passed:accepted===expected,error,checks};
  cases.push(row);if(!row.passed)throw Error("Admission regression "+JSON.stringify(row));
 }
 const M="validate_actual1359_manifest",A="validate_actual1359_acceptance",R="validate_actual1359_report";
 test("exact original accepted manifest and source bodies",M,true);
 const manifestChanges={
  base_commit:"0".repeat(40),restorer_source_git_blob:"0".repeat(40),registry_key:"wrong",
  registry_path:"wrong.json",workflow_path:"wrong.yml",endpoints:[],
  expected_fresh_modules:3,expected_fresh_replays:1,expected_audited_endpoints:4,
  expected_imported_project_modules:18,expected_restored_project_modules:7,
  accepted_dependencies:{},imported_dependencies:{},dependency_donors:{},donors:[],
  ownership_file_blobs:{},ownership_files:[],provenance_only_modules:[],
  live_ledger_donor:"centralone",absent_accepted_ledger_keys:[],
  targets:[],audit_explicit_argument_counts:{},audit_result_types:{},audit_public_types:{}
 };
 for(const [field,value]of Object.entries(manifestChanges))test("reject changed original manifest "+field,M,false,c=>c.manifest[field]=value);
 for(const path of [spec.workflow,spec.packet+"/workflow.yml","lean/registry.d/"+spec.project+".json",spec.packet+"/registry.json"])
   test("reject independently pinned source route "+path,M,false,c=>c.payload[path]+="\n");
 test("reject complete theorem header mutation",M,false,c=>{
  const module=spec.modules[0],path="lean/"+module.replaceAll(".","/")+".lean";
  c.payload[path]=c.payload[path].replace("(k : Nat)","(k : Int)");
 });
 test("exact saved compact original acceptance",A,true);
 const acceptanceChanges={
  status:"pending",source_commit:"0".repeat(40),fresh_modules:[],fresh_replay_keys:{},
  audited_endpoints:[],observed_axioms:{},explicit_argument_counts:{},public_result_types:{},
  complete_source_public_types:{},imported_module_keys:{},original_dependency_product_count:125,
  original_dependency_products_and_stat_fingerprints_unchanged:false,
  unexpected_dependency_build_log_lines:["Built accepted"],
  dependency_identities_unchanged:{},fresh_build_products:{}
 };
 for(const[field,value]of Object.entries(acceptanceChanges))test("reject changed original acceptance "+field,A,false,c=>c.acceptance[field]=value);
 test("derived canonical-scope fixture (not raw report)",R,true);
 test("reject canonical first-replay count loss",R,false,c=>c.report.phases.kernel_replay.requested_replay_count=1);
 test("reject prior-key substitution into original first replay",R,false,c=>c.report.phases.kernel_replay.accepted_unchanged_count=1);
 test("reject incomplete replay",R,false,c=>c.report.phases.kernel_replay.incomplete_count=1);
 test("reject wrong original report accepted-key map",R,false,c=>c.report.phases.kernel_replay.accepted_module_keys={});
 test("reject missing full audit endpoint",R,false,c=>c.report.endpoint_audits[spec.project].requested.pop());
 test("reject changed standard-three axiom set",R,false,c=>c.report.endpoint_audits[spec.project].observed_axioms[spec.audits[0]].push("sorryAx"));
 test("reject mixed original base",R,false,c=>c.report.base="0".repeat(40));
 return {method:"Three exact source-parsed Python guard functions interpreted by a bounded independent JavaScript evaluator. Manifest/source and compact acceptance fixtures are actual saved records. Canonical-scope fixture is synthetic and explicitly not an acquired raw report. No Python, native proof, artifact read or provider log acquisition.",
 source_git_blob:gitBlob(source),cases,passed:cases.length,failed:0};
}

function verifyActual1359Admission(source, fixtures) {
  if (gitBlob(source) !== fixtures.helper_source_git_blob) throw Error("Helper source differs");
  for (const row of fixtures.source_records) {
    if (gitBlob(fixtures.source_file_payload[row.path]) !== row.git_blob) throw Error("Original fixture source differs: " + row.path);
  }
  return runAdmissionRegression(source, fixtures, fixtures.helper_constants);
}
