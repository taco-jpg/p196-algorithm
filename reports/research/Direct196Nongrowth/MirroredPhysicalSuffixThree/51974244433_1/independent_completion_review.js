
function utf8(s){let n=0;for(const c of s){const v=c.codePointAt(0);n+=v<128?1:v<2048?2:v<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const v=c.codePointAt(0);if(v<128)a[i++]=v;else if(v<2048){a[i++]=192|(v>>6);a[i++]=128|(v&63);}else if(v<65536){a[i++]=224|(v>>12);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}else{a[i++]=240|(v>>18);a[i++]=128|((v>>12)&63);a[i++]=128|((v>>6)&63);a[i++]=128|(v&63);}}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function pinText(s){const b=utf8(s);return{bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)}}


function withoutComments(s) {
 let out="",depth=0,i=0;
 while(i<s.length){if(s.slice(i,i+2)==="/-"){depth++;i+=2;}else if(depth&&s.slice(i,i+2)==="-/"){depth--;i+=2;}else if(depth){out+=s[i]==="\n"?"\n":" ";i++;}else if(s.slice(i,i+2)==="--"){let e=s.indexOf("\n",i);i=e<0?s.length:e;}else out+=s[i++];}
 if(depth)throw Error("Unclosed block comment");return out;
}
function declarations(source){
 const clean=withoutComments(source),matches=[...clean.matchAll(/^(?:(private)\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z_0-9']*)\b/gm)],out={};
 for(let i=0;i<matches.length;i++){const m=matches[i];let body=clean.slice(m.index+m[0].length,i+1<matches.length?matches[i+1].index:clean.length);const stop=/^#print axioms |^end /m.exec(body);if(stop)body=body.slice(0,stop.index);let header,proof;
 if(m[2]==="def"){const at=body.indexOf(":=");if(at<0)throw Error("Missing definition");header=body.slice(0,at);proof=body.slice(at+2);}
 else{const at=/\s:=\s*by\b/.exec(body);if(!at)throw Error("Missing theorem proof "+m[3]);header=body.slice(0,at.index);proof="by"+body.slice(at.index+at[0].length);}
 out[m[3]]={private:!!m[1],kind:m[2],header:header.trim(),body:proof.trim(),raw:(m[0]+body.trimEnd())};}
 return out;
}
function rawDeclaration(source,name){
 const ms=[...source.matchAll(/^(?:private\s+)?(?:def|theorem)\s+([A-Za-z_][A-Za-z_0-9']*)\b/gm)],i=ms.findIndex(m=>m[1]===name);if(i<0)throw Error("Missing declaration "+name);
 let raw=source.slice(ms[i].index,i+1<ms.length?ms[i+1].index:source.length);const stop=/^#print axioms |^end /m.exec(raw);if(stop)raw=raw.slice(0,stop.index);return raw.trimEnd();
}
function splitHeader(header){
 const binders=[];let i=0;
 while(i<header.length){while(/\s/.test(header[i]||"")&&i<header.length)i++;if(header[i]===":")return{binders,goal:header.slice(i+1).trim()};
 if(header[i]!=="(")throw Error("Explicit binder expected "+header.slice(i,i+70));let start=++i,depth=1;while(i<header.length&&depth){depth+=(header[i]==="(")-(header[i]===")");i++;}if(depth)throw Error("Unclosed binder");const group=header.slice(start,i-1),colon=group.indexOf(":");if(colon<0)throw Error("Binder colon");for(const name of group.slice(0,colon).trim().split(/\s+/))binders.push([name,group.slice(colon+1).trim()]);}
 throw Error("Missing result colon");
}
const PRECEDENCE={"→":10,"∨":20,"∧":25,"=":40,"≠":40,"≤":40,"≥":40,"<":40,">":40,"+":60,"-":60,"*":70,"/":70,"%":70};
const RIGHT_ASSOC=new Set(["→","∨","∧"]);
function lexExpression(source){
 source=source.replace(/(\blet\s+[A-Za-z_]\w*\s*:=[^\n]*)(\n|$)/g,"$1;$2");
 const re=/\s+|[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+|:=|[(){}\[\],;:→∀∃∧∨¬=≠≤≥<>+*/%\-]/g,t=[];let pos=0,m;
 while((m=re.exec(source))){if(m.index!==pos)throw Error("Unsupported expression syntax "+JSON.stringify(source.slice(pos,m.index)));pos=re.lastIndex;if(!/^\s+$/.test(m[0]))t.push(m[0]);}
 if(pos!==source.length)throw Error("Unparsed expression suffix "+source.slice(pos));return t;
}
class ExprParser{
 constructor(s){this.tokens=lexExpression(s);this.i=0;}
 peek(){return this.tokens[this.i]??null;}
 take(expected){const t=this.peek();if(expected!==undefined&&t!==expected)throw Error("Expected "+expected+" got "+t+" near "+this.tokens.slice(Math.max(0,this.i-5),this.i+10));this.i++;return t;}
 atomStart(){const t=this.peek();return t==="("||(t!==null&&/^(?:[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+)$/.test(t)&&t!=="let"&&t!=="in");}
 parse(minimum=0){let t=this.take(),left;
 if(t==="("){left=this.parse();this.take(")");}
 else if(t==="∀"||t==="∃"){const names=[];while(this.peek()!==","){const n=this.take();if(!n||!/^[A-Za-z_]\w*$/.test(n))throw Error("Untyped quantifier expected");names.push(n);}this.take(",");left=this.parse();for(const n of names.reverse())left=[t,n,left];}
 else if(t==="let"){const n=this.take();this.take(":=");const v=this.parse();this.take(";");left=["let",n,v,this.parse()];}
 else if(t==="¬")left=["not",this.parse(31)];
 else if(t!==null&&/^(?:[A-Za-z_][A-Za-z_0-9'.]*|[0-9]+)$/.test(t))left=["id",t];
 else throw Error("Expression atom expected "+t);
 while(this.peek()!==null){if(this.atomStart()&&90>=minimum){left=["app",left,this.parse(91)];continue;}const op=this.peek(),prec=PRECEDENCE[op]??-1;if(prec<minimum)break;this.take();left=[op,left,this.parse(RIGHT_ASSOC.has(op)?prec:prec+1)];}
 return left;}
 whole(){const e=this.parse();if(this.i!==this.tokens.length)throw Error("Trailing tokens "+this.tokens.slice(this.i));return e;}
}
function parseExpr(s){return new ExprParser(s).whole();}
function flattenApplication(e){const a=[];while(e[0]==="app"){a.push(e[2]);e=e[1];}return[e,a.reverse()];}
function normalize(e,defs,env={},depth=0,counter={n:0}){
 if(depth>1500)throw Error("Unexpected recursive expansion");
 if(e[0]==="id")return Object.hasOwn(env,e[1])?env[e[1]]:e;
 if(e[0]==="let"){const next={...env,[e[1]]:normalize(e[2],defs,env,depth+1,counter)};return normalize(e[3],defs,next,depth+1,counter);}
 if(e[0]==="∀"||e[0]==="∃"){const unique="$q"+counter.n++;return[e[0],unique,normalize(e[2],defs,{...env,[e[1]]:["id",unique]},depth+1,counter)];}
 if(e[0]==="app"){let[head,args]=flattenApplication(e);args=args.map(a=>normalize(a,defs,env,depth+1,counter));if(head[0]==="id"&&Object.hasOwn(defs,head[1])){const[names,body]=defs[head[1]];if(args.length>=names.length){const local=Object.fromEntries(names.map((n,i)=>[n,args[i]]));let out=normalize(body,defs,local,depth+1,counter);for(const a of args.slice(names.length))out=["app",out,a];return out;}}
 let out=normalize(head,defs,env,depth+1,counter);for(const a of args)out=["app",out,a];return out;}
 return[e[0],...e.slice(1).map(x=>normalize(x,defs,env,depth+1,counter))];
}
function alpha(e,bound=[]){if(e[0]==="id"){const i=[...bound].reverse().indexOf(e[1]);return i<0?e:["bound",i];}if(e[0]==="∀"||e[0]==="∃")return[e[0],alpha(e[2],[...bound,e[1]])];return[e[0],...e.slice(1).map(x=>alpha(x,bound))];}
function normal(s,defs={}){return alpha(normalize(parseExpr(s),defs));}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function definitionMap(entries){const out={};for(const {source,namespace}of entries){for(const[name,d]of Object.entries(declarations(source))){if(d.kind!=="def")continue;const bind=splitHeader(d.header).binders.map(x=>x[0]);const v=[bind,parseExpr(d.body)];out[name]=v;if(namespace){out[namespace+"."+name]=v;out[namespace.split(".").pop()+"."+name]=v;}}}return out;}
function publicParts(source){const d=declarations(source),out={};for(const[n,v]of Object.entries(d))if(v.kind==="theorem"&&!v.private){const raw=rawDeclaration(source,n),m=new RegExp("^theorem "+n+"\\n").exec(raw);if(!m)throw Error("Public format");const at=raw.indexOf(" := by\n",m[0].length),header=raw.slice(m[0].length,at);let depth=0,colon=-1;for(let i=0;i<header.length;i++){depth+=(header[i]==="(")-(header[i]===")");if(header[i]===":"&&depth===0){colon=i;break;}}if(colon<0)throw Error("Public colon");out[n]={name:n,header,arguments:header.slice(0,colon).trimEnd(),goal:header.slice(colon+2),proof:raw.slice(at+" := by\n".length),...splitHeader(header)};}return out;}
function auditParts(example){const s=example.replace(/^example\n/,""),at=s.indexOf(" := by\n");if(at<0)throw Error("Audit proof");const header=s.slice(0,at),x=splitHeader(header);return{header,...x,proof:s.slice(at+" := by\n".length)};}
function wrappedConjunction(goal){const s=goal.trim();let depth=0,end=-1;if(s[0]!=="(")throw Error("Expected wrapped conjunction");for(let i=0;i<s.length;i++){depth+=(s[i]==="(")-(s[i]===")");if(depth===0){end=i;break;}}const tail=s.slice(end+1).trim();if(!tail.startsWith("∧ (")||!tail.endsWith(")"))throw Error("Expected second conjunct");return[s.slice(1,end).trim(),tail.slice(3,-1).trim()];}
function splitOp(e,op){return e[0]===op?[e[1],...splitOp(e[2],op)]:[e];}


function decodeUtf8Exact(a) {
  let out="",buffer=[];
  for(let i=0;i<a.length;){
    const c=a[i++];let v,n,min;
    if(c<128){v=c;n=0;min=0;}
    else if(c>=194&&c<=223){v=c&31;n=1;min=128;}
    else if(c>=224&&c<=239){v=c&15;n=2;min=2048;}
    else if(c>=240&&c<=244){v=c&7;n=3;min=65536;}
    else throw Error("Invalid UTF-8 leading byte");
    for(let j=0;j<n;j++){if(i>=a.length||(a[i]&192)!==128)throw Error("Invalid UTF-8 continuation");v=(v<<6)|(a[i++]&63);}
    if(v<min||v>1114111||(v>=55296&&v<=57343))throw Error("Invalid UTF-8 scalar");
    buffer.push(String.fromCodePoint(v));if(buffer.length===8192){out+=buffer.join("");buffer=[];}
  }
  return out+buffer.join("");
}
function decodeSuffixOriginal(log,exporter) {
  const checks=[];
  const check=(condition,name)=>{checks.push({name,pass:!!condition});if(!condition)throw Error("Decoder check failed: "+name);};
  const prefix="P196_R91_MIRRORED_PHYSICAL_FOUR_BYTES_V1";
  const allow=[...exporter.matchAll(/^\s+\("([^"]+)",\s*(\d+)\),\s*$/gm)].map(m=>({path:m[1],limit:Number(m[2])}));
  check(allow.length===65&&new Set(allow.map(x=>x.path)).size===65,"literal 65-path exporter allowlist");
  const files={},statuses=[],pins={},textFiles={};
  let header=null,footer=null,current=null,frameCount=0,consoleBytes=0,totalBytes=0;
  for(const full of log.split("\n")){
    const at=full.indexOf(prefix+" ");if(at<0)continue;
    check(at===0||/^\uFEFF?\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z\s+$/.test(full.slice(0,at)),"framing prefix occurs only at timestamped line start "+frameCount);
    const line=full.slice(at).replace(/\r$/,""),body=line.slice(prefix.length+1),space=body.indexOf(" ");
    const kind=body.slice(0,space),v=JSON.parse(body.slice(space+1));
    check(!footer,"no frame after terminal footer "+frameCount);frameCount++;
    if(kind==="BEGIN"){
      check(!header&&!current&&statuses.length===0,"single initial header");
      check(v.schema==="p196-mirrored-inlet-console-byte-custody-v1"&&v.allowlist_count===65&&v.chunk_bytes===32768,"exact header schema/count/chunk");
      check(v.native_processes===0&&v.network_calls===0&&v.file_writes===0&&v.acceptance_claimed===false,"exporter has no execution or acceptance effects");
      check(v.old_foundation_bodies_exported===false&&v.old_accepted_source_object_bodies_exported===false,"export excludes original dependency bodies");
      header=v;
    }else if(kind==="FILE_BEGIN"){
      check(!!header&&!current,"ordered file begin "+v.path);
      check(v.path===allow[statuses.length]?.path&&!files[v.path],"literal next allowlist path "+v.path);
      check(v.status==="EXACT"&&v.encoding==="base64"&&v.chunk_bytes===32768&&Number.isInteger(v.bytes)&&v.bytes>=0&&v.bytes<=allow[statuses.length].limit,"bounded exact file descriptor "+v.path);
      check(v.chunks===Math.ceil(v.bytes/32768)&&/^[0-9a-f]{64}$/.test(v.sha256),"chunk count and hash shape "+v.path);
      current={begin:v,bytes:new Uint8Array(v.bytes),position:0,chunks:0};
    }else if(kind==="CHUNK"){
      check(!!current&&v.path===current.begin.path&&v.index===current.chunks&&v.chunks===current.begin.chunks,"contiguous original chunk identity "+v.path+"/"+v.index);
      check(typeof v.data_base64==="string"&&/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(v.data_base64),"canonical base64 syntax "+v.path+"/"+v.index);
      const b=b64decode(v.data_base64);
      check(b.length===v.bytes&&b.length===Math.min(32768,current.begin.bytes-current.position),"original chunk byte count "+v.path+"/"+v.index);
      check(sha256(b)===v.sha256,"original chunk SHA256 "+v.path+"/"+v.index);
      current.bytes.set(b,current.position);current.position+=b.length;current.chunks++;
    }else if(kind==="FILE_END"){
      check(!!current&&v.path===current.begin.path,"matching file end "+v.path);
      check(v.bytes===current.begin.bytes&&v.sha256===current.begin.sha256&&v.chunks===current.begin.chunks&&v.status==="EXACT","matching complete descriptor "+v.path);
      check(current.position===v.bytes&&current.chunks===v.chunks,"all original file bytes and chunks present "+v.path);
      const p={bytes:current.bytes.length,sha256:sha256(current.bytes),git_blob:gitBlob(current.bytes)};
      check(p.sha256===v.sha256,"complete original file SHA256 "+v.path);
      pins[v.path]=p;files[v.path]=true;totalBytes+=p.bytes;
      if(!v.path.endsWith(".olean")){
        const t=decodeUtf8Exact(current.bytes);check(sha256(utf8(t))===p.sha256,"lossless original UTF-8 "+v.path);textFiles[v.path]=t;
      }
      statuses.push({path:v.path,status:"EXACT",bytes:p.bytes,sha256:p.sha256});current=null;
    }else if(kind==="FILE_STATUS"){
      check(!!header&&!current&&v.path===allow[statuses.length]?.path,"ordered absent status "+v.path);
      check(v.status==="ABSENT"&&v.path.endsWith(".trace"),"only genuinely absent optional traces "+v.path);
      statuses.push(v);
    }else if(kind==="END"){
      check(!!header&&!current&&statuses.length===65,"single complete terminal footer");
      check(canon(v.members)===canon(statuses),"entire footer member inventory");
      check(sha256(utf8(canon(v.members)))===v.members_sha256,"canonical footer inventory digest");
      check(v.exported_raw_bytes===totalBytes&&totalBytes<=header.max_total_raw_bytes,"complete exported raw byte total");
      check(v.console_bytes_before_footer===consoleBytes&&consoleBytes+utf8(line+"\n").length<=header.max_console_bytes,"exact framed console byte budget");
      check(v.status==="ALLOWLIST_EXPORT_FINISHED_NO_ACCEPTANCE_CLAIM"&&v.native_processes===0&&v.network_calls===0&&v.file_writes===0,"complete footer has no acceptance or execution claim");
      check(v.complete_original_archive_remains_authoritative===true&&v.omitted_or_absent_files_are_not_claimed_as_exported===true,"absence and archive qualifications explicit");
      footer=v;
    }else throw Error("Unexpected frame "+kind);
    consoleBytes+=utf8(line+"\n").length;
  }
  check(!!footer&&!current,"complete saved Git log framing");
  check(Object.keys(pins).length===62&&Object.keys(textFiles).length===59,"exact 62 original members including three binary objects");
  check(statuses.filter(x=>x.status==="ABSENT").length===3,"three absent original traces");
  return {schema:"p196-independent-original-suffix3-log-decoding-v1",header,footer,statuses,pins,text_files:textFiles,frame_count:frameCount,raw_bytes:totalBytes,check_count:checks.length,checks,original_log:pinText(log),binary_verification:"All three original object byte streams were reconstructed and hashed from saved immutable Git log frames. No binary execution or provider acquisition."};
}


function reviewSuffixOriginalData(I,D,programPin) {
  const checks=[],findings=[];
  function ok(v,name){checks.push({name,pass:!!v});if(!v)throw Error("Original review failed: "+name);}
  function equal(a,b,name){ok(canon(a)===canon(b),name);}
  function pinEq(raw,p,name){const a=pinText(raw);for(const k of ["bytes","sha256","git_blob"])if(p[k]!==undefined)ok(a[k]===p[k],name+" "+k);return a;}
  const M=JSON.parse(I.controller_model),C=JSON.parse(M.prepared_control_raw),CM=JSON.parse(I.custody_manifest);
  const B=JSON.parse(I.root_binding),job=JSON.parse(I.original_job),run=JSON.parse(I.original_run),ledger=JSON.parse(I.original_ledger);
  const T=D.text_files,pre="r91-mirrored-physical-four-prepare/packet/",out="r91-mirrored-physical-four-run/";
  function textAt(path){ok(typeof T[path]==="string","original exported text exists "+path);return T[path];}
  function jsonAt(path){return JSON.parse(textAt(path));}
  function model(path){ok(typeof M.source_model[path]==="string","pinned model body exists "+path);return M.source_model[path];}
  const candidate="85449a52e891f9664f5fc2bce7fbe96926f0a59f",runId="51974244433",jobId=160695872530;
  const originalLog={bytes:7971504,sha256:"161199219c53ff0a0883f3d4565b75ec8d8564eb45556de7d505d5dec9cf3a26",git_blob:"8bf5c8580bfe3f3d6fbe9ceb98b6b62b751e0767"};
  equal(D.original_log,originalLog,"complete saved original Git log identity");
  pinEq(I.custody_manifest,{bytes:21462,sha256:"7d305dc2e876a25e68652597c1e8da0d101cd96f3707bf9df8f7274f80d9a4d5",git_blob:"cd186f2ff5d7f85196a9f987ce1e63d8703e3e13"},"frozen custody manifest");
  pinEq(I.root_binding,{bytes:91495,sha256:"492544ac1f0af4bb0a63e7e8f39b9db0b10d26c25cff204e9be0081ff0670f8c",git_blob:"1cca957bf73cec7d40e0e7d45b38ce189f3c934e"},"Root candidate binding");
  ok(CM.candidate===candidate&&String(CM.run)===runId&&CM.job===jobId&&CM.attempt===1&&CM.provider_conclusion==="success","custody original run/job/attempt/candidate identity");
  equal(CM.whole_original_log,originalLog,"custody full saved log pin");
  equal(CM.provider_acquisition,{log:1,archive:0,status:"LOG_SPENT_CLOSED"},"single closed provider acquisition ledger");
  ok(CM.frame_count===D.frame_count&&CM.allowlist_count===65&&CM.exported_raw_bytes===D.raw_bytes,"independent decoder agrees with complete original frame counts");
  ok(CM.decoder_checks===1135&&D.check_count===2202,"separate Root decoder and independent decoder check counts");
  ok(CM.files.length===62,"manifest has all62 genuine exact members");
  for(const f of CM.files){ok(!!D.pins[f.path],"manifest original path independently decoded "+f.path);equal(D.pins[f.path],{bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob},"manifest exact original byte identity "+f.path);}
  equal(CM.absent,Object.fromEntries(D.statuses.filter(x=>x.status==="ABSENT").map(x=>[x.path,x])),"complete optional trace absence inventory");
  const tree=I.custody_original_tree;
  ok(tree.sha==="52f9e5f5f1ca759cac97a815ac4e4a051a569509"&&tree.truncated===false,"actual canonical original subtree identity and completeness");
  const leaves=tree.tree.filter(x=>x.type==="blob"),dirs=tree.tree.filter(x=>x.type==="tree");
  ok(leaves.length===62&&dirs.length===19,"actual custody62 leaf and19 tree inventory");
  const lm=Object.fromEntries(leaves.map(x=>[x.path,x]));
  equal(Object.keys(lm).sort(),Object.keys(D.pins).sort(),"actual canonical tree has exactly all original files");
  for(const [path,p] of Object.entries(D.pins)){const e=lm[path];ok(e.mode==="100644"&&e.sha===p.git_blob&&e.size===p.bytes,"actual original tree SHA/size/mode "+path);}
  equal(I.candidate_commit.sha,candidate,"actual candidate commit");
  equal(I.candidate_commit.tree.sha,"df0bc6134b1adc1ecf40e6089a5c0a1bf811d4ce","actual candidate repository tree");
  equal(I.candidate_commit.parents.map(x=>x.sha),["ee4dfb234507c43ac1dc2dddc8716d7a3c4ac318","bba4d8bea56f72d184a8b4184eec34a1698c1e41"],"actual ordered acceptance/checkpoint parents");
  equal(B.candidate,candidate,"Root controller binding candidate");
  equal(B.scope,{new_module_count:3,new_endpoint_count:6,new_native_processes:9,old_module_count:4,old_native_processes:0,project_import_closure_count:7},"exact independently reviewed native scope");
  equal(B.independent_review,M.prior_independent_controller_review.pin,"Root binds full independent3197 controller report");
  ok(B.root_execution.checks===3197&&B.root_execution.findings===24&&B.root_execution.failure_count===0&&B.root_execution.actual_git333_binding===true,"actual Root reproduction and333-file binding");
  equal(B.prepared_control,M.prepared_control,"Root prepared control authority");
  equal(M.installed.installed_prepared_control.raw,M.prepared_control_raw,"whole installed original prepared control");
  equal(M.installed.installed_driver.raw,model("physical_four_gate.py"),"whole installed original driver");
  equal(M.installed.installed_workflow.raw,M.workflow.content,"whole installed original workflow");
  for(const [path,raw] of Object.entries(M.source_model))pinEq(raw,M.payload_pins[path],"reviewed exact controller/source file "+path);
  pinEq(M.prepared_control_raw,{bytes:52891,sha256:"2add61c9e836aa1480352cc4316b64b99e30d318533e92a166421fc440633cf4",git_blob:"55e6dc597b85ee9f66892e7c9bab4ccbbeacd097"},"expected original preparation control");
  equal(textAt(pre+"control.json"),M.prepared_control_raw,"actual original prepared control bytes equal installed reviewed model");
  const runControl=jsonAt(out+"control.json"),preflightControl=jsonAt("r91-mirrored-physical-four-preflight/control.json");
  equal(runControl,C,"actual run control JSON values");
  equal(preflightControl,C,"actual preflight control JSON values");
  const asciiJSON=JSON.stringify(C,null,2).replace(/[^\x00-\x7f]/g,ch=>"\\u"+ch.charCodeAt(0).toString(16).padStart(4,"0"))+"\n";
  equal(textAt(out+"control.json"),asciiJSON,"actual run control exact Python ASCII-escaped serialization");
  equal(textAt("r91-mirrored-physical-four-preflight/control.json"),asciiJSON,"actual preflight control exact Python ASCII-escaped serialization");
  ok(D.pins[out+"control.json"].bytes===53869&&D.pins[out+"control.json"].sha256==="fde980ac4c20bcb92408bbb1f43f59bce45107c4af9cecffb8a1e2325e41b8ab","original ASCII control raw pin");
  ok(Object.keys(C.files).length===136,"actual strict prepared packet has136 members plus control");
  equal(C.files,M.prepared_staged_files,"all136 actual prepared member identities");
  for(const [path,p] of Object.entries(C.files)){
    ok(path.length>0&&!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(x=>x==="."||x===".."||x===""),"safe original prepared member path "+path);
    ok(Number.isInteger(p.bytes)&&p.bytes>=0&&/^[0-9a-f]{64}$/.test(p.sha256),"exact original prepared member pin shape "+path);
  }
  for(const [path,raw] of Object.entries(T)){
    if(path.startsWith(pre)&&path!==pre+"control.json"){
      const rel=path.slice(pre.length);ok(!!C.files[rel],"exported prepared member belongs to frozen packet "+rel);pinEq(raw,C.files[rel],"actual prepared exported member "+rel);
    }
  }
  equal(textAt(pre+"provenance/input.json"),model("input.json"),"actual original input exact reviewed payload");
  const prep=jsonAt("r91-mirrored-physical-four-prepare/preparation.json");
  ok(prep.status==="EXACT_THREE_TARGETS_SIX_ENDPOINTS_PREPARED_NO_NATIVE"&&prep.source_commit===candidate&&prep.workflow_run===runId,"actual preparation success and provenance");
  equal(prep.modules,M.module_order,"actual preparation exact module order");
  ok(prep.control_sha256===M.prepared_control.sha256&&prep.payload_manifest_sha256===M.manifest.sha256,"actual preparation control and payload guards");
  ok(prep.copied_old_module_count===4&&prep.copied_old_file_count===9&&prep.native_processes===0&&prep.dependency_compilations===0&&prep.dependency_replays===0&&prep.provider_proof_archives_downloaded===0,"actual preparation copied four originals/nine files with zero old native");
  const pf=jsonAt("r91-mirrored-physical-four-preflight/result.json");
  ok(pf.status==="PREPARED_ONLY"&&pf.native_processes===0&&pf.accepted_modules.length===0,"original preflight is data-only and no acceptance");
  equal(pf.modules,M.module_order,"original preflight module order");
  equal(pf.endpoints,C.modules.flatMap(x=>x.endpoints),"original preflight six endpoints");
  const outcomes=jsonAt("r91-mirrored-physical-four-job-outcomes.json");
  ok(outcomes.source_commit===candidate&&outcomes.workflow_run===runId&&outcomes.workflow_attempt==="1"&&outcomes.branch===M.branch&&outcomes.repository==="taco-jpg/p196-algorithm","original workflow outcome identity");
  equal(outcomes.outcomes,{PREPARE_OUTCOME:"success",RUNTIME_OUTCOME:"success",NATIVE_OUTCOME:"success"},"all three original workflow phases successful");
  ok(outcomes.canonical_acceptance_claimed===false&&outcomes.publisher_executed===false&&outcomes.native_processes_launched_by_this_recorder===0,"workflow recorder has no acceptance/publication/native effect");
  ok(job.id===jobId&&String(job.run_id)===runId&&job.status==="completed"&&job.conclusion==="success","saved original job completed successfully");
  ok(job.steps.length===10&&job.steps.every(x=>x.status==="completed"&&x.conclusion==="success"),"all ten saved original job steps completed successfully");
  ok(String(run.id)===runId&&run.head_sha===candidate&&run.head_branch===M.branch&&run.run_attempt===1&&run.event==="push"&&run.status==="completed"&&run.conclusion==="success","saved original run exact successful push identity");
  ok(run.path===M.workflow_path,"saved run exact installed workflow");
  ok(ledger.log_attempts===1&&ledger.archive_attempts===0&&ledger.candidate===candidate&&String(ledger.run)===runId&&ledger.job===jobId&&ledger.attempt===1,"historical reservation ledger exact original acquisition identity");
  ok(ledger.log_status==="RESERVED_UNFETCHED"&&CM.provider_acquisition.status==="LOG_SPENT_CLOSED","historical reservation is distinguished from final closed custody manifest");
  const rt=jsonAt("r91-mirrored-physical-four-runtime-receipt.json");
  ok(rt.status==="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"&&rt.artifact_id===17786433755&&rt.workflow_run===51633588102,"actual unchanged runtime artifact identity");
  ok(rt.artifact_sha256==="5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8"&&rt.bundle_sha256==="0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80","actual unchanged runtime archive/bundle digests");
  ok(rt.manifest_sha256===C.runtime.manifest_sha256&&rt.export_receipt_sha256===C.runtime.export_receipt_sha256&&rt.destination==="/workspace/scratch/ffba608bf883/native_runtime","actual runtime manifest/receipt/destination");
  ok(rt.records_verified===5145&&rt.regular_files_verified===4672&&rt.source_workflow_catalogue_failure_preserved===true,"full original runtime inventory and historical catalogue failure retained");
  for(const key of ["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"])ok(rt[key]===0,"runtime restoration no proof credit "+key);
  ok(C.runtime.lean_sha256==="92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"&&C.runtime.checker_sha256==="4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"&&C.checker_commit==="e11f65c651edd58d68ba260015d2bfde5102cd7f","accepted compiler/checker exact authority");
  const oldSpec=JSON.parse(model("ACCEPTED_CONTEXTS.json")),prefixSpec=JSON.parse(model("ACCEPTED_PREFIX.json")),authority=JSON.parse(model("SOURCE_AUTHORITIES.json"));
  equal(C.dependencies,{...oldSpec.dependencies,...prefixSpec.dependencies},"actual old4 exact union of original old3 and Root-admitted prefix1");
  equal(Object.keys(C.dependencies),M.old_module_order,"actual old4 order");
  equal(C.runtime,oldSpec.runtime,"actual unchanged original dependency runtime");
  ok(C.toolchain===oldSpec.toolchain&&C.checker_commit===oldSpec.checker_commit&&C.dependency_compilations===0&&C.dependency_replays===0,"old dependency toolchain and zero proof work");
  const cv=jsonAt(pre+"provenance/ACCEPTED_CONTEXT_VALIDATION.json"),copy=jsonAt(pre+"provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json");
  equal(cv.semantic_old_modules,oldSpec.semantic_order,"actual old3 original semantic context");
  ok(cv.semantic_old_count===3&&cv.original_context_groups.length===2&&cv.validation_only_source_modules.length===0,"exact old3 QNine/Inlet context coverage");
  equal(copy.contexts,cv,"copy receipt retains whole original context validation");
  ok(copy.files.length===7,"exact seven base-old material files");
  for(const f of copy.files){
    const path="work/"+f.module.replaceAll(".","/")+f.suffix,cp=C.files[path],dp=C.dependencies[f.module];
    ok(!!cp&&!!dp,"original old material belongs to exact staged closure "+path);
    equal({bytes:f.bytes,sha256:f.sha256},cp,"old material actual copy pin "+path);
    const key={".lean":"source_sha256",".olean":"object_sha256",".trace":"trace_sha256"}[f.suffix];
    ok(dp[key]===f.sha256,"old material authoritative source/object/trace digest "+path);
    equal({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob},Object.fromEntries(["bytes","sha256","git_blob"].map(k=>[k,oldSpec.materials[f.module].material[f.suffix][k]])),"old material original Git receipt "+path);
  }
  const pv=jsonAt(pre+"provenance/PHYSICAL4_PREFIX_VALIDATION.json"),pc=jsonAt(pre+"provenance/PHYSICAL4_PREFIX_COPY_RECEIPT.json");
  equal(textAt(pre+"provenance/ACCEPTED_PREFIX.json"),model("ACCEPTED_PREFIX.json"),"exact actual accepted-prefix specification");
  const rootAdmission=JSON.parse(model("original-physical4-r2/ROOT_PREFIX1_ADMISSION.json"));
  pinEq(model("original-physical4-r2/ROOT_PREFIX1_ADMISSION.json"),prefixSpec.root_admission.pin??prefixSpec.root_admission,"actual Root prefix1 approval body");
  ok(pv.original_candidate==="884f6d51c1f106dbb0c8ba17a7096813020dd21c"&&pv.original_workflow_run==="51965751021"&&pv.original_workflow_job===160668996244&&pv.original_attempt===1,"original prefix1 run and candidate retained");
  ok(pv.original_module_count===4&&pv.original_full_endpoint_count===8&&pv.original_aggregate_status==="FAILED"&&pv.original_attempted_stages===4,"original mixed four-target/full8 context retained");
  ok(pv.semantic_prefix_count===1&&pv.full_endpoint_count===2&&pv.original_successful_stage_count===3&&pv.bindings.length===1,"only genuinely accepted original prefix restored");
  ok(rootAdmission.status==="ACCEPTED_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT"&&rootAdmission.module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredNext"&&rootAdmission.scope.accepted_new_modules===1&&rootAdmission.scope.accepted_full_endpoints===2&&rootAdmission.scope.old_native_stages===0,"genuine Root acceptance semantic prefix1 entry");
  equal(rootAdmission.source,pv.bindings[0].source,"Root accepted original prefix source identity");
  equal(rootAdmission.object,pv.bindings[0].object,"Root accepted original prefix object identity");
  equal(pv.root_admission,pinText(model("original-physical4-r2/ROOT_PREFIX1_ADMISSION.json")),"actual prefix validation uses genuine Root acceptance");
  equal(pc.root_admission,pv.root_admission,"actual prefix copy receipt same Root authority");
  ok(pc.semantic_old_module_count===1&&pc.copied_file_count===2&&pc.trace_file_count===0,"only original prefix source/object copied without invented trace");
  for(const [path,f] of Object.entries(pc.files)){
    equal({bytes:f.bytes,sha256:f.sha256},C.files[path],"prefix actual copy matches prepared packet "+path);
    const k=f.suffix===".lean"?"source":"object";equal({bytes:f.bytes,sha256:f.sha256,git_blob:f.git_blob},pv.bindings[0][k],"prefix copy matches original accepted "+k);
  }
  for(const [name,v] of [["base context",cv],["base copy",copy],["prefix context",pv],["prefix copy",pc]]){
    for(const k of ["native_processes","dependency_compilations","dependency_replays","provider_proof_archives_downloaded"])ok(v[k]===0,name+" no old proof or provider work "+k);
  }
  const sv=jsonAt(pre+"provenance/SOURCE_VALIDATION.json");
  ok(sv.module_count===3&&sv.full_endpoint_count===6&&sv.independent_review_record_count===3&&sv.modules.length===3,"actual source validation exact3/full6/review3");
  for(const k of ["native_processes","dependency_compilations","dependency_replays","provider_proof_archives_downloaded"])ok(sv[k]===0,"source authority validation data-only "+k);
  const aggregate=jsonAt(out+"result.json"),progress=jsonAt(out+"progress.json");
  ok(aggregate.status==="THREE_MODULES_SIX_ENDPOINTS_PASS"&&aggregate.source_commit===candidate&&aggregate.workflow_run===runId,"original aggregate genuine full success");
  ok(aggregate.native_processes===9&&aggregate.dependency_compilations===0&&aggregate.dependency_replays===0&&aggregate.accepted_modules.length===3,"exact9 new stages and0 old native");
  equal(aggregate.endpoints,C.modules.flatMap(x=>x.endpoints),"original aggregate complete six endpoints");
  equal(progress.accepted_modules,aggregate.accepted_modules,"original final progress preserves every complete module result");
  ok(progress.status==="ALL_MODULES_ACCEPTED"&&progress.next_module===null&&progress.native_processes===9,"original progress completed whole ordered tranche");
  const modules=[],endpoints=[],stages=[];


  const allowedAxioms=new Set(["propext","Classical.choice","Quot.sound"]);
  function parseAxioms(log,names,label){
    const re=/'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]/g,found=[...log.matchAll(re)];
    ok(found.length===names.length&&new Set(found.map(m=>m[1])).size===names.length,label+" exactly one axiom result per endpoint");
    equal(found.map(m=>m[1]),names,label+" exact endpoint order");
    ok(log.replace(re,"").trim()==="",label+" contains no warnings, errors or unrelated output");
    const parsed={};for(const m of found){const a=m[2].split(",").map(x=>x.trim()).filter(Boolean);ok(a.every(x=>allowedAxioms.has(x))&&new Set(a).size===a.length,label+" standard logical axioms "+m[1]);parsed[m[1]]=a;}return parsed;
  }
  const expectedArgCounts=[[15,32],[15,23],[23,33]],prior=[];
  const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean";
  const checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
  const absoluteOut="/home/runner/work/_temp/r91-mirrored-physical-four-run",work=absoluteOut+"/work";
  const available=new Set(M.old_module_order);
  for(let i=0;i<C.modules.length;i++){
    const row=C.modules[i],name=row.module,short=name.split(".").pop(),pathName=name.replaceAll(".","/");
    const mp=out+"modules/"+String(i).padStart(2,"0")+"-"+short+"/";
    const sourcePath=out+"work/"+pathName+".lean",objectPath=out+"work/"+pathName+".olean";
    const preparedSource=pre+"work/"+pathName+".lean",preparedAudit=pre+row.audit_path;
    const resultPath=mp+"result.json",result=jsonAt(resultPath),moduleControl=jsonAt(mp+"evidence/control.json");
    const reuseRaw=textAt(mp+"evidence/dependency-reuse.json"),reuse=JSON.parse(reuseRaw);
    equal(row,authority.modules[i].canonical_row,"whole current independently approved row "+name);
    ok(authority.modules[i].module===name&&sv.modules[i].module===name,"same ordered source authority and validation "+name);
    const source=model("sources/"+short+".lean.txt"),audit=model(row.audit_path);
    equal(textAt(preparedSource),source,"original prepared source whole bytes "+name);
    equal(textAt(sourcePath),source,"original compiled source whole bytes "+name);
    equal(textAt(preparedAudit),audit,"original prepared full audit whole bytes "+name);
    equal(textAt(mp+"ImportedAudit.lean"),audit,"original executed full audit whole bytes "+name);
    pinEq(source,{bytes:row.source_bytes,sha256:row.source_sha256},"actual source identity "+name);
    pinEq(audit,{bytes:row.audit_bytes,sha256:row.audit_sha256},"actual audit identity "+name);
    equal(pinText(source),authority.modules[i].source,"source authority whole pin "+name);
    equal(pinText(audit),authority.modules[i].audit,"audit authority whole pin "+name);
    equal(sv.modules[i].source,authority.modules[i].source,"actual source validation source pin "+name);
    equal(sv.modules[i].audit,authority.modules[i].audit,"actual source validation audit pin "+name);
    equal(sv.modules[i].packet,authority.modules[i].packet,"actual source validation immutable packet "+name);
    equal(sv.modules[i].review_blobs,row.source_origin.review_blobs,"actual source validation complete review list "+name);
    ok(sv.modules[i].full_endpoint_count===2,"actual source validation full2 "+name);
    for(const a of authority.modules[i].reviews){
      const raw=model(a.file),r=JSON.parse(raw);pinEq(raw,a.pin,"genuine independent source review "+name);
      const val=(o,p)=>p.reduce((x,k)=>x?.[k],o);
      equal(val(r,a.status_pointer),a.expected_status,"source review actual approved status "+name);
      for(const [k,v] of Object.entries(a.identity_fields??{}))equal(r[k],v,"independent reviewer identity "+name+" "+k);
      const rc=val(r,a.checks_pointer),rf=val(r,a.findings_pointer);
      ok(Array.isArray(rc)&&rc.length===a.declared_check_count&&Array.isArray(rf)&&rf.length===a.declared_finding_count,"source review recorded checks/findings "+name);
      const fmt=a.checks_format;ok(fmt.kind==="passing_check_name_strings"?rc.every(x=>typeof x==="string"&&x.length>0):rc.every(x=>x[fmt.field]===fmt.value),"all source review checks genuinely passing "+name);
      for(const p of a.source_pin_pointers)equal(val(r,p),row.source_sha256,"source review current source authority "+name);
      for(const p of a.audit_pin_pointers)equal(val(r,p),row.audit_sha256,"source review current full audit authority "+name);
    }
    const imports=[...source.matchAll(/^import\s+([A-Za-z0-9_.]+)\s*$/gm)].map(m=>m[1]);
    equal(imports,row.imports,"actual source exact literal imports "+name);
    ok(imports.every(m=>!m.startsWith("P196.")||available.has(m)),"all semantic imports are accepted originals or completed current prefix "+name);
    ok(source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000"),"actual source retains implicit/async/4M options "+name);
    const clean=withoutComments(source);
    ok(!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(clean),"actual target has no source-policy escape "+name);
    ok(row.audit_layout==="batched"&&row.audit_query_order==="examples_then_queries"&&row.endpoints.length===2&&row.type_examples.length===2,"exact current full2 audit layout "+name);
    const rendered=row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(ep=>"#print axioms "+ep+"\n").join("");
    equal(audit,rendered,"complete literal intended-type and axiom audit renderer "+name);
    ok((withoutComments(audit).match(/^example(?:\s|:|$)/gm)||[]).length===2,"executed imported audit contains both full examples "+name);
    const pub=publicParts(source);
    equal(Object.keys(pub),row.endpoints.map(x=>x.split(".").pop()),"exact two public source endpoints "+name);
    for(let ei=0;ei<2;ei++){
      const ep=row.endpoints[ei],shortEp=ep.split(".").pop(),example=row.type_examples[ei],a=auditParts(example),s=pub[shortEp];
      ok(s.binders.length===expectedArgCounts[i][ei]&&a.binders.length===expectedArgCounts[i][ei],"complete public argument count "+ep);
      equal(s.binders.map(x=>[x[0],x[1].replace(/\s+/g,"")]),a.binders.map(x=>[x[0],x[1].replace(/\s+/g,"")]),"all public binder names/types retained in full audit "+ep);
      const rb=B.full_endpoint_table.find(x=>x.endpoint===ep);
      ok(!!rb&&rb.module===name&&rb.full_type_example===example,"full intended type agrees with Root original controller binding "+ep);
      endpoints.push({module:name,endpoint:ep,argument_count:a.binders.length,public_header:s.header,full_type_example:example,type_example:pinText(example),source:pinText(source),audit:pinText(audit)});
    }
    equal(moduleControl,row,"original per-module control whole JSON row "+name);
    equal(reuse.original_dependencies,C.dependencies,"original stage dependency context includes exact old4 "+name);
    equal(reuse.accepted_prior_targets,prior,"original ordered current accepted prefix "+name);
    ok(reuse.dependency_compilations===0&&reuse.dependency_replays===0,"original dependency reuse has zero old native "+name);
    ok(result.status==="STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"&&result.module===name,"original module strict three-stage success "+name);
    ok(result.source_commit===candidate&&result.workflow_run===runId,"original module actual run/candidate "+name);
    ok(result.source_sha256===row.source_sha256&&result.audit_sha256===row.audit_sha256&&result.control_sha256===M.prepared_control.sha256,"original module source/audit/prepared-control hashes "+name);
    ok(result.driver_sha256===pinText(model("physical_four_gate.py")).sha256,"original module actual reviewed driver "+name);
    ok(result.original_source_commit===null&&result.original_source_packet_blob===row.source_origin.packet_blob,"original module exact source-packet origin "+name);
    equal(result.independent_source_review_blobs,row.source_origin.review_blobs,"original module full independent review list "+name);
    ok(result.independent_source_review_blob===row.source_origin.review_blob,"original module active independent source review "+name);
    equal(result.endpoints,row.endpoints,"original module full endpoint list "+name);
    equal(result.explicit_type_examples,row.type_examples,"original module retains both whole intended endpoint types "+name);
    ok(result.full_type_examples===2&&result.native_processes===3&&result.dependency_compilations===0&&result.dependency_replays===0,"original module exactly3 new/full2 with0 old proof work "+name);
    const op=D.pins[objectPath];ok(!!op&&op.bytes===result.object_bytes&&op.sha256===result.object_sha256,"complete original object bytes agree with module result "+name);
    ok(!D.pins[objectPath.replace(/\.olean$/,".trace")]&&D.statuses.some(x=>x.path===objectPath.replace(/\.olean$/,".trace")&&x.status==="ABSENT"),"new trace is genuinely absent and unclaimed "+name);
    equal(result.records.map(r=>r.stage),["compile","replay","audit"],"original module exact three-stage order "+name);
    for(let si=0;si<3;si++){
      const stage=["compile","replay","audit"][si],receiptPath=mp+"evidence/"+stage+".json",logPath=mp+"evidence/"+stage+".log";
      const rec=jsonAt(receiptPath),log=textAt(logPath);
      equal(rec,result.records[si],"separate original receipt equals retained module record "+name+" "+stage);
      ok(rec.stage===stage&&rec.status==="PASS"&&rec.exit_code===0,"original stage successful exit "+name+" "+stage);
      ok(Number.isFinite(rec.seconds)&&rec.seconds>0&&rec.seconds<=1200,"original stage bounded measured duration "+name+" "+stage);
      equal(rec.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200},"original stage unchanged8GiB/1200s limits "+name+" "+stage);
      ok(rec.cwd===work&&rec.LEAN_PATH===work&&rec.LEAN_NUM_THREADS==="1","original stage exact working path/thread1 "+name+" "+stage);
      ok(rec.source_sha256===row.source_sha256&&rec.audit_source_sha256===row.audit_sha256,"original stage actual source/audit binding "+name+" "+stage);
      ok(rec.dependency_reuse_sha256===pinText(reuseRaw).sha256,"original stage entire dependency-reuse receipt hash "+name+" "+stage);
      ok(rec.log_sha256===pinText(log).sha256,"original stage whole raw log digest "+name+" "+stage);
      ok(rec.object_sha256===op.sha256&&rec.object_bytes===op.bytes,"original stage whole exact object output "+name+" "+stage);
      ok(!("binding_error" in rec)&&!("launch_error" in rec),"original stage has no hidden binding/launch failure "+name+" "+stage);
      const sourceAbs=work+"/"+pathName+".lean",objAbs=work+"/"+pathName+".olean",auditAbs=absoluteOut+"/modules/"+String(i).padStart(2,"0")+"-"+short+"/ImportedAudit.lean";
      const expected=stage==="compile"?[compiler,"-DwarningAsError=true","-j1","-o",objAbs,sourceAbs]:stage==="replay"?[checker,"-v",name]:[compiler,"-DwarningAsError=true","-j1",auditAbs];
      equal(rec.command,expected,"actual original native argv unchanged "+name+" "+stage);
      if(stage==="compile")ok(!("input_object_sha256" in rec),"new module object absent before its one compile "+name);
      else ok(rec.input_object_sha256===op.sha256&&rec.input_object_sha256===rec.object_sha256,"same original object replay/audit "+name+" "+stage);
      if(stage==="replay")equal(log,"replaying "+name+"\n","original checker exact module replay log "+name);
      else {
        const axioms=parseAxioms(log,row.endpoints,name+" "+stage);
        equal(axioms,result.axioms,"original standard axioms agree with result "+name+" "+stage);
      }
      stages.push({module:name,stage,receipt:D.pins[receiptPath],log:D.pins[logPath],record:rec});
    }
    const {result_path:aggregatePath,result_sha256:aggregateSHA,...aggregateResult}=aggregate.accepted_modules[i];
    equal(aggregateResult,result,"whole original aggregate member equals standalone result "+name);
    ok(aggregatePath===resultPath.slice(out.length)&&aggregateSHA===D.pins[resultPath].sha256,"aggregate standalone result path/hash "+name);
    const group="physical_four_suffix3_"+short+"_full2";
    ok(result.mathematical_group===group,"original module exact mathematical group "+name);
    equal(aggregate.endpoint_groups[group],row.endpoints,"original aggregate exact group endpoints "+name);
    prior.push({module:name,source_sha256:row.source_sha256,object_sha256:op.sha256,result_sha256:D.pins[resultPath].sha256});
    modules.push({index:i,module:name,status:result.status,source:D.pins[sourcePath],audit:D.pins[mp+"ImportedAudit.lean"],object:op,trace:null,result:D.pins[resultPath],module_control:D.pins[mp+"evidence/control.json"],dependency_snapshot:D.pins[mp+"evidence/dependency-reuse.json"],original_result:result,original_dependencies:reuse.original_dependencies,accepted_prior_targets:reuse.accepted_prior_targets,original_candidate:candidate,original_workflow_run:runId,original_workflow_job:jobId,original_attempt:1,full_endpoint_count:2,source_origin:row.source_origin,raw_paths:{source:sourcePath,audit:mp+"ImportedAudit.lean",object:objectPath,result:resultPath},native_reruns:0});
    available.add(name);
  }
  ok(modules.length===3&&endpoints.length===6&&stages.length===9&&new Set(endpoints.map(x=>x.endpoint)).size===6,"complete original3/full6/nine-stage admission scope");
  equal([...available].sort(),[...M.old_module_order,...M.module_order].sort(),"exact final seven-module closure");
  ok(aggregate.accepted_modules.reduce((n,x)=>n+x.native_processes,0)===9,"aggregate native count agrees with all three original receipts");
  equal(jsonAt("r91-mirrored-physical-four-gate.log"),{status:"THREE_MODULES_SIX_ENDPOINTS_PASS",native_processes:9},"whole original gate summary");
  const sourceOrigins=C.source_origins;
  for(const row of C.modules)equal(sourceOrigins[row.module],row.source_origin,"whole original current source origin "+row.module);
  const originalTypes=endpoints.map(x=>({module:x.module,endpoint:x.endpoint,argument_count:x.argument_count,full_type_example:x.full_type_example,type_example:x.type_example}));
  const oldSummary={original_old3_context:cv,original_old3_copy_receipt:copy,root_admitted_prefix1_context:pv,root_admitted_prefix1_copy_receipt:pc,root_prefix1_admission:pinText(model("original-physical4-r2/ROOT_PREFIX1_ADMISSION.json")),dependencies:C.dependencies,dependency_compilations:0,dependency_replays:0};


  findings.push(
    {id:"saved_original_only",finding:"The reviewer fetched the already-saved immutable Git job log and independently decoded every original export. No provider log or archive was acquired."},
    {id:"complete_object_bytes",finding:"All three new binary objects were reconstructed byte-for-byte from authenticated original chunk frames and independently hashed with SHA256 and Git blob identity. Objects were not executed, regenerated or inferred from source."},
    {id:"optional_traces",finding:"Exactly three new trace paths were explicitly ABSENT. No trace is invented and no object is rejected solely because an optional trace is absent."},
    {id:"timestamp_bom",finding:"A reviewer-only initial decoder assertion rejected one UTF-8 BOM before an ISO timestamp at frame214. The corrected timestamp adapter permits that observed transport prefix only; all exported frame payloads and hashes remain exact. The failed reviewer program is preserved."},
    {id:"prepared_vs_run_control",finding:"The genuine prepared control is52,891 bytes/2add61c9; the run and preflight controls are53,869 bytes/fde980ac. Their JSON values are identical and the complete raw difference is exactly Python ASCII-escaped serialization. Module control_sha256 binds the original prepared bytes."},
    {id:"source_options_vs_argv",finding:"Each actual source retains autoImplicit false, Elab.async false and4,000,000 heartbeats. The actual original compiler argv uses -DwarningAsError=true and -j1; it does not separately pass -DautoImplicit=false. Both facts are reported without conflation."},
    {id:"exact_scope",finding:"The current original attempt contains exactly three new modules, six complete endpoint audits and nine native stages. All four old modules were copied; old compilation and replay counts remain zero."},
    {id:"same_object",finding:"For every target, the compile object digest equals the independently decoded binary and the input/output digest of both replay and audit. The compile receipt has no preexisting input object."},
    {id:"literal_full_types",finding:"All six complete literal type examples are reproduced in the endpoint table, byte-bound to the executed imported audit, prepared row, original module result and Root controller binding. The argument counts are15/32,15/23 and23/33."},
    {id:"logical_axioms",finding:"All six imported endpoints contain only standard logical axioms propext, Classical.choice and Quot.sound as applicable. Both original compile and imported-audit logs are parsed without extra warning/error output."},
    {id:"original_prefix_context",finding:"The copied MirroredNext retains its original four-target/full8 mixed-attempt context and genuine Root prefix1 acceptance. Only its successful source/object is restored; the older failed EightOne result remains historical and does not supply the new proof."},
    {id:"old_materials",finding:"The exact old material set is Foundation source/object/trace, QNine source/object, Inlet source/object and MirroredNext source/object. Old bodies are not exported or reacquired in this review; original acceptance and actual copy receipts are bound."},
    {id:"ordered_current_prefix",finding:"Each new target's dependency-reuse snapshot includes the whole old4 context and exactly the earlier completed current targets with their original source/object/result digests. No later target bypasses an incomplete prefix."},
    {id:"literal_imports",finding:"The new semantic import edges are EightOne→MirroredNext, FourNine→Inlet and SevenFive→FourNine. Together with the existing old dependency edges, the reviewed controller's exact closure is seven modules."},
    {id:"runtime",finding:"The actual runtime receipt binds the unchanged17786433755 artifact, pinned compiler/checker and runtime manifest. Hydration itself launched no native proof and retains the historical catalogue failure as a separate runtime-provenance fact."},
    {id:"preflight",finding:"PREPARED_ONLY is a genuine zero-native preflight record. It is kept separate from the final nine-stage original success."},
    {id:"historical_job_schema",finding:"The recorder retains its inherited q5-whole-parent-fifteen schema string. Its actual candidate, run, branch and outcomes identify this suffix-three attempt; no scope is inferred from that historical label."},
    {id:"reservation_snapshot",finding:"The original intake ledger preserves the pre-fetch RESERVED_UNFETCHED snapshot. The later whole-log/custody manifest proves LOG1/ZIP0 closed; the historical snapshot is not treated as current acquisition state."},
    {id:"archive_limits",finding:"All65 allowlisted statuses are bound, comprising62 exact files and3 absent traces. Unexported archive members are not claimed to have been read; the original archive was not acquired."},
    {id:"independent_execution",finding:"This review executes only pure JavaScript data validation. It imports no controller code, launches no Python/Lean/checker process, performs no object replay and mutates no ref."},
    {id:"authority_boundary",finding:"The report is an independent original-completion admission proposal. Root retains final acceptance publication and registry changes; no new acceptance is asserted by the reviewer."}
  );
  return {
    schema:"p196-independent-original-suffix3-completion-review-v1",
    status:"PASS_ORIGINAL_THREE_MODULES_SIX_FULL_ENDPOINTS_NINE_STAGES_ROOT_ADMISSION_PENDING",
    reviewer:"/root/verification_route",delegated_by:"/root",
    scope:{original_new_modules:3,original_full_endpoints:6,original_native_stages:9,old_modules:4,old_native_stages:0,project_import_closure:7},
    check_count:checks.length,checks,failure_count:0,finding_count:findings.length,findings,
    decoder:{check_count:D.check_count,checks:D.checks,frame_count:D.frame_count,exported_raw_bytes:D.raw_bytes,exact_file_count:62,absent_trace_count:3,original_log:D.original_log,binary_verification:D.binary_verification},
    total_executed_checks:checks.length+D.check_count,
    proposal:{status:"INDEPENDENT_ORIGINAL_COMPLETION_VERIFIED_ROOT_ADMISSION_REQUIRED",candidate,workflow_run:runId,workflow_job:jobId,workflow_attempt:1,modules,full_endpoint_table:originalTypes,original_stage_table:stages,original_context:oldSummary,root_approval:null,acceptance_published:false},
    actual_custody:{commit:"de36ea6f615353891013d9cd697b4532aeda3718",prefix:CM.prefix,manifest:pinText(I.custody_manifest),original_subtree:tree.sha,whole_log:D.original_log,all_original_pins:D.pins,all_absent:D.statuses.filter(x=>x.status==="ABSENT"),provider_acquisition:CM.provider_acquisition},
    original_aggregate_result:{pin:D.pins[out+"result.json"],value:aggregate},
    original_final_progress:{pin:D.pins[out+"progress.json"],value:progress},
    actual_prepared_control:{pin:D.pins[pre+"control.json"],module_count:C.modules.length,member_count:Object.keys(C.files).length,old_dependencies:C.dependencies,runtime:C.runtime},
    actual_run_control:{pin:D.pins[out+"control.json"],json_values_identical_to_prepared:true,raw_encoding:"ASCII_ESCAPED_PYTHON_JSON"},
    actual_preparation:{pin:D.pins["r91-mirrored-physical-four-prepare/preparation.json"],value:prep},
    actual_runtime_receipt:{pin:D.pins["r91-mirrored-physical-four-runtime-receipt.json"],value:rt},
    actual_source_validation:{pin:D.pins[pre+"provenance/SOURCE_VALIDATION.json"],value:sv},
    actual_job_outcomes:{pin:D.pins["r91-mirrored-physical-four-job-outcomes.json"],value:outcomes},
    current_candidate_binding:pinText(I.root_binding),
    existing_independent_controller_review:M.prior_independent_controller_review.pin,
    installed_original_control_driver_workflow:Object.fromEntries(Object.entries(M.installed).map(([k,v])=>[k,{pin:v.pin,path:v.path,ref:v.ref}])),
    reproduction_inputs:Object.fromEntries(["controller_model","custody_manifest","root_binding","original_job","original_run","original_ledger"].map(k=>[k,pinText(I[k])])),
    executed_program:programPin,
    reviewer_harness_history:I.harness_history,
    execution:{pure_javascript_data_checks:true,host_execution:false,controller_imports:0,native_processes:0,object_execution:0,old_dependency_rebuilds:0,provider_original_requests:0,ref_mutations:0,original_log_read_via_saved_git_blob:true},
    final_authority:{owner:"/root",root_final_admission:"PENDING_SEPARATE_ROOT_REVIEW_AND_RECORD",registry_increment_applied:false}
  };
}
function reviewSuffixThreeOriginal(I,programPin){
  const M=JSON.parse(I.controller_model);
  const decoded=decodeSuffixOriginal(I.saved_original_log,M.source_model["export_console_evidence.py"]);
  return reviewSuffixOriginalData(I,decoded,programPin);
}
