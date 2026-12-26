"use strict";
// Pure data-only verification of one already captured original execution.
const G3H=(()=>{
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
;return {pinText,utf8,b64decode,sha256,gitBlob};})();
const G3L=(()=>{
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
;return {withoutComments,publicParts,auditParts,definitionMap,normal};})();
const G3D=(()=>{const GENERIC3_EXPECTED_PATHS = [
  "r91-mirrored-paired-terminal-prepare/preparation.json",
  "r91-mirrored-paired-terminal-prepare/packet/control.json",
  "r91-mirrored-paired-terminal-prepare/packet/provenance/input.json",
  "r91-mirrored-paired-terminal-prepare/packet/provenance/ACCEPTED_CONTEXT_VALIDATION.json",
  "r91-mirrored-paired-terminal-prepare/packet/provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json",
  "r91-mirrored-paired-terminal-prepare/packet/provenance/SOURCE_VALIDATION.json",
  "r91-mirrored-paired-terminal-prepare/packet/provenance/ACCEPTED_IMPORTS.json",
  "r91-mirrored-paired-terminal-preflight/control.json",
  "r91-mirrored-paired-terminal-preflight/result.json",
  "r91-mirrored-paired-terminal-runtime-receipt.json",
  "r91-mirrored-paired-terminal-run/control.json",
  "r91-mirrored-paired-terminal-run/result.json",
  "r91-mirrored-paired-terminal-run/progress.json",
  "r91-mirrored-paired-terminal-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.lean",
  "r91-mirrored-paired-terminal-prepare/packet/audits/ElevenFiveFourMirroredPairedFirstExit.lean.txt",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.lean",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/ImportedAudit.lean",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/result.json",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/control.json",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/dependency-reuse.json",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/compile.json",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/compile.log",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/replay.json",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/replay.log",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/audit.json",
  "r91-mirrored-paired-terminal-run/modules/00-ElevenFiveFourMirroredPairedFirstExit/evidence/audit.log",
  "r91-mirrored-paired-terminal-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTerminalRows.lean",
  "r91-mirrored-paired-terminal-prepare/packet/audits/ElevenFiveFourMirroredTerminalRows.lean.txt",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTerminalRows.lean",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/ImportedAudit.lean",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/result.json",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/control.json",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/dependency-reuse.json",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/compile.json",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/compile.log",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/replay.json",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/replay.log",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/audit.json",
  "r91-mirrored-paired-terminal-run/modules/01-ElevenFiveFourMirroredTerminalRows/evidence/audit.log",
  "r91-mirrored-paired-terminal-prepare/packet/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedTerminal.lean",
  "r91-mirrored-paired-terminal-prepare/packet/audits/ElevenFiveFourMirroredPairedTerminal.lean.txt",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedTerminal.lean",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/ImportedAudit.lean",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/result.json",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/control.json",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/dependency-reuse.json",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/compile.json",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/compile.log",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/replay.json",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/replay.log",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/audit.json",
  "r91-mirrored-paired-terminal-run/modules/02-ElevenFiveFourMirroredPairedTerminal/evidence/audit.log",
  "r91-mirrored-paired-terminal-prepare.log",
  "r91-mirrored-paired-terminal-preflight.log",
  "r91-mirrored-paired-terminal-runtime.log",
  "r91-mirrored-paired-terminal-gate.log",
  "r91-mirrored-paired-terminal-job-outcomes.json",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.olean",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.trace",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTerminalRows.olean",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredTerminalRows.trace",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedTerminal.olean",
  "r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedTerminal.trace"
];
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const z=a.slice(),n=z.length;z.push(128);while(z.length%64!==56)z.push(0);const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=3;i>=0;i--)z.push((h>>>(i*8))&255);for(let i=3;i>=0;i--)z.push((l>>>(i*8))&255);return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){return sha1([...utf8("blob "+a.length+"\0"),...a]);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function decodeBase64Binary(encoded) {
 if(encoded.length%4!==0||!/^(?:[A-Za-z0-9+/]{4})*(?:[A-Za-z0-9+/]{2}==|[A-Za-z0-9+/]{3}=)?$/.test(encoded))throw new Error("Invalid base64");
 const alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",out=[];
 for(let i=0;i<encoded.length;i+=4){const a=alphabet.indexOf(encoded[i]),b=alphabet.indexOf(encoded[i+1]),c=encoded[i+2]==="="?0:alphabet.indexOf(encoded[i+2]),d=encoded[i+3]==="="?0:alphabet.indexOf(encoded[i+3]);out.push((a<<2)|(b>>4));if(encoded[i+2]!=="=")out.push(((b&15)<<4)|(c>>2));if(encoded[i+3]!=="=")out.push(((c&3)<<6)|d);}
 return out.map(x=>String.fromCharCode(x)).join("");
}
function decodeConsole(raw,decodeBase64,binarySHA256,textSHA256){
  const frames=[];
  for(const line of raw.split("\n")){
    const m=line.match(/P196_R91_MIRRORED_PAIRED_TERMINAL_BYTES_V1 ([A-Z_]+) (\{.*\})$/);
    if(m)frames.push({event:m[1],value:JSON.parse(m[2])});
  }
  const require=(ok,msg)=>{if(!ok)throw Error(msg)};
  require(frames.filter(x=>x.event==="BEGIN").length===1,"unique BEGIN");
  require(frames.filter(x=>x.event==="END").length===1,"unique END");
  const files={},statuses={};let active=null,checks=2;
  for(const f of frames){
    const v=f.value;
    if(f.event==="FILE_BEGIN"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique file begin");
      require(v.status==="EXACT"&&v.encoding==="base64"&&v.chunk_bytes===32768,"exact file header");
      active={begin:v,chunks:[]};checks+=2;
    }else if(f.event==="CHUNK"){
      require(active&&v.path===active.begin.path,"chunk belongs to open file");
      require(v.index===active.chunks.length&&v.chunks===active.begin.chunks,"chunk index/count");
      const data=decodeBase64(v.data_base64);
      require(data.length===v.bytes&&binarySHA256(data)===v.sha256,"chunk bytes/hash");
      active.chunks.push(v);checks+=3;
    }else if(f.event==="FILE_END"){
      require(active&&v.path===active.begin.path,"file end belongs to open file");
      const h=active.begin;require(v.status==="EXACT"&&v.bytes===h.bytes&&v.sha256===h.sha256&&v.chunks===h.chunks,"end header identity");
      require(active.chunks.length===h.chunks,"complete file chunks");
      const bytes=active.chunks.map(x=>decodeBase64(x.data_base64)).join("");
      require(bytes.length===h.bytes&&binarySHA256(bytes)===h.sha256,"whole file bytes/hash");
      let text=null;if(!v.path.endsWith(".olean"))text=decodeURIComponent(escape(bytes));
      files[v.path]={bytes:h.bytes,sha256:h.sha256,text,base64_chunks:active.chunks.map(x=>x.data_base64),begin:h,end:v};
      active=null;checks+=4;
    }else if(f.event==="FILE_STATUS"){
      require(active===null&&!files[v.path]&&!statuses[v.path],"unique absent member");
      statuses[v.path]=v;checks++;
    }else require(f.event==="BEGIN"||f.event==="END","recognized frame kind");
  }
  require(active===null,"no unfinished file");checks++;
  const footer=frames.find(x=>x.event==="END").value;
  const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
  require(textSHA256(JSON.stringify(canon(footer.members)))===footer.members_sha256,"inventory hash");checks++;
  require(footer.members.length===63&&Object.keys(files).length+Object.keys(statuses).length===63,"complete allowlist");checks++;
  require(new Set(footer.members.map(x=>x.path)).size===63,"unique inventory");checks++;
  require(JSON.stringify(footer.members.map(x=>x.path))===JSON.stringify(GENERIC3_EXPECTED_PATHS),"literal frozen63-member order");checks++;
  const header=frames.find(x=>x.event==="BEGIN").value;
  require(header.allowlist_count===63&&header.chunk_bytes===32768&&header.max_total_raw_bytes===25165824&&header.max_console_bytes===37748736,"frozen exporter limits");checks++;
  require(header.native_processes===0&&header.network_calls===0&&header.file_writes===0&&header.acceptance_claimed===false&&header.old_accepted_source_object_bodies_exported===false,"exporter-only custody scope");checks++;
  require(footer.complete_original_archive_remains_authoritative===true&&footer.omitted_or_absent_files_are_not_claimed_as_exported===true,"explicit incomplete-console qualification");checks++;
  for(const m of footer.members){
    if(m.status==="EXACT")require(files[m.path]&&files[m.path].bytes===m.bytes&&files[m.path].sha256===m.sha256,"inventory exact member");
    else require(statuses[m.path]&&statuses[m.path].status===m.status,"inventory absent member");
    checks++;
  }
  require(Object.values(files).reduce((a,f)=>a+f.bytes,0)===footer.exported_raw_bytes,"total exact bytes");checks++;
  return {schema:"p196-console-custody-decoded-v1",checks,frame_count:frames.length,files,statuses,footer,header};
}
function decodeOriginalMirroredPairedTerminal(raw){return decodeConsole(raw,decodeBase64Binary,s=>sha256(Array.from(s,c=>c.charCodeAt(0))),s=>sha256(utf8(s)));}

;return {decodeConsole,decodeBase64Binary};})();
const G3_REVIEWER_HISTORY=[{"attempt":1,"kind":"REVIEWER_ONLY_BINARY_ASSEMBLY_ERROR","failed_assertion":"REVIEW_BLOCKER: Original member r91-mirrored-paired-terminal-run/work/P196/Direct196Nongrowth/ElevenFiveFourMirroredPairedFirstExit.olean bytes {\"actual\":573356,\"expected\":573352}","program_pin":{"bytes":70770,"sha256":"6d1cca3857493d9eb2de57a68608404350ea6c9ac64e845622bef5b62149b723","git_blob":"13f5273d628334dae15db138d9e56c6d6f6d79a6"},"correction":"Each saved frame is independently padded base64. Decode each frame separately and concatenate decoded byte arrays; never concatenate padded base64 strings. Original log, decoder, payload and object bytes are unchanged."},{"attempt":2,"kind":"REVIEWER_ONLY_STAGED_FILE_SCOPE_ERROR","failed_assertion":"Cannot read properties of undefined (reading 'bytes')","program_pin":{"bytes":71578,"sha256":"08070c30bd2c7b95bb8a45dd0822913b728fcec5ae5742f6ee7c1832e4be9b5c","git_blob":"67cc1cf981804f64500701357f50dcfcd8b42f57"},"correction":"The preparer and console exporter are candidate payload files but are not staged into the prepared packet. Bind all seven candidate files through the exact reviewed payload manifest; additionally bind staged files through the prepared-control map. Both external scripts retain their full manifest byte/SHA/Git guards."},{"attempt":3,"kind":"REVIEWER_ONLY_LEAN_NAMESPACE_ASSERTION","failed_assertion":"REVIEW_BLOCKER: Actual source prints exact endpoints 0 {\"actual\":[\"mirrored_pair_frontier_room\",\"mirrored_paired_first_non_nine\"],\"expected\":[\"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room\",\"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_paired_first_non_nine\"]}","program_pin":{"bytes":72373,"sha256":"27f44c88732a62cf4c85b31185a3e751cf53b9c35a3d7cfc1f60937c300d7e45","git_blob":"79f78486948fa9b0a9957535e02dcbea3ea9f5b0"},"correction":"Source-side #print queries use short theorem names inside the exact module namespace. Resolve those short names through the verified namespace, while retaining exact fully qualified compiled log, result and audit endpoint checks. No source, log or contract changed."},{"attempt":4,"kind":"REVIEWER_ONLY_AGGREGATE_SCHEMA_ADAPTER","failed_assertion":"REVIEW_BLOCKER: Aggregate full endpoint total {\"actual\":[\"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room\",\"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.mirrored_paired_first_non_nine\",\"P196.Direct196Nongrowth.ElevenFiveFourMirroredTerminalRows.actual_reflected_mirrored_terminal_rows\",\"P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedTerminal.paired_first_non_nine_terminal_profiles\"],\"expected\":4}","program_pin":{"bytes":73350,"sha256":"e6dbc0b0d576a87cffc9634017676811423de7c1593055fb2ee3904491e4853c","git_blob":"0bf21e8d9e9559604696508bb992239ad941d669"},"correction":"The genuine aggregate stores endpoints as the ordered name array, endpoint_groups as a group-to-endpoint map, and result_path relative to the run directory. Compare those exact forms and their cardinalities; preserve all original aggregate bytes."}];

function g3Canonical(v){if(Array.isArray(v))return v.map(g3Canonical);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,g3Canonical(v[k])]));return v;}
function g3Equal(a,b){return JSON.stringify(g3Canonical(a))===JSON.stringify(g3Canonical(b));}
function g3PinProjection(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob};}
function g3PythonSpan(raw,name){const re=new RegExp("^def "+name+"\\(","m"),m=re.exec(raw);if(!m)throw Error("Missing function "+name);let tail=raw.slice(m.index),next=/\n(?=def |if __name__)/.exec(tail);if(next)tail=tail.slice(0,next.index+1);return tail.trimEnd()+"\n";}
function g3ParseAxioms(raw){const re=/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g,all={};let m,rest=raw;while((m=re.exec(raw))){if(Object.hasOwn(all,m[1]))throw Error("Duplicate axiom output");all[m[1]]=m[2].split(",").map(x=>x.trim()).filter(Boolean);rest=rest.replace(m[0],"");}if(rest.trim())throw Error("Unexpected native log content "+rest.slice(0,120));return all;}
function g3SourceImports(raw){return raw.split("\n").filter(s=>s.startsWith("import ")).map(s=>s.slice(7).trim());}
function g3RenderAudit(row){if(row.audit_query_order!=="examples_then_queries"||row.audit_layout!=="batched")throw Error("Unexpected audit renderer");return row.audit_header+row.type_examples.join("\n")+"\n"+row.endpoints.map(n=>"#print axioms "+n+"\n").join("");}
function reviewGeneric3Original(input){
 const checks=[];
 function ok(name,passed,evidence){if(!passed)throw Error("REVIEW_BLOCKER: "+name+" "+JSON.stringify(evidence));checks.push({name,passed:true,...(evidence===undefined?{}:{evidence})});}
 function eq(name,actual,expected){const a=JSON.stringify(g3Canonical(actual)),b=JSON.stringify(g3Canonical(expected)),equal=a===b;const evidence=(a.length+b.length>4096)?{format:"COMPLETE_CANONICAL_VALUE_DIGESTS",actual:G3H.pinText(a),expected:G3H.pinText(b)}:{actual,expected};ok(name,equal,evidence);}
 function pins(name,actual,expected){for(const k of ["bytes","sha256","git_blob"])eq(name+" "+k,actual[k],expected[k]);}
 function textPin(name,raw,expected){const pin=G3H.pinText(raw);pins(name,pin,expected);return pin;}
 const identity={run:51990563882,job:160747577507,attempt:1,head:"799911bc97ea9d428eddb8b3d1d2a620ed9ce867",event:"push"};
 const branch="research/serotine91-mirrored-paired-terminal-r1-verify-20261224";
 const custodyCommit="12f9b046bdc586af0f6b0376bbeae8983007a561";
 const custodyPrefix="reports/research/Direct196Nongrowth/MirroredPairedTerminalThree/51990563882_1";
 const inputPins={};
 inputPins.original_log=textPin("Saved original log",input.original_log,{bytes:4197087,sha256:"63f7caa75d58c15430fe50a972f4b84b5c67a5913ffd05aaad2d1749a1480864",git_blob:"4f0a87e29cd5ffadde21b3b9c581700c45f34dcf"});
 inputPins.custody_manifest=textPin("Original custody manifest",input.custody_manifest,{bytes:18381,sha256:"e929b52986d1bcfa0963e273815c9b05a802a54693f550c46234ca262348c3dd",git_blob:"09b2fcfc7cde13244bc372d5d77909b697d8656b"});
 inputPins.controller_review=textPin("Final independent controller review",input.controller_review,{bytes:2591695,sha256:"0b4d3fc0ca116a07e140300d17b717804cd0d6c52ae576f074c5fe7f9f76c341",git_blob:"32452a9dc6f8093a1aa0d6908c42da091c7e09e4"});
 inputPins.accepted_e17_source=textPin("Accepted E17 definitional source",input.accepted_e17_source,{bytes:16201,sha256:"67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc",git_blob:"1759466e0858008f23e6d2e4315880c19ca0e60d"});
 const manifest=JSON.parse(input.custody_manifest),prior=JSON.parse(input.controller_review);
 eq("Original identity",manifest.identity,identity);
 pins("Manifest saved log",manifest.raw_log,inputPins.original_log);
 eq("Original allowance",manifest.original_allowance,{LOG:1,ZIP:0});
 eq("Original spent",manifest.original_spent,{LOG:1,ZIP:0});
 eq("Custody is pending separate acceptance",manifest.status,"ORIGINAL_SUCCESS_CAPTURED_ACCEPTANCE_REVIEW_PENDING");
 eq("Prior independent controller checks",prior.check_count,7012);
 eq("Prior check row cardinality",prior.checks.length,7012);
 ok("All prior independent checks passed",prior.checks.every(x=>x.passed===true));
 eq("Prior negative case count",prior.negative_cases.length,25);
 ok("All prior negative fixtures rejected",prior.negative_cases.every(x=>x.rejected===true));
 eq("Prior findings count",prior.finding_count,24);
 eq("Prior strict payload",{files:prior.payload.files,tree:prior.payload.tree},{files:491,tree:"f6ba8d92ed0672bd9b3975efe2d2e1eade261997"});
 const scope={new_module_count:3,new_endpoint_count:4,new_native_processes:9,old_module_count:5,old_native_processes:0,project_import_closure_count:8};
 eq("Exact prior scope",prior.scope,scope);
 const decoded=G3D.decodeConsole(input.original_log,G3D.decodeBase64Binary,
   s=>{const a=new Uint8Array(s.length);for(let i=0;i<s.length;i++)a[i]=s.charCodeAt(i);return G3H.sha256(a);},
   s=>G3H.sha256(G3H.utf8(s)));
 eq("Unchanged decoder executed check count",decoded.checks,854);
 eq("Original frame count",decoded.frame_count,264);
 eq("All original exact paths",Object.keys(decoded.files).sort(),Object.keys(manifest.files).sort());
 eq("All explicit absent paths",Object.keys(decoded.statuses).sort(),Object.keys(manifest.absent).sort());
 eq("Exact member count",Object.keys(decoded.files).length,60);
 eq("Explicit absent count",Object.keys(decoded.statuses).length,3);
 eq("Decoded total original bytes",decoded.footer.exported_raw_bytes,3053499);
 const texts={},filePins={},binaryRows=[];
 for(const [path,f]of Object.entries(decoded.files)){
   ok("Safe original path "+path,!path.startsWith("/")&&!path.split("/").includes("..")&&!path.includes("\\"));
   let bytes;
   if(typeof f.text==="string"){texts[path]=f.text;bytes=G3H.utf8(f.text);eq("Text member is not an object "+path,path.endsWith(".olean"),false);}
   else{const chunks=f.base64_chunks.map(x=>G3H.b64decode(x));bytes=new Uint8Array(chunks.reduce((n,x)=>n+x.length,0));let offset=0;for(const chunk of chunks){bytes.set(chunk,offset);offset+=chunk.length;}eq("Binary member is a new object "+path,path.endsWith(".olean"),true);}
   const pin={bytes:bytes.length,sha256:G3H.sha256(bytes),git_blob:G3H.gitBlob(bytes)};
   filePins[path]=pin;pins("Original member "+path,pin,manifest.files[path]);
   eq("Decoded size "+path,f.bytes,pin.bytes);eq("Decoded SHA256 "+path,f.sha256,pin.sha256);
   if(f.text===null)binaryRows.push({path,pin});
 }
 eq("Exactly three new binary objects",binaryRows.length,3);
 eq("Exactly fifty-seven original text members",Object.keys(texts).length,57);
 for(const [path,v]of Object.entries(decoded.statuses)){eq("Trace absence status "+path,v.status,"ABSENT");ok("Only expected traces absent "+path,path.endsWith(".trace"));eq("Original absent status preserved "+path,v,manifest.absent[path]);}
 const B="r91-mirrored-paired-terminal-",packet=B+"prepare/packet/",run=B+"run/",preflight=B+"preflight/";
 function get(path){ok("Original text present "+path,typeof texts[path]==="string");return texts[path];}
 function json(path){return JSON.parse(get(path));}
 const preparedRaw=get(packet+"control.json"),control=JSON.parse(preparedRaw);
 const preflightRaw=get(preflight+"control.json"),runControlRaw=get(run+"control.json");
 pins("Exact frozen original prepared control",filePins[packet+"control.json"],prior.prepared_control);
 eq("Run control values match original prepared control",JSON.parse(runControlRaw),control);
 eq("Preflight control values match original prepared control",JSON.parse(preflightRaw),control);
 eq("Preflight and run raw control copies",runControlRaw,preflightRaw);
 ok("Raw control encodings remain distinguished",runControlRaw!==preparedRaw);
 eq("Run control is ASCII escaped",/^[\x00-\x7F]*$/.test(runControlRaw),true);
 eq("Prepared control retains original Unicode",/^[\x00-\x7F]*$/.test(preparedRaw),false);
 eq("Prepared original schema",control.schema,"p196-r91-mirrored-paired-terminal-control-v1");
 eq("Prepared no pending suppliers",JSON.stringify(control).includes("PENDING"),false);
 eq("Frozen module order",control.modules.map(x=>x.module),prior.module_order);
 eq("Frozen old semantic order",Object.keys(control.dependencies),prior.semantic_old_order);
 eq("Frozen source origins",control.source_origins,Object.fromEntries(prior.source_authorities.modules.map(x=>[x.module,x.canonical_row.source_origin])));
 eq("Frozen prepared file set",Object.keys(control.files).sort(),Object.keys(prior.prepared_file_pins).sort());
 eq("Frozen prepared file count",Object.keys(control.files).length,95);
 for(const [path,pin]of Object.entries(control.files)){eq("Reviewed prepared pin "+path,pin,prior.prepared_file_pins[path]);ok("Safe staged file "+path,!path.startsWith("/")&&!path.split("/").includes(".."));if(Object.hasOwn(filePins,packet+path)){eq("Actual staged size "+path,filePins[packet+path].bytes,pin.bytes);eq("Actual staged hash "+path,filePins[packet+path].sha256,pin.sha256);}}
 const candidate=input.candidate_files;
 eq("Actual critical candidate file inventory",Object.keys(candidate).sort(),["consumer_runtime_hydrate.py","export_console_evidence.py","paired_terminal_gate.py","payload_manifest.json","prepare_paired_terminal.py","successor_gate.py","workflow"].sort());
 inputPins.candidate_files={};
 for(const [key,raw]of Object.entries(candidate)){const pin=G3H.pinText(raw);inputPins.candidate_files[key]=pin;if(key==="workflow")pins("Actual candidate workflow",pin,prior.workflow);else if(key==="payload_manifest.json")pins("Actual candidate manifest",pin,prior.manifest);else if(Object.hasOwn(control.files,key)){eq("Executed candidate size "+key,pin.bytes,control.files[key].bytes);eq("Executed candidate SHA256 "+key,pin.sha256,control.files[key].sha256);}else ok("Candidate-only preparation/export file "+key,["prepare_paired_terminal.py","export_console_evidence.py"].includes(key));}
 const payloadManifest=JSON.parse(candidate["payload_manifest.json"]);
 eq("Actual manifest scope",payloadManifest.scope,scope);
 eq("Actual manifest branch",payloadManifest.branch,branch);
 pins("Actual manifest prepared control",payloadManifest.prepared_control,prior.prepared_control);
 eq("Manifest strict member count",Object.keys(payloadManifest.files).length,490);
 for(const[key,raw]of Object.entries(candidate)){if(key!=="workflow"&&key!=="payload_manifest.json")pins("Actual candidate member Git pin "+key,G3H.pinText(raw),payloadManifest.files[key]);}
 const driver=candidate["paired_terminal_gate.py"],engine=candidate["successor_gate.py"],workflow=candidate.workflow;
 const ns=driver.indexOf('            records.append(h.run_stage("compile",'),ne=driver.indexOf('            axioms = ',ns);
 ok("Actual native block located",ns>=0&&ne>ns);
 const nativeBlock=driver.slice(ns,ne);
 pins("Actual unchanged three-stage native block",G3H.pinText(nativeBlock),prior.native_block);
 pins("Actual unchanged run_stage helper",G3H.pinText(g3PythonSpan(engine,"run_stage")),prior.run_stage);
 for(const literal of [branch,prior.manifest.sha256,prior.prepared_control.sha256,"defaults:\n  run:\n    shell: bash","contents: read","actions: read","timeout-minutes: 210","cancel-in-progress: false","17786433755","--prepare-only","if: always()","actions/upload-artifact@"]){ok("Workflow exact policy "+literal,workflow.includes(literal));}
 ok("Workflow contains no acceptance/ref publisher",!/\b(?:git push|update_ref|publish_result|publisher_main)\b/.test(workflow));
 ok("Driver authenticates original prepared bytes",driver.includes('digest(packet / "control.json") != args.expected_control'));
 ok("Driver verifies strict member set",driver.includes('actual != set(control["files"]) | {"control.json"}'));
 ok("Driver revalidates all old copied bytes",driver.includes('old_adapter.make_copy_receipt(old_spec, original_context, old_materials)'));
 ok("Driver rejects preexisting new objects",driver.includes('h.require(not obj.exists(), "New target object must be absent")'));
 ok("Driver validates runtime before native",driver.indexOf("h.validate_runtime(args, control)")<ns);
 ok("Driver retains post-stage snapshots",driver.includes("h.check_snapshots(snapshots)"));
 const state={input,checks,ok,eq,pins,textPin,identity,branch,custodyCommit,custodyPrefix,inputPins,manifest,prior,scope,decoded,texts,filePins,binaryRows,B,packet,run,preflight,get,json,preparedRaw,control,preflightRaw,runControlRaw,candidate,payloadManifest,driver,engine,workflow};
 g3ReviewContext(state);
 g3ReviewModules(state);
 return g3OriginalReport(state);
}

function g3ReviewContext(s){
 const {eq,ok,pins,input,prior,control,texts,filePins,packet,run,preflight,json,identity,branch,candidate,manifest}=s;
 const preparation=json(s.B+"prepare/preparation.json"),preflightResult=json(preflight+"result.json"),runtime=json(s.B+"runtime-receipt.json"),job=json(s.B+"job-outcomes.json");
 const spec=json(packet+"provenance/ACCEPTED_IMPORTS.json"),sourceReceipt=json(packet+"provenance/SOURCE_VALIDATION.json"),context=json(packet+"provenance/ACCEPTED_CONTEXT_VALIDATION.json"),copy=json(packet+"provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json"),inputSpec=json(packet+"provenance/input.json");
 eq("Original preparation status",preparation.status,"EXACT_THREE_TARGETS_FOUR_ENDPOINTS_PREPARED_NO_NATIVE");
 eq("Preparation actual head",preparation.source_commit,identity.head);
 eq("Preparation actual run",preparation.workflow_run,String(identity.run));
 eq("Preparation frozen target order",preparation.modules,prior.module_order);
 eq("Preparation expected prepared-control hash",preparation.control_sha256,prior.prepared_control.sha256);
 eq("Preparation expected actual manifest hash",preparation.payload_manifest_sha256,prior.manifest.sha256);
 eq("Preparation five copied modules",preparation.copied_old_module_count,5);
 eq("Preparation eleven copied files",preparation.copied_old_file_count,11);
 for(const k of ["native_processes","dependency_compilations","dependency_replays","provider_proof_archives_downloaded"])eq("Preparation zero "+k,preparation[k],0);
 eq("Original preflight status",preflightResult.status,"PREPARED_ONLY");
 eq("Preflight did not compile",preflightResult.native_processes,0);
 eq("Preflight did not accept targets",preflightResult.accepted_modules,[]);
 eq("Preflight exact module order",preflightResult.modules,prior.module_order);
 eq("Preflight full endpoint order",preflightResult.endpoints,control.modules.flatMap(x=>x.endpoints));
 eq("Original job schema",job.schema,"p196-mirrored-paired-terminal-original-job-outcomes-v1");
 eq("Original job candidate",job.source_commit,identity.head);
 eq("Original job run",job.workflow_run,String(identity.run));
 eq("Original job attempt",job.workflow_attempt,String(identity.attempt));
 eq("Original job branch",job.branch,branch);
 eq("Original job repository",job.repository,"taco-jpg/p196-algorithm");
 eq("Original successful workflow outcomes",job.outcomes,{PREPARE_OUTCOME:"success",RUNTIME_OUTCOME:"success",NATIVE_OUTCOME:"success"});
 eq("Job recorder made no acceptance claim",job.canonical_acceptance_claimed,false);
 eq("Job recorder ran no publisher",job.publisher_executed,false);
 eq("Job recorder launched no native",job.native_processes_launched_by_this_recorder,0);
 eq("Runtime hydration status",runtime.status,"EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH");
 eq("Runtime exact existing artifact",runtime.artifact_id,17786433755);
 eq("Runtime exact existing run",runtime.workflow_run,51633588102);
 eq("Runtime original archive digest",runtime.artifact_sha256,"5cdf271567c740aad0702542c340688ae79bd38a5b27a5ec5903d9d1a5fc40d8");
 eq("Runtime original bundle digest",runtime.bundle_sha256,"0afe2758510887ad4ed57fbe0e38e7be76732d550f2a0fc3e4ec44f650d87f80");
 eq("Runtime narrow original destination",runtime.destination,"/workspace/scratch/ffba608bf883/native_runtime");
 eq("Runtime manifest retained",runtime.manifest_sha256,control.runtime.manifest_sha256);
 eq("Runtime export receipt retained",runtime.export_receipt_sha256,control.runtime.export_receipt_sha256);
 eq("Runtime exact validated records",runtime.records_verified,5145);
 eq("Runtime exact validated regular files",runtime.regular_files_verified,4672);
 eq("Runtime catalogue failure is preserved",runtime.source_workflow_catalogue_failure_preserved,true);
 eq("Runtime original catalogue outcome",runtime.source_workflow_outcomes.outcomes.CATALOG_OUTCOME,"failure");
 for(const name of ["CHECKER_OUTCOME","MAINTENANCE_OUTCOME","PACKAGE_OUTCOME","SCOPE_OUTCOME","TOOLCHAIN_OUTCOME"])eq("Original runtime tool outcome "+name,runtime.source_workflow_outcomes.outcomes[name],"success");
 for(const name of ["native_processes_launched","runtime_builds","p196_compilations","p196_replays","proof_acceptance_credit"])eq("Hydration no proof action "+name,runtime[name],0);
 eq("Accepted runtime compiler",control.runtime.lean_sha256,"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023");
 eq("Accepted runtime checker",control.runtime.checker_sha256,"4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9");
 eq("Accepted checker commit",control.checker_commit,"e11f65c651edd58d68ba260015d2bfde5102cd7f");
 eq("Accepted Lean toolchain",control.toolchain,"leanprover/lean4:v4.19.0");
 eq("Exact runtime tool receipts",control.runtime.tool_receipt_pins,{compiler_sha256:control.runtime.lean_sha256,checker_sha256:control.runtime.checker_sha256,checker_commit:control.checker_commit,runtime_export_receipt_sha256:control.runtime.export_receipt_sha256,runtime_manifest_sha256:control.runtime.manifest_sha256});
 eq("Actual source validation equals reviewed data",sourceReceipt,prior.actual_source_validation);
 eq("Current source authority module count",sourceReceipt.module_count,3);
 eq("Current full endpoint count",sourceReceipt.full_endpoint_count,4);
 eq("Original and delta source-review count",sourceReceipt.independent_review_record_count,4);
 for(const k of ["native_processes","dependency_compilations","dependency_replays","provider_proof_archives_downloaded"])eq("Source validation zero "+k,sourceReceipt[k],0);
 pins("Actual context raw authority",filePins[packet+"provenance/ACCEPTED_CONTEXT_VALIDATION.json"],prior.accepted_context_pin);
 eq("Actual exact copied receipt equals prior approved receipt",copy,prior.expected_copy_receipt);
 eq("Actual copied receipt file count",copy.copied_file_count,11);
 eq("Actual copy semantic module order",copy.semantic_old_modules,prior.semantic_old_order);
 eq("Actual old context semantic order",context.semantic_old_modules,prior.semantic_old_order);
 eq("Validation-only context modules",context.validation_only_modules,prior.validation_only_modules);
 eq("Source spec old semantic order",spec.semantic_order,prior.semantic_old_order);
 eq("Old-context dependencies exactly preserved",context.dependencies,control.dependencies);
 eq("Accepted import spec identities",spec.dependencies,control.dependencies);
 eq("Accepted import spec runtime",spec.runtime,control.runtime);
 eq("Input semantic order",inputSpec.semantic_old_order,prior.semantic_old_order);
 eq("Input current modules",inputSpec.modules,control.modules);
 eq("Input source origins",inputSpec.source_origins,control.source_origins);
 eq("Input actual branch",inputSpec.expected_branch,branch);
 eq("Input old identities",inputSpec.dependencies,control.dependencies);
 eq("Input runtime identity",inputSpec.runtime,control.runtime);
 for(const k of ["native_processes","dependency_compilations","dependency_replays","provider_original_requests"]){eq("Old context zero "+k,context[k],0);eq("Old copy receipt zero "+k,copy[k],0);}
 eq("Prepared old compilation zero",control.dependency_compilations,0);
 eq("Prepared old replay zero",control.dependency_replays,0);
 const oldFiles=[];
 for(const row of copy.files){
   const name=row.module,suffix=row.suffix,rel="work/"+name.replaceAll(".","/")+suffix,material=context.material[name].material[suffix],identityKey={".lean":"source_sha256",".olean":"object_sha256",".trace":"trace_sha256"}[suffix];
   ok("Copied file has supported suffix "+rel,!!identityKey);
   ok("Copied file is semantic supplier "+rel,prior.semantic_old_order.includes(name));
   eq("Copied file matches original accepted identity "+rel,row.sha256,control.dependencies[name][identityKey]);
   eq("Copied file staged bytes "+rel,control.files[rel].bytes,row.bytes);
   eq("Copied file staged SHA "+rel,control.files[rel].sha256,row.sha256);
   pins("Copied file original Git custody "+rel,g3PinProjection(row),material);
   eq("Copied file context identity "+rel,context.material[name].identity,control.dependencies[name]);
   eq("Accepted import material descriptor "+rel,spec.materials[name].material[suffix],material);
   ok("Old object is absent from exported original bodies "+rel,!Object.keys(filePins).some(p=>p.endsWith("/"+name.replaceAll(".","/")+suffix)));
   oldFiles.push({module:name,suffix,staged_path:rel,identity:g3PinProjection(row),original_material:material});
 }
 eq("Exactly five old sources",oldFiles.filter(x=>x.suffix===".lean").length,5);
 eq("Exactly five old objects",oldFiles.filter(x=>x.suffix===".olean").length,5);
 eq("Exactly one old Foundation trace",oldFiles.filter(x=>x.suffix===".trace").map(x=>x.module),["P196.Foundations.LychrelDigitSums"]);
 eq("Original suffix context remains full three",context.suffix_context.original_module_count,3);
 eq("Original suffix full endpoint context remains six",context.suffix_context.original_endpoint_count,6);
 eq("Original suffix nine stages remain original-only",context.suffix_context.original_native_processes,9);
 eq("Original suffix old context remains four",context.suffix_context.original_old_count,4);
 eq("Only two original suffix modules copied",context.suffix_context.current_copy_modules,prior.semantic_old_order.slice(2,4));
 eq("Suffix prefix validation target preserved",context.suffix_context.validation_only_current_target,"P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming");
 eq("Actual suffix root admission pin",context.suffix_context.root_admission,copy.suffix_root_admission);
 eq("Suffix root admission is genuine accepted record",copy.suffix_root_admission.git_blob,"b58865f218d7e5deb7ec35bba1cdca2bccdb82bb");
 for(const [i,b]of context.suffix_context.bindings.entries()){
   eq("Original suffix ordered index "+i,b.index,i);
   eq("Original suffix retained full2 "+i,b.endpoints.length,2);
   eq("Original suffix retained type examples "+i,b.full_type_examples.length,2);
   eq("Original suffix accepted prefix length "+i,b.original_prior_targets.length,i);
   eq("Original suffix current-copy selection "+i,b.current_copy,i>0);
   for(let j=0;j<i;j++)eq("Original suffix prefix module "+i+"/"+j,b.original_prior_targets[j].module,context.suffix_context.bindings[j].module);
   if(i>0){const pin=control.dependencies[b.module];eq("Suffix supplier exact source "+i,b.source.sha256,pin.source_sha256);eq("Suffix supplier exact object "+i,b.object.sha256,pin.object_sha256);eq("Suffix supplier original result "+i,b.result.sha256,pin.acceptance_result_sha256);eq("Suffix supplier original audit "+i,b.audit.sha256,pin.acceptance_audit_sha256);}
 }
 eq("E17 standalone original full1",context.e17_context.original_endpoint_count,1);
 eq("E17 standalone original one module",context.e17_context.original_module_count,1);
 eq("E17 standalone original three stages",context.e17_context.original_native_processes,3);
 eq("E17 root approval",context.e17_context.accepted_import.root_admission,copy.e17_root_admission);
 eq("E17 later custody retained",context.e17_context.accepted_import.later_root_custody_binding,copy.e17_later_custody_binding);
 eq("E17 original actual source identity",context.e17_context.accepted_import.source.sha256,control.dependencies[prior.semantic_old_order[4]].source_sha256);
 eq("E17 original actual object identity",context.e17_context.accepted_import.object.sha256,control.dependencies[prior.semantic_old_order[4]].object_sha256);
 for(const sub of ["suffix_context","e17_context"])for(const k of ["current_native_processes","current_binary_body_reads","dependency_compilations","dependency_replays","provider_original_requests"])eq("No repeated old action "+sub+"/"+k,context[sub][k],0);
 s.contextEvidence={preparation,preflight:preflightResult,runtime,job,accepted_spec:spec,context,copy,source_validation:sourceReceipt,old_files:oldFiles};
}

function g3ReviewModules(s){
 const {eq,ok,pins,prior,control,texts,filePins,packet,run,get,json,identity,driver}=s;
 const names=prior.module_order,modules=[],stages=[],endpoints=[];
 const sources=names.map(module=>({namespace:module,source:get(run+"work/"+module.replaceAll(".","/")+".lean")}));
 sources.push({namespace:"P196.Direct196Nongrowth.ElevenFiveFourMirroredSeventeenNineIncoming",source:s.input.accepted_e17_source});
 const defs=G3L.definitionMap(sources),available=new Set(prior.semantic_old_order);
 const groups=JSON.parse(/^GROUPS = (.*)$/m.exec(driver)[1]),scopes=JSON.parse(/^SCOPES = (.*)$/m.exec(driver)[1]);
 eq("Actual literal driver module order",JSON.parse(/^MODULES = (.*)$/m.exec(driver)[1]),names);
 eq("Actual literal driver full endpoint counts",JSON.parse(/^COUNTS = (.*)$/m.exec(driver)[1]),[2,1,1]);
 eq("Actual literal driver old module order",JSON.parse(/^OLD_MODULES = (.*)$/m.exec(driver)[1]),prior.semantic_old_order);
 const moduleResults=[];
 for(let i=0;i<names.length;i++){
   const name=names[i],short=name.split(".").pop(),row=control.modules[i],authority=prior.source_authorities.modules[i],folder=run+"modules/"+String(i).padStart(2,"0")+"-"+short+"/";
   const sourcePath=run+"work/"+name.replaceAll(".","/")+".lean",source=get(sourcePath),auditPath=folder+"ImportedAudit.lean",audit=get(auditPath),objectPath=sourcePath.slice(0,-5)+".olean";
   const resultPath=folder+"result.json",result=json(resultPath),depPath=folder+"evidence/dependency-reuse.json",dep=json(depPath),moduleControl=json(folder+"evidence/control.json");
   const sourcePin=filePins[sourcePath],auditPin=filePins[auditPath],objectPin=filePins[objectPath],resultPin=filePins[resultPath];
   pins("Actual source authority "+i,sourcePin,authority.source);
   pins("Actual audit authority "+i,auditPin,authority.audit);
   eq("Original module control is exact frozen row "+i,moduleControl,row);
   eq("Current module row is exact reviewed canonical row "+i,row,authority.canonical_row);
   eq("Preparation source equals executed whole source "+i,get(packet+"work/"+name.replaceAll(".","/")+".lean"),source);
   eq("Preparation audit equals executed whole audit "+i,get(packet+row.audit_path),audit);
   eq("Literal source import list "+i,g3SourceImports(source),row.imports);
   ok("Every actual project import is available before target "+i,row.imports.filter(x=>x.startsWith("P196.")).every(x=>available.has(x)));
   eq("Exact original full audit rendered "+i,g3RenderAudit(row),audit);
   eq("Approved full endpoint table "+i,{module:name,endpoints:row.endpoints,type_examples:row.type_examples},prior.full_endpoint_table[i]);
   eq("Source-local autoImplicit false "+i,/^set_option autoImplicit false$/m.test(source),true);
   eq("Audit-local autoImplicit false "+i,/^set_option autoImplicit false$/m.test(audit),true);
   for(const raw of [source,audit]){
     ok("Exact 4M heartbeat option "+i+(raw===source?"/source":"/audit"),/^set_option maxHeartbeats 4000000$/m.test(raw));
     ok("No proof bypass syntax "+i+(raw===source?"/source":"/audit"),!/\b(sorry|admit|sorryAx|axiom|unsafe|native_decide)\b/.test(G3L.withoutComments(raw)));
   }
   eq("Module pass status "+i,result.status,"STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS");
   eq("Module name "+i,result.module,name);
   eq("Module original candidate "+i,result.source_commit,identity.head);
   eq("Module original run "+i,result.workflow_run,String(identity.run));
   eq("Module source hash "+i,result.source_sha256,sourcePin.sha256);
   eq("Module audit hash "+i,result.audit_sha256,auditPin.sha256);
   eq("Module original object hash "+i,result.object_sha256,objectPin.sha256);
   eq("Module original object size "+i,result.object_bytes,objectPin.bytes);
   eq("Module original prepared control hash "+i,result.control_sha256,prior.prepared_control.sha256);
   eq("Module actual executed driver hash "+i,result.driver_sha256,s.inputPins.candidate_files["paired_terminal_gate.py"].sha256);
   eq("Module literal source packet authority "+i,result.original_source_packet_blob,row.source_origin.packet_blob);
   eq("Module current independent source review "+i,result.independent_source_review_blob,row.source_origin.review_blob);
   eq("Module original plus current source reviews "+i,result.independent_source_review_blobs,row.source_origin.review_blobs);
   eq("Module uses immutable source packet, not invented commit "+i,result.original_source_commit,null);
   eq("Module all intended endpoints "+i,result.endpoints,row.endpoints);
   eq("Module full literal intended types "+i,result.explicit_type_examples,row.type_examples);
   eq("Module full intended type count "+i,result.full_type_examples,[2,1,1][i]);
   eq("Module exactly three new native processes "+i,result.native_processes,3);
   eq("Module zero old compilations "+i,result.dependency_compilations,0);
   eq("Module zero old replays "+i,result.dependency_replays,0);
   eq("Module exact scope "+i,result.scope,scopes[i]);
   eq("Module exact mathematical group "+i,result.mathematical_group,groups[i]);
   eq("Dependency snapshot original five identities "+i,dep.original_dependencies,control.dependencies);
   eq("Dependency snapshot old compilation zero "+i,dep.dependency_compilations,0);
   eq("Dependency snapshot old replay zero "+i,dep.dependency_replays,0);
   const expectedPrior=moduleResults.map(x=>({module:x.result.module,source_sha256:x.result.source_sha256,object_sha256:x.result.object_sha256,result_sha256:x.result_pin.sha256}));
   eq("Dependency exact ordered accepted current prefix "+i,dep.accepted_prior_targets,expectedPrior);
   eq("Actual native stage count "+i,result.records.length,3);
   const pub=G3L.publicParts(source);
   eq("Actual source all public endpoint names "+i,Object.keys(pub),row.endpoints.map(n=>n.split(".").pop()));
   const sourcePrints=[...G3L.withoutComments(source).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
   ok("Actual source namespace "+i,source.includes("namespace "+name+"\n"));eq("Actual source prints exact endpoints "+i,sourcePrints.map(n=>n.includes(".")?n:name+"."+n),row.endpoints);
   const auditPrints=[...G3L.withoutComments(audit).matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1].trim());
   eq("Actual audit prints exact endpoints "+i,auditPrints,row.endpoints);

   for(let j=0;j<row.endpoints.length;j++){
     const endpoint=row.endpoints[j],p=pub[endpoint.split(".").pop()],a=G3L.auditParts(row.type_examples[j]),count=[[12,20],[14],[12]][i][j];
     eq("Endpoint complete source argument count "+endpoint,p.binders.length,count);
     eq("Endpoint complete audit argument count "+endpoint,a.binders.length,count);
     eq("Endpoint exact ordered argument names "+endpoint,p.binders.map(x=>x[0]),a.binders.map(x=>x[0]));
     for(let k=0;k<p.binders.length;k++){
       const pn=G3L.normal(p.binders[k][1],defs),an=G3L.normal(a.binders[k][1],defs);
       eq("Endpoint complete normalized binder "+endpoint+"/"+k+"/"+p.binders[k][0],pn,an);
     }
     const normalizedGoal=G3L.normal(p.goal,defs),normalizedAudit=G3L.normal(a.goal,defs);
     eq("Endpoint whole expanded goal equals literal audit "+endpoint,normalizedGoal,normalizedAudit);
     ok("Audit proof applies exact endpoint "+endpoint,a.proof.includes(endpoint+" "));
     eq("Audit proof has no unproved result "+endpoint,/\b(sorry|admit|sorryAx)\b/.test(a.proof),false);
     const expectedAxioms=i===0&&j===0?["propext","Quot.sound"]:["propext","Classical.choice","Quot.sound"];
     eq("Endpoint exact standard logical axiom set "+endpoint,result.axioms[endpoint],expectedAxioms);
     endpoints.push({index:endpoints.length,module_index:i,module:name,endpoint,argument_count:count,public_header:p.header,expanded_type_example:row.type_examples[j],expanded_type_pin:G3H.pinText(row.type_examples[j]),normalized_type_sha256:G3H.pinText(JSON.stringify(normalizedGoal)).sha256,axioms:expectedAxioms,source:sourcePin,audit:auditPin,object:objectPin,result:resultPin});
   }
   eq("Result contains no extra axiom endpoint "+i,Object.keys(result.axioms),row.endpoints);
   const compileAxioms=g3ParseAxioms(get(folder+"evidence/compile.log")),auditAxioms=g3ParseAxioms(get(folder+"evidence/audit.log"));
   eq("Actual compilation axiom output exact "+i,compileAxioms,result.axioms);
   eq("Actual imported full-audit axiom output exact "+i,auditAxioms,result.axioms);
   eq("Exact same-object replay output "+i,get(folder+"evidence/replay.log"),"replaying "+name+"\n");
   const work="/home/runner/work/_temp/"+run+"work",absSource="/home/runner/work/_temp/"+sourcePath,absObject="/home/runner/work/_temp/"+objectPath,absAudit="/home/runner/work/_temp/"+auditPath;
   const compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean",checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker";
   const commands={compile:[compiler,"-DwarningAsError=true","-j1","-o",absObject,absSource],replay:[checker,"-v",name],audit:[compiler,"-DwarningAsError=true","-j1",absAudit]};
   for(let j=0;j<3;j++){
     const stage=["compile","replay","audit"][j],recordPath=folder+"evidence/"+stage+".json",logPath=folder+"evidence/"+stage+".log",record=json(recordPath);
     eq("Original stage record embedded unchanged "+i+"/"+stage,record,result.records[j]);
     eq("Original stage order "+i+"/"+stage,record.stage,stage);
     eq("Actual original command "+i+"/"+stage,record.command,commands[stage]);
     eq("Actual original working directory "+i+"/"+stage,record.cwd,work);
     eq("Actual original LEAN_PATH "+i+"/"+stage,record.LEAN_PATH,work);
     eq("Actual original thread policy "+i+"/"+stage,record.LEAN_NUM_THREADS,"1");
     eq("Actual original fixed limits "+i+"/"+stage,record.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200});
     eq("Actual original stage source "+i+"/"+stage,record.source_sha256,sourcePin.sha256);
     eq("Actual original stage audit "+i+"/"+stage,record.audit_source_sha256,auditPin.sha256);
     eq("Actual original stage dependency snapshot "+i+"/"+stage,record.dependency_reuse_sha256,filePins[depPath].sha256);
     eq("Actual original stage status "+i+"/"+stage,record.status,"PASS");
     eq("Actual original stage exit code "+i+"/"+stage,record.exit_code,0);
     ok("Actual original stage elapsed bound "+i+"/"+stage,typeof record.seconds==="number"&&record.seconds>=0&&record.seconds<1200,{seconds:record.seconds});
     eq("Actual original stage log hash "+i+"/"+stage,record.log_sha256,filePins[logPath].sha256);
     eq("Actual original stage object hash "+i+"/"+stage,record.object_sha256,objectPin.sha256);
     eq("Actual original stage object size "+i+"/"+stage,record.object_bytes,objectPin.bytes);
     if(j===0)eq("Compile has no preexisting input object "+i,Object.hasOwn(record,"input_object_sha256"),false);
     else eq("Replay and audit read the same compiled object "+i+"/"+stage,record.input_object_sha256,objectPin.sha256);
     eq("Actual argv does not fabricate autoImplicit flag "+i+"/"+stage,record.command.includes("-DautoImplicit=false"),false);
     stages.push({index:stages.length,module_index:i,module:name,stage,record_path:recordPath,record_pin:filePins[recordPath],log_path:logPath,log_pin:filePins[logPath],record});
   }
   moduleResults.push({index:i,module:name,source_path:sourcePath,source:sourcePin,audit_path:auditPath,audit:auditPin,object_path:objectPath,object:objectPin,result_path:resultPath,result_pin:resultPin,result,dependency_snapshot:{path:depPath,pin:filePins[depPath],value:dep},prior_targets:expectedPrior,source_origin:row.source_origin,trace:{path:objectPath.slice(0,-6)+".trace",status:"ABSENT"}});
   available.add(name);
 }
 eq("Total distinct current full endpoints",new Set(endpoints.map(x=>x.endpoint)).size,4);
 eq("All nine original native records",stages.length,9);
 eq("Exactly eight semantic modules available after success",available.size,8);
 const aggregate=json(run+"result.json"),progress=json(run+"progress.json");
 eq("Aggregate original all-module success",aggregate.status,"THREE_MODULES_FOUR_ENDPOINTS_PASS");
 eq("Aggregate original head",aggregate.source_commit,identity.head);
 eq("Aggregate original run",aggregate.workflow_run,String(identity.run));
 eq("Aggregate full endpoint total",aggregate.endpoints.length,4);eq("Aggregate full endpoint order",aggregate.endpoints,endpoints.map(x=>x.endpoint));
 eq("Aggregate exact original stage total",aggregate.native_processes,9);
 eq("Aggregate zero old compiles",aggregate.dependency_compilations,0);
 eq("Aggregate zero old replays",aggregate.dependency_replays,0);
 eq("Aggregate exact three groups",aggregate.endpoint_groups,Object.fromEntries(groups.map((g,i)=>[g,control.modules[i].endpoints])));
 eq("Aggregate accepted entry count",aggregate.accepted_modules.length,3);
 for(let i=0;i<3;i++){const a=aggregate.accepted_modules[i],r=moduleResults[i];eq("Aggregate original result whole fields "+i,Object.fromEntries(Object.entries(a).filter(([k])=>!["result_path","result_sha256"].includes(k))),r.result);eq("Aggregate original result hash "+i,a.result_sha256,r.result_pin.sha256);eq("Aggregate original result path "+i,a.result_path,r.result_path.slice(run.length));}
 eq("Final original progress status",progress.status,"ALL_MODULES_ACCEPTED");
 eq("Final original progress no remaining target",progress.next_module,null);
 eq("Final original progress stage count",progress.native_processes,9);
 eq("Final original progress complete result prefix",progress.accepted_modules,aggregate.accepted_modules);
 s.modules=moduleResults;s.stages=stages;s.endpoints=endpoints;s.aggregate=aggregate;s.progress=progress;
}

function g3OriginalReport(s){
 const findings=[
  "This is an independent review of the saved original execution, not a new proof run or a new controller authorship claim.",
  "The original identity is candidate 799911bc97ea9d428eddb8b3d1d2a620ed9ce867, run 51990563882, job 160747577507, attempt 1.",
  "Root acquired the original job log exactly once and saved it before decoding. This review reads that immutable Git log; it makes zero provider-original calls.",
  "The unchanged saved decoder is executed with byte-equivalent Uint8Array SHA callbacks. Its 854 checks, 264 frames, 60 exact members and three explicit absent traces are reproduced.",
  "All three original object bodies are fully reconstructed from the saved original base64 chunks and independently hashed as bytes, including their complete Git blob identities. No object is compiled, replayed or recomputed by this review.",
  "No old accepted object or source body is exported by this console format. Their reuse is bound through exact prior approvals, original context/copy receipts, prepared hashes and the actual byte-verifying hosted gate.",
  "The seven critical candidate files were actually fetched whole at the original candidate and match the reviewed execution control, helper, preparer, runtime, exporter, manifest and workflow pins.",
  "The prepared control is the original 55475-byte UTF-8 representation. Preflight and run controls are the same JSON values serialized as 57569-byte ASCII-escaped copies. Raw-byte equality between those encodings is neither claimed nor required.",
  "Each module result binds the prepared-control SHA256, while its evidence/control.json binds the exact current module row.",
  "The current source authority is final packet 3599425065f6e3dd800906564569e9830c2bf404 with the genuine original and R1 delta reviews. The prior failed first-exit source is not substituted as current.",
  "All source and audit bytes match the full independent controller review; the two untouched later sources and their reviewed authorities remain exact.",
  "The four literal intended type examples are reconstructed into the entire original audits. Public headers, every binder and the whole expanded goal are independently compared, including the accepted E17 predicate definition.",
  "Endpoint counts are exactly 2, 1 and 1; public argument counts are exactly 12, 20, 14 and 12. No shortened endpoint contract is used.",
  "All nine original stage receipts are exact: one compile, one replay of that same object and one complete imported-type/axiom audit per module.",
  "Compilation has no preexisting input object. Replay and audit record the same complete original object hash, and all three stage records bind the same source, audit and dependency snapshot.",
  "Every original argv, cwd, LEAN_PATH, thread setting, 8 GiB memory cap and 1200-second CPU/wall caps matches the unchanged gate. No retry or raised limit is used.",
  "autoImplicit=false is a source-local and audit-local setting. The actual recorded argv does not contain a separate -DautoImplicit=false flag.",
  "All compilation and imported-audit outputs contain exactly the intended axiom queries. The room endpoint uses propext and Quot.sound; the other three endpoints additionally use Classical.choice. No sorryAx or extra axiom is accepted.",
  "Old semantic scope is exactly Foundation, Inlet, FourNine, SevenFive and E17, copied as eleven pinned source/object/trace files with zero old native stages.",
  "The original suffix-three context and accepted prefixes remain complete. QNine, MirroredNext and EightOne are validation-only context modules, not additional semantic targets or new proof stages.",
  "The accepted current-target prefix is preserved in order: empty for FirstExit, FirstExit for TerminalRows, and both earlier successes for PairedTerminal. Every prefix result/source/object hash matches its actual original bytes.",
  "The runtime is the exact pre-existing artifact 17786433755 and unchanged accepted compiler/checker. Its old catalogue failure is retained as a runtime-custody fact, with no proof acceptance credit.",
  "The aggregate and final progress contain all three completed results, four endpoints and nine new stages, with zero old compilations and replays.",
  "This PASS supports Root's separate final admission of the three original modules. The reviewer performs no acceptance registry, candidate, ref, provider, native or main-branch action."
 ];
 return {
  schema:"p196-generic3-r1-independent-original-acceptance-review-v1",
  status:"PASS_INDEPENDENT_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL_TYPE_AXIOM_AUDIT_PENDING_ROOT_ADMISSION",
  reviewer:"/root/verification_route",execution_owner_and_original_collector:"/root",
  original_identity:s.identity,original_branch:s.branch,custody_commit:s.custodyCommit,custody_prefix:s.custodyPrefix,
  scope:s.scope,check_count:s.checks.length,checks:s.checks,decoder_check_count:s.decoded.checks,combined_executed_check_count:s.checks.length+s.decoded.checks,
  finding_count:findings.length,findings,inputs:s.inputPins,
  source_authorities:s.prior.source_authorities,
  prior_independent_controller_review:{...s.inputPins.controller_review,checks:7012,rejected_negative_cases:25,findings:24},
  original_custody:{manifest:s.inputPins.custody_manifest,raw_log:s.inputPins.original_log,decoder:{bytes:14409,sha256:"2e8e16dcc16f1295313fa96dd1b538613417c186fc5caa1c29f2c2741ce37b29",git_blob:"f3442834a216ef7028df4778d76ce47e95343591"},frame_count:s.decoded.frame_count,exact_file_count:60,text_file_count:57,new_object_count:3,explicit_absent_trace_count:3,total_decoded_bytes:s.decoded.footer.exported_raw_bytes,original_allowance:s.manifest.original_allowance,original_spent:s.manifest.original_spent,original_files:s.filePins,absent:s.decoded.statuses,export_header:s.decoded.header,export_footer:s.decoded.footer},
  prepared_control:{...s.filePins[s.packet+"control.json"],json_values_equal_run:true,json_values_equal_preflight:true},
  run_control:{...s.filePins[s.run+"control.json"],encoding:"ASCII_ESCAPED_JSON",raw_equal_prepared:false},
  prepared_file_pins:s.control.files,original_dependencies:s.control.dependencies,
  semantic_old_order:s.prior.semantic_old_order,validation_only_modules:s.prior.validation_only_modules,
  original_context:s.contextEvidence,modules:s.modules,full_endpoint_table:s.endpoints,original_stage_table:s.stages,
  aggregate_result:{pin:s.filePins[s.run+"result.json"],value:s.aggregate},
  original_progress:{pin:s.filePins[s.run+"progress.json"],value:s.progress},
  preserved_original_failure:s.prior.original_failure,
  native_block:s.prior.native_block,run_stage:s.prior.run_stage,
  reviewer_execution:{runtime:"Cloud JavaScript",host_python_runs:0,lean_runs:0,checker_object_replays:0,old_binary_body_reads:0,provider_original_requests:0,ref_writes:0,candidate_creation:0,registry_writes:0,current_new_binary_hashes_from_saved_log:3},
  check_evidence_format:"Large equal structures are represented by full canonical JSON byte/SHA/Git pins; complete original results, stage records, context and expanded endpoint contracts remain embedded below the checks.",
  reviewer_harness_history:G3_REVIEWER_HISTORY,
  root_final_admission_required:true,root_activation_required:false,payload_corrections_required:false,P196:"UNDECIDED"
 };
}

const G3_INPUT_BINDINGS=[
  {
    "field": "original_log",
    "pin": {
      "bytes": 4197087,
      "sha256": "63f7caa75d58c15430fe50a972f4b84b5c67a5913ffd05aaad2d1749a1480864",
      "git_blob": "4f0a87e29cd5ffadde21b3b9c581700c45f34dcf"
    }
  },
  {
    "field": "custody_manifest",
    "pin": {
      "bytes": 18381,
      "sha256": "e929b52986d1bcfa0963e273815c9b05a802a54693f550c46234ca262348c3dd",
      "git_blob": "09b2fcfc7cde13244bc372d5d77909b697d8656b"
    }
  },
  {
    "field": "controller_review",
    "pin": {
      "bytes": 2591695,
      "sha256": "0b4d3fc0ca116a07e140300d17b717804cd0d6c52ae576f074c5fe7f9f76c341",
      "git_blob": "32452a9dc6f8093a1aa0d6908c42da091c7e09e4"
    }
  },
  {
    "field": "accepted_e17_source",
    "pin": {
      "bytes": 16201,
      "sha256": "67ca36e5a9293f0ef8c6b9b9dbd905bb3f7b0df01425234ea2d8e406287227bc",
      "git_blob": "1759466e0858008f23e6d2e4315880c19ca0e60d"
    }
  },
  {
    "field": "candidate_files",
    "key": "paired_terminal_gate.py",
    "pin": {
      "bytes": 22311,
      "sha256": "367c6ad3b0c7e429ab57491f8f26d68cc2b5baab4063e30936b9bf99ec78914b",
      "git_blob": "3253c522e167600983f5ce5a6ac2bf7ed87efe66"
    },
    "actual_readback_ref": "799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
    "actual_readback_path": "research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224/paired_terminal_gate.py"
  },
  {
    "field": "candidate_files",
    "key": "successor_gate.py",
    "pin": {
      "bytes": 29007,
      "sha256": "a886eb2ec4935460c3bef58971f466972548f29e098674d35d2570b0a880b7c6",
      "git_blob": "1168180f307e7f4dd05e81a8a07198923e75fbac"
    },
    "actual_readback_ref": "799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
    "actual_readback_path": "research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224/successor_gate.py"
  },
  {
    "field": "candidate_files",
    "key": "consumer_runtime_hydrate.py",
    "pin": {
      "bytes": 10813,
      "sha256": "801f30263b990f5135886bec4e8a0e36933c9aebaa37c5d94504869050495867",
      "git_blob": "c8523ab3ec2d26bc584ef08ac2f0432c52f46970"
    },
    "actual_readback_ref": "799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
    "actual_readback_path": "research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224/consumer_runtime_hydrate.py"
  },
  {
    "field": "candidate_files",
    "key": "prepare_paired_terminal.py",
    "pin": {
      "bytes": 13006,
      "sha256": "00957ca787966649a4654d30d76fdcc196c3ac6713c897c13cd64c61678a084b",
      "git_blob": "4c208e1be2ff0f29ee34b2fbb48384c2c06269b0"
    },
    "actual_readback_ref": "799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
    "actual_readback_path": "research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224/prepare_paired_terminal.py"
  },
  {
    "field": "candidate_files",
    "key": "export_console_evidence.py",
    "pin": {
      "bytes": 12571,
      "sha256": "2d4a402d3872da3887def5d87bb5796892932e16c2e36becf8bd03758540e2be",
      "git_blob": "aab6d31ddd67bb7fdd4174b57da2022713e31348"
    },
    "actual_readback_ref": "799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
    "actual_readback_path": "research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224/export_console_evidence.py"
  },
  {
    "field": "candidate_files",
    "key": "workflow",
    "pin": {
      "bytes": 5131,
      "sha256": "712b107db8af95ef8d1d23ce04ae90eaf31d572b797f1b1d7e6b9a1b42142c8c",
      "git_blob": "2694700419145e4b267f1ef7e7e5f8949d1de55a"
    },
    "actual_readback_ref": "799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
    "actual_readback_path": ".github/workflows/serotine91-mirrored-paired-terminal-r1.yml"
  },
  {
    "field": "candidate_files",
    "key": "payload_manifest.json",
    "pin": {
      "bytes": 132478,
      "sha256": "d111423c09ba153029c70bcee94cf28e897d884cada809738c3e7b07ee6a8cee",
      "git_blob": "75e5c36a1b25244c2ea044ff4eb7866add98141e"
    },
    "actual_readback_ref": "799911bc97ea9d428eddb8b3d1d2a620ed9ce867",
    "actual_readback_path": "research/checkpoints/serotine91-mirrored-paired-terminal-r1-verification-20261224/payload_manifest.json"
  }
];

function assembleGeneric3OriginalInput(rawByGitBlob){
 const result={};
 for(const row of G3_INPUT_BINDINGS){const raw=rawByGitBlob[row.pin.git_blob];if(typeof raw!=="string")throw Error("Missing exact input "+row.pin.git_blob);if(!g3Equal(G3H.pinText(raw),row.pin))throw Error("Changed exact input "+row.pin.git_blob);if(row.field==="candidate_files"){result.candidate_files??={};result.candidate_files[row.key]=raw;}else result[row.field]=raw;}
 return result;
}
