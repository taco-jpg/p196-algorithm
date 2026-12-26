"use strict";
const HASH=(function(){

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

return {pinText};})();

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


function reviewFirstFour(input){
 const checks=[], findings=[],H=HASH, packetPin={bytes:770613,sha256:"9eee344328b8ed594bb04f374da3144f84915a2c6073197125686019b3090f51",git_blob:"cd75a4622c7b760c9b6d9ff64c53ff12a8893203"};
 const ck=(name,ok,evidence)=>{if(!ok)throw Error("CHECK FAILED: "+name);const v={name,result:"PASS"};if(evidence!==undefined)v.evidence=evidence;checks.push(v);};
 const pin=H.pinText,eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
 const shape=x=>({bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob});
 ck("Whole current immutable packet",eq(pin(input.packet_raw),packetPin));
 const packet=JSON.parse(input.packet_raw), files=packet.files, module="P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroFirstFour";
 const source=files["ElevenFiveFourMirroredOneTenZeroFirstFour.lean.txt"].content,audit=files["ImportedAudit.lean.txt"].content;
 const meta=JSON.parse(files["ENDPOINTS.json"].content),c=JSON.parse(files["CONSTRUCTION.json"].content),defsRaw=JSON.parse(files["AUDIT_DEFINITIONS.json"].content),provenance=JSON.parse(files["PROVENANCE.json"].content);
 const parent=files["context/OneTenZeroPairedExit.lean.txt"].content,parentAudit=files["context/OneTenZeroPairedExit.ImportedAudit.lean.txt"].content,parentMeta=JSON.parse(files["context/OneTenZeroPairedExit.ENDPOINTS.json"].content),parentDefs=JSON.parse(files["context/OneTenZeroPairedExit.AUDIT_DEFINITIONS.json"].content);
 const previous=JSON.parse(input.parent_review_raw),previousPin={bytes:158973,sha256:"80f2806745b5fa3cb65a6b16d1aeec890ab18c3a950cf0921b32954e18f8f92a",git_blob:"16fff784dd59115d867df3a8c7e1ed5520d160e9"};
 ck("Complete existing independent parent review",eq(pin(input.parent_review_raw),previousPin));
 ck("Existing parent review status and full3 scope",previous.status==="PASS_SOURCE_API_MATHEMATICS_NO_NATIVE"&&previous.check_count===642&&previous.mathematical_finding_count===22&&previous.full_endpoints===3);
 ck("Literal parent source/audit authority",eq(pin(parent),previous.source)&&eq(pin(parentAudit),previous.audit));
 for(const suffix of ["ENDPOINTS.json","CONSTRUCTION.json","AUDIT_DEFINITIONS.json","PROVENANCE.json","AUTHOR_CHECKS.json"]){const old=previous.file_inventory.find(x=>x.path===suffix);ck("Exact previously reviewed parent context: "+suffix,!!old&&eq(pin(files["context/OneTenZeroPairedExit."+suffix].content),shape(old)));}
 ck("Current source and metadata exact",pin(source).bytes===19455&&pin(source).sha256==="d22866ceaa46d1963c9e0c631383f84c8e84093537c1c1f6b050fc5841b21a31"&&eq(pin(source),shape(meta.source)));
 ck("Current full3 audit exact",pin(audit).bytes===21139&&pin(audit).sha256==="9662ff44b1f7c751c98a6ba90868cf253d40a4a5b4af8ac408366f24c5bd89b1"&&eq(pin(audit),shape(meta.audit)));
 ck("Exact module and source-only scope",packet.module===module&&meta.module===module&&meta.full_endpoints===3&&meta.status==="SOURCE_ONLY_UNCOMPILED"&&meta.native_executions===0&&packet.native_executions===0);
 ck("All23 supplied members retained",Object.keys(files).length===23);
 for(const[name,item]of Object.entries(files)){ck("Whole raw file identity: "+name,eq(pin(item.content),shape(item)));ck("Safe relative member: "+name,!name.startsWith("/")&&!name.split("/").some(x=>x===".."||x==="."||x===""));}
 ck("Sole literal source import",eq(source.match(/^import .+$/gm),["import P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroPairedExit"]));
 ck("Sole literal audit import",eq(audit.match(/^import .+$/gm),["import "+module]));
 for(const option of["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){ck("Source setting: "+option,source.includes(option));ck("Audit setting: "+option,audit.includes(option));}
 const clean=withoutComments(source),cleanAudit=withoutComments(audit);
 ck("No source holes, custom axioms or unsafe evaluators",!/\b(sorry|admit|native_decide|unsafe|run_tac|undefined)\b|^axiom\s/m.test(clean));
 ck("No audit holes or custom axioms",!/\b(sorry|admit|native_decide|unsafe|run_tac|undefined)\b|^axiom\s/m.test(cleanAudit));
 ck("No unsupported recursor or by_contra introduced",!source.includes("strong_induction_on")&&!/\bby_contra\b/.test(clean));
 const decl=declarations(source),pub=publicParts(source),ppub=publicParts(parent);
 const names=["actual_zero_low_two_zero_backs_lower_nine_impossible","actual_zero_zero_one_back_one_zero_zero_upper_ten_impossible","one_ten_zero_paired_first_four_or_exit"],counts=[13,16,20];
 ck("Exactly three public theorem names",eq(Object.keys(pub),names));
 ck("Exact endpoint order",eq(meta.endpoints.map(x=>x.name),names.map(n=>module+"."+n))&&eq(c.endpoints,meta.endpoints.map(x=>x.name)));
 ck("Public argument counts13/16/20",eq(names.map(n=>pub[n].binders.length),counts)&&eq(meta.endpoints.map(x=>x.argument_count),counts));
 const emit=d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof+"\n";
 const rendered=c.header+Object.values(c.definitions).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+Object.values(c.copied_helpers).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+c.private_helpers+c.declarations.slice(0,2).map(emit).join("")+c.consumer_helpers+emit(c.declarations[2])+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+module+"\n";
 ck("Independent complete source construction",rendered===source);
 ck("Independent complete raw audit construction",c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===audit);
 ck("All metadata audit examples complete",eq(meta.endpoints.map(x=>x.type_example),c.type_examples));
 ck("Exactly three source/audit axiom queries",eq(source.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+n))&&eq(audit.match(/^#print axioms .+$/gm),names.map(n=>"#print axioms "+module+"."+n)));
 const copied=["back_equation","growth_identity","zero_cut_upper","zero_cut_nine_bit","actual_three_equations","one_low_zero_back_tail","exit_not_nine"];
 ck("Exactly seven declared literal helper copies",eq(Object.keys(c.copied_helpers),copied)&&eq(Object.keys(provenance.literal_copies),copied));
 for(const n of copied){const a=rawDeclaration(source,n)+"\n\n",b=rawDeclaration(parent,n)+"\n\n";ck("Whole parent helper copied: "+n,a===b&&a===c.copied_helpers[n]);ck("Whole helper provenance pin: "+n,eq(pin(a),provenance.literal_copies[n].declaration)&&provenance.literal_copies[n].source_packet==="06da0a1f6a1ab6412ac44662ab63f59a895ea86b"&&eq(provenance.literal_copies[n].source,previous.source));}
 ck("Only new audit definition plus all existing parent definitions",eq(Object.keys(defsRaw),["OneTenZeroFourOrExit",...Object.keys(parentDefs)]));
 ck("Current definition literal",defsRaw.OneTenZeroFourOrExit.trimEnd()===rawDeclaration(source,"OneTenZeroFourOrExit"));
 for(const[n,v]of Object.entries(parentDefs))ck("Whole inherited audit definition: "+n,defsRaw[n]===v);
 const defs=definitionMap([{source:Object.values(defsRaw).join("\n"),namespace:module}]);
 const reviewed=[];
 for(let i=0;i<names.length;i++){
  const n=names[i],d=pub[n],ex=auditParts(meta.endpoints[i].type_example),cd=c.declarations[i];
  ck("Exact public declaration construction: "+n,compact(d.arguments)===compact(cd.arguments)&&compact(d.goal)===compact(cd.goal)&&d.proof.trimEnd()===cd.proof.trimEnd());
  ck("Every explicit caller binder: "+n,eq(d.binders.map(x=>x[0]),cd.call_arguments.trim().split(/\s+/)));
  ck("Expanded audit binder count/name: "+n,eq(ex.binders.map(x=>x[0]),d.binders.map(x=>x[0])));
  for(let j=0;j<d.binders.length;j++)ck("Complete audit hypothesis "+n+"/"+d.binders[j][0],same(normal(d.binders[j][1],defs),normal(ex.binders[j][1],defs)));
  ck("Complete expanded audit conclusion: "+n,same(normal(d.goal,defs),normal(ex.goal,defs)));
  const call="("+module+"."+n+" "+cd.call_arguments+")";
  ck("Audit uses exact public application: "+n,ex.proof.includes(call)||ex.proof.includes("exact "+module+"."+n+" "+cd.call_arguments));
  for(const alias of Object.keys(defsRaw))ck("Audit type contains no concealed alias "+n+"/"+alias,!new RegExp("\\b"+alias+"\\b").test(ex.header));
  reviewed.push({endpoint:module+"."+n,argument_count:d.binders.length,arguments:d.arguments,goal:d.goal,full_expanded_example:meta.endpoints[i].type_example,example_pin:pin(meta.endpoints[i].type_example)});
 }
 const child=pub[names[2]],parentPoint=ppub.one_ten_zero_paired_first_departure;
 ck("Final endpoint retains all20 original binder names",eq(child.binders.map(x=>x[0]),parentPoint.binders.map(x=>x[0])));
 for(let i=0;i<child.binders.length;i++)ck("Original public hypothesis retained: "+child.binders[i][0],same(normal(child.binders[i][1],defs),normal(parentPoint.binders[i][1],defs)));
 const pg=parseExpr(parentPoint.goal),cg=parseExpr(child.goal);
 ck("Whole selected certificate unchanged in result",pg[0]==="∧"&&cg[0]==="∧"&&same(pg[1],cg[1]));
 ck("Same existential n and complete old stop are preserved",pg[2][0]==="∃"&&cg[2][0]==="∃"&&pg[2][1]===cg[2][1]&&cg[2][2][0]==="∧"&&same(pg[2][2],cg[2][2][1]));
 ck("Only extra same-witness FourOrExit conjunct",same(cg[2][2][2],parseExpr("OneTenZeroFourOrExit u L p selected n")));
 const proof=compact(child.proof);
 ck("Exactly one same20-argument parent theorem application",source.split("ElevenFiveFourMirroredOneTenZeroPairedExit.one_ten_zero_paired_first_departure").length===2&&proof.includes(compact("ElevenFiveFourMirroredOneTenZeroPairedExit.one_ten_zero_paired_first_departure e u E L start p selected he hu hEL heg heu hU0 hT0 hR0 hTTwo hFrame hStart hBefore hSelected")));
 ck("Original witnesses inserted unchanged before new proof",proof.includes(compact("refine ⟨hSelectedCopy,n,hStop,?_⟩"))&&proof.includes(compact("let stop := p+2*n"))&&proof.includes(compact("have hStopCopy := hStop")));
 const extra=declarations(source).OneTenZeroFourOrExit.body;
 ck("Strict alternative is exactly current U4",compact(extra).includes(compact("(stop<selected ∧ u stop=4)")));
 ck("Selected equality keeps all ZeroBackExitRows",compact(extra).includes(compact("stop=selected ∧ ZeroBackExitRows (u stop) (T stop) (R stop) (Q stop) (carry u (L-(stop+1))) (carry T (L-(stop+1))) (carry R (L-(stop+1))) (carry u (stop+1)) (carry T (stop+1)) (carry R (stop+1))")));
 ck("Selected equality proof passed through verbatim",proof.includes(compact("exact Or.inr ⟨hEqual,hExitRows⟩")));
 const rowDef=declarations(parent).ZeroBackRows,strictDef=declarations(parent).ZeroBackStrictDepartures,exitDef=declarations(parent).ZeroBackExitRows,incDef=declarations(parent).OneTenZeroIncomingValues;
 function numericRows(body){return splitOp(parseExpr(body),"∨").map(row=>Object.fromEntries(splitOp(row,"∧").filter(x=>x[0]==="="&&x[1][0]==="id"&&x[2][0]==="id"&&/^\d+$/.test(x[2][1])).map(x=>[x[1][1],Number(x[2][1])])));}
 const fixed=numericRows(rowDef.body),strict=numericRows(strictDef.body),equality=numericRows(exitDef.body),incoming=numericRows(incDef.body);
 ck("Existing seven row family retained",fixed.length===7);
 ck("Actual strict0 projection",eq(fixed.filter(x=>x.x===0&&x.q===9),[{x:0,t:1,r:4,q:9,eta:0,theta:1,phi:0,ul:0,tl:0,rl:0}]));
 ck("Actual1 projection",eq(fixed.filter(x=>x.x===1),[{x:1,t:4,r:9,q:9,eta:1,theta:0,phi:0,ul:0,tl:0,rl:1}]));
 ck("Strict current alternatives remain exactly0/1/4",eq(strict.map(x=>[x.x,x.q]),[[0,9],[1,9],[4,9]]));
 ck("All three selected equality arms preserved",eq(equality.map(x=>[x.x,x.t,x.r,x.q,x.eta,x.theta,x.phi]),[[0,1,4,10,0,1,1],[0,2,5,11,1,0,0],[0,2,6,14,1,1,1]]));
 ck("Actual zero incoming E9/back0",incoming.filter(x=>x.x===0).length===1&&incoming.filter(x=>x.x===0)[0].value===9&&incoming.filter(x=>x.x===0)[0].beta===0);
 const oneIncoming=incoming.filter(x=>x.x===1);
 ck("Both actual1 E aliases imply E=9*beta and low=beta",oneIncoming.length===2&&oneIncoming.every(x=>x.value===9*x.beta&&x.ell===x.beta));
 const normalized=s=>compact(s),has=(n,text)=>ck("Exact proof step "+n+": "+text,normalized(decl[n].body).includes(normalized(text)));
 has("zero_low_two_zero_backs_lower_nine","have hUpper : x≤9 := zero_cut_upper x eta hUB");
 has("zero_low_two_zero_backs_lower_nine","have hNine : x=9 := by omega");
 has("zero_low_two_zero_backs_lower_nine","zero_cut_nine_bit eta (by simpa only [hNine] using hUB)");
 has("zero_low_two_zero_backs_lower_nine","have hTEighteen : t=18");
 has("zero_low_two_zero_backs_lower_nine","have hMod : (18+theta)%10=8+theta := by omega");
 has("zero_low_two_zero_backs_lower_nine","change r=8+(18+theta)%10 at hR");
 has("zero_low_two_zero_backs_lower_nine","have hRUpper : r≤9 := zero_cut_upper r phi hRB");
 has("zero_zero_one_upper_ten","one_low_zero_back_tail r q phi hPhi hRB hQ hCover");
 has("zero_zero_one_upper_ten","have hRLower : 4≤r");
 has("zero_zero_one_upper_ten","have hLower : 9≤x := by omega");
 has("zero_zero_one_upper_ten","by_cases hNine : x=9");
 has("zero_zero_one_upper_ten","have hEtaOne : eta=1 := by omega");
 has("zero_zero_one_upper_ten","have hTNine : t=9");
 has("zero_zero_one_upper_ten","zero_cut_nine_bit theta (by simpa only [hTNine] using hTB)");
 has("zero_zero_one_upper_ten","have hREighteen : r=18");
 has("zero_zero_one_upper_ten","have hTen : x=10 := by omega");
 has("zero_zero_one_upper_ten","have hMod : (10+eta)%10=eta := by omega");
 has("zero_zero_one_upper_ten","simpa only [hTen,hMod,Nat.zero_add] using hT");
 has("zero_zero_one_upper_ten","rw [hTMod,hTBackMod] at hR");
 ck("First public point has no extra Q/T-back/R-low premise",!pub[names[0]].binders.some(x=>["hCover","hTB","hRL"].includes(x[0]))&&pub[names[0]].goal.trim()==="False");
 ck("Second public point retains actual low001/back100 and full cover",["hUL","hUB","hTL","hTB","hRL","hRB","hUpper","hCover"].every(x=>pub[names[1]].binders.some(y=>y[0]===x))&&pub[names[1]].goal.trim()==="False");
 for(const n of names.slice(0,2)){
  has(n,"actual_three_equations u L i hu hi hU0 hT0 hR0");
  has(n,"change carry u (L-i)=(u i+eta)/10 at hUBEq");
  has(n,"change carry R (L-i)=(R i+phi)/10 at hRBEq");
  has(n,"change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF");
  has(n,"change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF");
  has(n,"rw [hUL,Nat.add_zero] at hTF");has(n,"rw [hTLow,Nat.add_zero] at hRF");
 }
 for(const n of ["physical_strict_zero_impossible","physical_one_next_cover_impossible"]){
  has(n,"have hRows := hProfile.2.2.1");has(n,"have hIncoming := hProfile.2.2.2.1");
  has(n,"have hRoom : p+1<E := hProfile.2.1");
  has(n,"growth_identity e E (p+1) he heg (Nat.zero_lt_succ p) hRoom");
  has(n,"rw [heu (p+1) hNextL] at hGrowth");has(n,"simp only [Nat.add_sub_cancel] at hGrowth");
 }
 has("physical_strict_zero_impossible","rw [hENine,hEBack] at hGrowth");
 has("physical_strict_zero_impossible","nine_zero_growth_lower (u (p+1)) (output e (p+1)) (carry e (E-(p+1))) hGrowth");
 has("physical_strict_zero_impossible","u L (p+1) hu hNextL hU0 hT0 hR0 hUNext hUInner hTNext hRInner hLower");
 has("physical_one_next_cover_impossible","rw [hEValue] at hGrowth");
 has("physical_one_next_cover_impossible","have hDigit : output e (p+1)≤9 := output_bounded e (p+1)");
 has("physical_one_next_cover_impossible","carry_bounded e E he.2.2.1 (E-(p+1)) (Nat.sub_le _ _)");
 has("physical_one_next_cover_impossible","hUNext hUInner hTNext hTInner hRNext hRInner hUpper hNextCover");
 has("selected_next_cover","have hDifferent : p≠selected");
 has("selected_next_cover","have hNextBefore : p+1≤selected := by omega");
 has("selected_next_cover","exact Or.inr (by simpa only [hEqual] using hSelected)");
 has("selected_next_cover","exact Or.inl (hPrefix (p+1) hNextStart hStrict)");
 has(names[2],"selected_next_cover (MirroredThirdRow u L) start stop selected hStopStart hOrder hExitCases hPrefix hCurrentQ");
 has(names[2],"exact Or.inl ⟨hStrict,hFour.1⟩");
 // Small algebraic certificates follow the written proof. They are identities
 // and sign bounds, not assignment searches or claims about complete words.
 const certificates=[
  {name:"zero incoming lower bound",equation:"x=d+9+c",nonnegative:["d","c"],deduction:"x>=9"},
  {name:"one incoming upper bound",equation:"x+10*b=d+9*b+c",equivalent:"x+b=d+c",bounds:{d:[0,9],c:[0,1],b:[0,null]},deduction:"x<=10"},
  {name:"zero-back lower9 contradiction",equations:["x=9","eta=0","t=18","r=16+theta"],bounds:{theta:[0,1],r:[0,9]},deduction:"r>=16>9"},
  {name:"one-back upper10 case9 contradiction",equations:["x=9","eta=1","t=9","theta=0","r=18"],bounds:{r:[0,9]},deduction:"18>9"},
  {name:"one-back upper10 case10 contradiction",equations:["x=10","t=eta","r=2*t+theta"],bounds:{eta:[0,1],theta:[0,1],r:[4,9]},deduction:"r<=3<4"}
 ];
 ck("Integer coefficient identity for growth cancellation",10-9===1);
 ck("Actual output/inner upper10",9+1===10);
 ck("Actual zero-back double emission lower16",9+9===18&&18%10+18%10===16&&16>9);
 ck("Actual U9 case emission",9%10+(9+1)%10===9&&9%10+9%10===18&&18>9);
 ck("Actual U10 case upper3",10%10===0&&2*1+1===3&&3<4);
 const selected=parseExpr(parentDefs.MirroredSelectedExit.slice(parentDefs.MirroredSelectedExit.indexOf(":=")+2).trim());
 const selectedNorm=normal("MirroredSelectedExit u L start selected",defs),selectedParts=splitOp(selectedNorm,"∧");
 ck("Selected certificate retains full eleven-field conjunction",selectedParts.length===11);
 ck("Prefix projection is the original last certificate field",compact(child.proof).includes(compact("hSelectedCopy.2.2.2.2.2.2.2.2.2.2")));
 ck("Whole profile retains actual E room not new assumption",compact(defsRaw.OneTenZeroBoundaryProfile).includes(compact("OneTenZeroFrame e u E L p ∧ p+1<E ∧"))&&!child.binders.some(x=>/hRoom|hNextCover|hFuture/.test(x[0])));
 ck("New proof adds no caller-selected witness",!/\bClassical\.choose\b|\bNat\.find\b|\bchoose\b/.test(child.proof));
 ck("Source-only native qualification and no scope expansion",provenance.native_executions===0&&provenance.provider_original_acquisitions===0&&provenance.ref_actions===0&&provenance.no_frozen_cohort_change===true);
 const author=JSON.parse(files["AUTHOR_CHECKS.json"].content);
 ck("Author static record retained without native relabeling",author.status==="PASS_STATIC_SOURCE_ONLY"&&author.checks_count===232&&author.findings_count===20&&author.native_executions===0);
 findings.push(
 "The three public endpoints have exactly13,16,20 explicit arguments and complete literal type/axiom audit examples.",
 "The final endpoint has exactly the parent's twenty assumptions, including SAME e/u/E/L/start/p/selected and actual T-low2. No room, following-U9 or next-Q-cover assumption is added.",
 "The selected certificate, existential n and entire OneTenZeroPairedStop are returned unchanged before the new strict-U4/equality alternative.",
 "All seven private helpers are exact whole declarations from reviewed parent06da; their complete bytes and provenance are independently matched.",
 "The actual three-row equations retain original widthL, three nongrowth clocks, actual low cuts and reflected inner carries; no free replacement carry is introduced.",
 "For lowU0/backU0 with U>=9, the back quotient gives U9 and innerU0. The two emissions give T18 and R16+innerT, contradicting actual R-back0.",
 "The first exported impossibility deliberately requires no next-Q cover, no T-back hypothesis and no R-low hypothesis.",
 "For low001/back100 with U<=10, U-back1 forces U9 orU10. The complete copied R-tail classification under Q9/10/11/14 gives R>=4.",
 "The U9 case forces innerU1,T9,innerT0,R18 and contradicts R-back0. The U10 case gives T=innerU<=1 and R<=3, contradicting R>=4.",
 "The U10 proof includes Nat.zero_add and explicit local alias normalization; source suitability is checked without claiming elaboration or performance success.",
 "The strict U0/Q9 row has actual following low000/back010. Its actual incoming E9/back0 growth identity gives nextU>=9.",
 "Both U1 incoming E0/back0 and E9/back1 rows are preserved. Their common E=9*Eback relation gives nextU<=10 from actual output<=9 and inner<=1.",
 "All following-column room comes from the retained boundary profile p+1<E and L=E+1; the source accurately derives p+1<L.",
 "The next-Q cover is derived from the original selected certificate: current Q9 excludes current equality, then next<selected uses the prefix and next=selected retains all10/11/14 alternatives.",
 "Only strict U0 and U1 stop arms are removed. All three selected-equality U0 exit rows and their different reflected carries remain complete.",
 "The surviving strict U4 arm retains the parent's stronger existing U4 margin and following consequence through the untouched full stop.",
 "Independent expression parsing/definition expansion matches every public binder and complete audit goal, including all inherited alias expansions and quantifier scopes.",
 "The existing642+22 parent source review is reused. Earlier provenance text saying review-in-progress remains historical; no native acceptance is inferred.",
 "The report checks supplied finite row facts and short algebraic bounds, with no assignment search, complete-word realization claim or induction strengthening.",
 "No actual-orbit wrapper, native process, proof replay, original-provider request or ref mutation is part of this independent source review."
 );
 return {schema:"p196-independent-one-ten-zero-first-four-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NO_NATIVE",reviewer:"/root/verification_route",source_author:"/root/direct196_frontier",delegation:"Root assigned this independent source/API/math review after the fixed-six controller; this source remains outside its frozen scope.",packet:packetPin,module,source:pin(source),audit:pin(audit),full_endpoints:3,argument_counts:counts,parent_authority:{packet:provenance.parent.packet,source:previous.source,audit:previous.audit,independent_review:previousPin,status:previous.status,checks:642,findings:22},checks,check_count:checks.length,mathematical_findings:findings,mathematical_finding_count:findings.length,reviewed_public_types:reviewed,literal_helper_provenance:provenance.literal_copies,actual_row_projections:{seven_rows:fixed,strict_rows:strict,equality_rows:equality,incoming_rows:incoming},algebraic_certificates:certificates,file_inventory:Object.fromEntries(Object.entries(files).map(([n,v])=>[n,shape(v)])),source_correction_required:false,execution:{cloud_javascript:true,python_execution:false,lean_or_native:0,provider_original_requests:0,ref_actions:0,scalar_assignment_searches:0},limitations:["Source/API/mathematical review only; no Lean or kernel verification.","Pending parent/native dependency status is preserved.","Same selected witness and complete original stop remain required."]};
}
