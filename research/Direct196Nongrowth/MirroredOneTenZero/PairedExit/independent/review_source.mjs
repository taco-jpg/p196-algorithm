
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

const BytePin=pinText;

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

const ONE_TEN_REVIEWER_HISTORY={"bytes":116737,"sha256":"227fa1232a1a6cafa3e8884da076030081f4032ab0fa08dba601a6bdeab61ea2","git_blob":"b57024049b974d4211560331f33355cd7432413a"};

function reviewOneTenZero(input){
 const checks=[],findings=[],types=[],helperEvidence=[],certificates=[],callMatrices=[],inventory=[],prior=[];
 const pin=BytePin;
 function ck(name,pass,evidence){const q={name,passed:!!pass};if(evidence!==undefined)q.evidence=evidence;checks.push(q);if(!pass)throw Error(name);}
 function eq(name,a,b){ck(name,same(a,b));}
 function ne(name,a,b,definitions={}){eq(name,normal(a,definitions),normal(b,definitions));}
 function shape(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
 function has(name,text,parts){for(const part of parts)ck(name+": "+part,text.includes(part));}
 function ws(s){return s.replace(/\s+/g," ").trim();}
 function hasCall(name,text,call){ck(name,ws(text).includes(ws(call)));}
 const packet=JSON.parse(input.packet_raw),f=packet.files;
 eq("Exact complete packet",pin(input.packet_raw),{bytes:734901,sha256:"974a73874b3a6474b5a45eeef5cc204edf807f4aea93f731e7a8da1186c6cadc",git_blob:"06da0a1f6a1ab6412ac44662ab63f59a895ea86b"});
 eq("All packet files",Object.keys(f).length,28);
 for(const[path,x]of Object.entries(f)){
  ck("Safe exact member "+path,!path.startsWith("/")&&!path.includes("\\")&&!path.split("/").some(y=>["",".",".."].includes(y)));
  eq("Exact full member bytes/SHA/Git "+path,pin(x.content),shape(x));inventory.push({path,...shape(x)});
  if(path.endsWith(".json")){JSON.parse(x.content);ck("Parse complete JSON "+path,true);}
 }
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroPairedExit",source=f["ElevenFiveFourMirroredOneTenZeroPairedExit.lean.txt"].content,audit=f["ImportedAudit.lean.txt"].content;
 const c=JSON.parse(f["CONSTRUCTION.json"].content),meta=JSON.parse(f["ENDPOINTS.json"].content),provenance=JSON.parse(f["PROVENANCE.json"].content),auditDefs=JSON.parse(f["AUDIT_DEFINITIONS.json"].content);
 eq("Module identity",packet.module,module);eq("Endpoint metadata module",meta.module,module);eq("Construction module",c.module,module);
 eq("Exact source",pin(source),{bytes:52228,sha256:"b147a1f7a8019ffbc4f879c4a488eaca8ce662377d7f2a80d246b1b999e89896",git_blob:"0215c563dbf318b2bf431ebef1b462dc90749923"});
 eq("Exact full audit",pin(audit),{bytes:27870,sha256:"ae6f7427792cc2b9de790c650d783e29308a8b3f34e5023b1f5b7176d38f29d0",git_blob:"8238e9f2c24d196f94fe6117dc268f174d97d441"});
 eq("Source authority metadata",shape(meta.source),pin(source));eq("Audit authority metadata",shape(meta.audit),pin(audit));
 eq("Full3",packet.full_endpoints,3);eq("Three argument counts",packet.arguments,[15,25,20]);eq("Metadata full3",meta.full_endpoints,3);
 eq("New source native count zero",packet.native_executions,0);eq("Metadata new native zero",meta.native_executions,0);
 eq("Literal direct imports",[...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen","P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance"]);
 for(const opt of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"]){ck("Source option "+opt,source.includes(opt));ck("Audit option "+opt,audit.includes(opt));}
 ck("No proof placeholders or bypass tactics",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(withoutComments(source).replace(/#print axioms[^\n]*/g,"")));
 ck("No unavailable strong induction spelling",!source.includes("Nat.strong_induction_on"));
 const ds=declarations(source),pub=publicParts(source);
 const names=["actual_one_one_one_zero_back_rows","physical_one_ten_zero_back_boundary","one_ten_zero_paired_first_departure"];
 eq("Exactly intended public theorems",Object.keys(pub),names);eq("Exactly intended declarations",c.declarations.map(d=>d.name),names);
 eq("Exactly qualified endpoint names",c.endpoints,names.map(n=>module+"."+n));eq("Exactly3 expanded examples",c.type_examples.length,3);
 eq("Whole source deterministically reconstructed",c.header+
  Object.values(c.definitions).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+
  Object.values(c.copied_helpers).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+
  c.private_helpers+c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).join("\n")+"\n"+
  names.map(n=>"#print axioms "+n).join("\n")+"\n\nend "+module+"\n",source);
 eq("Whole literal audit reconstructed",c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n",audit);
 eq("Source complete axiom query inventory",[...source.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),names);
 eq("Imported complete axiom query inventory",[...audit.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]),c.endpoints);
 const contexts=[
  ["context/U14R1.lean.txt","P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen"],
  ["context/PairedFirstExitR1.lean.txt","P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit"],
  ["context/AcceptedThirteenAdvance.lean.txt","P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance"]
 ];
 const defs=definitionMap([...contexts.map(([path,namespace])=>({source:f[path].content,namespace})),{source,namespace:module}]);
 const helperNames=["back_equation","growth_identity","incoming_a_base","matched_frame_balance","matched_e_step","matched_aliases","growth_lower_seven","lower_eight_from_seven","actual_three_equations","zero_cut_upper","zero_cut_nine_bit","one_low_zero_back_tail","one_one_one_values","lower_eight_first_three","actual_one_one_one_zero_backs_lower_eight","physical_eight_seventeen_one_one_one_nine","next_room_from_t_zero","exit_not_nine","shifted_pair_index","strictly_before","two_nine_columns_before_selected"];
 eq("Exactly21 literal helper copies",Object.keys(c.copied_helpers),helperNames);eq("Complete helper provenance inventory",Object.keys(provenance.literal_copies),helperNames);
 for(let j=0;j<helperNames.length;j++){
  const n=helperNames[j],path=contexts[j<17?0:1][0],old=rawDeclaration(f[path].content,n);
  eq("Whole helper body and header "+n,ds[n].raw.trim(),old.trim());eq("Construction helper "+n,c.copied_helpers[n].trim(),old.trim());
  eq("Provenance full helper pin "+n,pin(c.copied_helpers[n]),provenance.literal_copies[n].declaration);
  eq("Provenance source authority "+n,provenance.literal_copies[n].source_origin.source,pin(f[path].content));
  helperEvidence.push({name:n,source_path:path,whole_current_declaration:pin(ds[n].raw),whole_context_declaration:pin(old),literal_equal:true});
 }
 const localDefs=["ZeroBackValues","ZeroBackRows","ZeroBackStrictDepartures","ZeroBackExitRows","OneTenZeroIncomingValues","OneTenZeroFrame","ZeroBackNinePoint","OneTenZeroPairProfile","ZeroBackFourNext","OneTenZeroBoundaryProfile","OneTenZeroPairRecord","OneTenZeroPairedStop"];
 eq("Exactly12 new predicates",Object.entries(ds).filter(([n,d])=>d.kind==="def").map(([n])=>n),localDefs);
 eq("Audit definition inventory",Object.keys(auditDefs),[...localDefs,"OneOneOneNineReturn","MirroredSelectedExit","MirroredThirdRow"]);
 for(const n of localDefs)eq("Exact new definition in full audit "+n,auditDefs[n].trim(),ds[n].raw.trim());
 for(const n of ["OneOneOneNineReturn","MirroredSelectedExit","MirroredThirdRow"]){const path=n==="OneOneOneNineReturn"?contexts[0][0]:contexts[1][0];eq("Full inherited definition "+n,auditDefs[n].trim(),rawDeclaration(f[path].content,n).trim());}
 function authority(label,raw,sha,path,auditPath){
  eq(label+" genuine review Git",pin(raw).git_blob,sha);const r=JSON.parse(raw);
  eq(label+" source",shape(r.source),pin(f[path].content));eq(label+" audit",shape(r.audit),pin(f[auditPath].content));ck(label+" passing source status",r.status.startsWith("PASS"));
  prior.push({label,review:pin(raw),module:r.module,source:r.source,audit:r.audit,checks:r.check_count,findings:r.mathematical_finding_count});return r;
 }
 authority("Corrected U14 R1 full3",input.u14_review_raw,"fb22adc128bbee53449279c8e49263d63012e3cf",contexts[0][0],"context/U14R1.ImportedAudit.lean.txt");
 authority("Current PairedFirstExit R1 source delta",input.room_review_raw,"8c04dd1545a4f5128a5dddc78e027f67a2081fed",contexts[1][0],"context/PairedFirstExitR1.ImportedAudit.lean.txt");
 authority("Original P13 full2 source review",input.p13_review_raw,"81bcba404a6998b9a26768c93a21e5c47d77f3ee",contexts[2][0],"context/AcceptedThirteenAdvance.ImportedAudit.lean.txt");
 eq("Genuine existing five-module Root acceptance",pin(input.p13_acceptance_raw),{bytes:81662,sha256:"7e772cfe7bac7a61f6f8d1e8fb9c06ac81e66dbe4b11fe9e28d1294498cbf8f2",git_blob:"59517667f8a62c16aa9486ac7023b0c05c0d1ca0"});
 const approval=JSON.parse(input.p13_acceptance_raw),accepted=approval.accepted.five_four_mirrored_thirteen_advance2;
 eq("P13 genuine accepted status",accepted.status,"ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT");
 eq("P13 actual source matches copied context",accepted.source,pin(f[contexts[2][0]].content));eq("P13 actual audit matches copied context",accepted.audit,pin(f["context/AcceptedThirteenAdvance.ImportedAudit.lean.txt"].content));
 eq("P13 original run",accepted.run,51901177548);eq("P13 original job",accepted.job,160464767267);eq("P13 original batch index",accepted.original_index,4);
 eq("P13 prior prefix retains4",accepted.prior_accepted_original_targets.length,4);eq("P13 original staged endpoint count",accepted.full_types.length,2);
 eq("P13 exact full imported types",accepted.full_types,publicAuditExamples(f["context/AcceptedThirteenAdvance.ImportedAudit.lean.txt"].content));
 eq("P13 original three stages",accepted.records.map(r=>r.stage),["compile","replay","audit"]);
 for(const r of accepted.records){eq("P13 original "+r.stage+" exit",r.exit_code,0);eq("P13 original "+r.stage+" object",r.object_sha256,accepted.object.sha256);eq("P13 original "+r.stage+" source",r.source_sha256,accepted.source.sha256);eq("P13 original "+r.stage+" audit",r.audit_source_sha256,accepted.audit.sha256);}
 const x={pin,ck,eq,ne,has,hasCall,ws,packet,f,c,meta,provenance,source,audit,ds,pub,defs,contexts,names,findings,types,helperEvidence,certificates,callMatrices,prior,inventory,approval,accepted};
 review111Types(x);review111Mathematics(x);
 return {schema:"p196-independent-one-ten-zero-paired-exit-source-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_NO_NATIVE",reviewer:"verification_route",source_author:"direct196_frontier",delegation:"Root explicitly assigned independent finite 111/000 source review, outside the frozen six-source native inventory.",packet:pin(input.packet_raw),module,source:pin(source),audit:pin(audit),full_endpoints:3,argument_counts:[15,25,20],check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,reviewed_public_types:types,literal_helper_provenance:helperEvidence,finite_rank_and_arithmetic_certificates:certificates,supplier_calls:callMatrices,existing_source_authorities:prior,accepted_p13_authority:{approval:pin(input.p13_acceptance_raw),module:accepted.module,source:accepted.source,audit:accepted.audit,object:accepted.object,original_run:accepted.run,original_index:accepted.original_index,original_context_retained:true,no_new_binary_read:true},file_inventory:inventory,reviewer_harness_history:ONE_TEN_REVIEWER_HISTORY,source_correction_required:false,execution:{cloud_javascript:true,host:false,python:false,lean_native:0,provider_original_acquisitions:0,ref_mutations:0},limitations:["No Lean elaboration or kernel execution is claimed.","The packet preserves historical source-review status for U14 and PairedFirstExit; this review makes no new acceptance claim for either. P13 acceptance is referenced from the genuine original Root record without new original acquisition.","Only the explicitly supplied seven rows and six literal shifted rows are checked; there is no configuration search, whole-word realization, A-base descent or unguarded looping assertion.","The finite witness is relative to this supplied start p; it does not replace an earlier first-U-non9 witness in any future actual caller.","The packet's bounded issue505 overlap statement is documentary; no independent repository-wide novelty search is claimed."]};
}
function publicAuditExamples(s){const starts=[...s.matchAll(/^example\b/gm)].map(m=>m.index),q=s.indexOf("\n#print axioms");return starts.map((p,i)=>s.slice(p,i+1<starts.length?starts[i+1]:q).trimEnd()+"\n");}


function review111Types(x){
 const{ck,eq,ne,has,pin,source,audit,f,c,meta,ds,pub,defs,names,types,certificates}=x;
 const q=i=>"nextColumns (nextColumns (nextColumns u L) L) L "+i;
 const t=i=>"nextColumns u L "+i;
 const r=i=>"nextColumns (nextColumns u L) L "+i;
 const cover=i=>q(i)+"=9 ∨ "+q(i)+"=10 ∨ "+q(i)+"=11 ∨ "+q(i)+"=14";
 const expectedNames=[
 ["u","L","i","hu","hi","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hCover"],
 ["e","u","E","L","p","he","hu","hEL","heg","heu","hp0","hpE","hPrevious","hELow","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hTTwo","hCover"],
 ["e","u","E","L","start","p","selected","he","hu","hEL","heg","heu","hU0","hT0","hR0","hTTwo","hFrame","hStart","hBefore","hSelected"]
 ];
 function expectedType(n,i){
  const at=i===0?"i":"p",m={
   e:"Nat → Nat",u:"Nat → Nat",E:"Nat",L:"Nat",i:"Nat",p:"Nat",start:"Nat",selected:"Nat",
   he:"Admissible E e",hu:"Admissible L u",hi:"i<L",hEL:"L=E+1",heg:"carry e E=1",
   heu:"∀ j, j<L → nextColumns e E j=u j",hp0:"0<p",hpE:"p<E",
   hPrevious:"e (p-1)=1+9*carry e (E-(p-1))",hELow:"carry e p=carry e (E-(p-1))",
   hU0:"carry u L=0",hT0:"carry (nextColumns u L) L=0",hR0:"carry (nextColumns (nextColumns u L) L) L=0",
   hUL:"carry u "+at+"=1",hUB:"carry u (L-"+at+")=0",
   hTL:"carry (nextColumns u L) "+at+"=1",hTB:"carry (nextColumns u L) (L-"+at+")=0",
   hRL:"carry (nextColumns (nextColumns u L) L) "+at+"=1",hRB:"carry (nextColumns (nextColumns u L) L) (L-"+at+")=0",
   hTTwo:"carry (nextColumns u L) 2=1",hCover:cover(at),
   hFrame:"OneTenZeroFrame e u E L p",hStart:"start≤p",hBefore:"p≤selected",hSelected:"MirroredSelectedExit u L start selected"
  };
  if(!(n in m))throw Error("Unexpected public binder "+n);return m[n];
 }
 const expectedGoals=[
  "let T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nZeroBackRows (u i) (T i) (R i) (Q i) (carry u (L-(i+1))) (carry T (L-(i+1))) (carry R (L-(i+1))) (carry u (i+1)) (carry T (i+1)) (carry R (i+1))",
  "OneTenZeroBoundaryProfile e u E L p",
  "MirroredSelectedExit u L start selected ∧ ∃ n, OneTenZeroPairedStop e u E L p selected n"
 ];
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredOneTenZeroPairedExit";
 for(let i=0;i<3;i++){
  const name=names[i],d=pub[name],example=c.type_examples[i],a=auditParts(example);
  eq("Exact binder inventory "+name,d.binders.map(z=>z[0]),expectedNames[i]);
  eq("Exact argument count "+name,d.binders.length,[15,25,20][i]);
  for(const[n,type]of d.binders)ne("Exact premise "+name+"."+n,type,expectedType(n,i));
  ne("Complete intended public goal "+name,d.goal,expectedGoals[i],defs);
  eq("Imported audit retains all binders "+name,a.binders.map(z=>z[0]),expectedNames[i]);
  for(let j=0;j<a.binders.length;j++)ne("Imported premise unchanged after complete definition expansion "+name+"."+a.binders[j][0],a.binders[j][1],d.binders[j][1],defs);
  ne("Fully expanded imported goal "+name,a.goal,d.goal,defs);
  eq("Literal metadata full type "+name,meta.endpoints[i].type_example,example);
  eq("Metadata endpoint name "+name,meta.endpoints[i].name,module+"."+name);
  eq("Metadata argument count "+name,meta.endpoints[i].argument_count,[15,25,20][i]);
  const unfolds=Object.entries(ds).filter(([n,d])=>d.kind==="def").map(([n])=>module+"."+n).concat(["P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen.OneOneOneNineReturn","P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredSelectedExit","P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit.MirroredThirdRow"]);
  eq("Exact full endpoint application with only authenticated definition expansion "+name,a.proof.replace(/\s+/g," ").trim(),("simpa only ["+unfolds.join(",")+"] using ("+module+"."+name+" "+expectedNames[i].join(" ")+")").replace(/\s+/g," ").trim());
  ck("No opaque local predicate in full audit "+name,!Object.keys(ds).filter(n=>ds[n].kind==="def").some(n=>new RegExp("\\b"+n+"\\b").test(a.goal)));
  types.push({name:module+"."+name,argument_count:d.binders.length,complete_public_header:d.header,complete_expanded_audit:example,full_type_match:true});
 }
 const rows=[
 [0,1,4,9,0,1,0,0,0,0],[0,1,4,10,0,1,1,0,0,0],[0,2,5,11,1,0,0,0,0,0],
 [0,2,6,14,1,1,1,0,0,0],[1,4,9,9,1,0,0,0,0,1],[4,9,9,9,0,0,0,0,1,1],[9,9,9,9,0,0,0,1,1,1]
 ];
 function rowText(row,vars){return row.map((v,i)=>vars[i]+"="+v).join(" ∧ ");}
 const vars=["x","t","r","q","eta","theta","phi","ul","tl","rl"];
 ne("Exact seven scalar values",ds.ZeroBackValues.body,rows.map(a=>"("+rowText(a.slice(0,7),vars)+")").join(" ∨ "));
 ne("Exact seven full correlated rows",ds.ZeroBackRows.body,rows.map(a=>"("+rowText(a,vars)+")").join(" ∨ "));
 ne("All strict departing rows retained",ds.ZeroBackStrictDepartures.body,[0,4,5].map(i=>"("+rowText(rows[i],vars)+")").join(" ∨ "));
 ne("All selected equality rows retained",ds.ZeroBackExitRows.body,[1,2,3].map(i=>"("+rowText(rows[i],vars)+")").join(" ∨ "));
 const expected={
 OneTenZeroIncomingValues:"(x=0 ∧ value=9 ∧ beta=0 ∧ ell=1 ∧ alpha=1 ∧ gamma=0) ∨ (x=1 ∧ value=0 ∧ beta=0 ∧ ell=0) ∨ (x=1 ∧ value=9 ∧ beta=1 ∧ ell=1 ∧ alpha=1 ∧ gamma=1) ∨ (x=4 ∧ value=3+9*beta ∧ ell=beta ∧ ((value=3 ∧ beta=0 ∧ ell=0) ∨ (value=12 ∧ beta=1 ∧ ell=1))) ∨ (x=9 ∧ value=8+9*beta ∧ ell=beta ∧ ((value=8 ∧ beta=0 ∧ ell=0) ∨ (value=17 ∧ beta=1 ∧ ell=1)))",
 OneTenZeroFrame:"0<p ∧ p<E ∧ e (p-1)=1+9*carry e (E-(p-1)) ∧ carry e p=carry e (E-(p-1)) ∧ carry u p=1 ∧ carry u (L-p)=0 ∧ carry (nextColumns u L) p=1 ∧ carry (nextColumns u L) (L-p)=0 ∧ carry (nextColumns (nextColumns u L) L) p=1 ∧ carry (nextColumns (nextColumns u L) L) (L-p)=0",
 ZeroBackNinePoint:"let T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nu p=9 ∧ T p=9 ∧ R p=9 ∧ Q p=9 ∧ carry u p=1 ∧ carry u (L-p)=0 ∧ carry T p=1 ∧ carry T (L-p)=0 ∧ carry R p=1 ∧ carry R (L-p)=0 ∧ carry u (L-(p+1))=0 ∧ carry T (L-(p+1))=0 ∧ carry R (L-(p+1))=0 ∧ carry u (p+1)=1 ∧ carry T (p+1)=1 ∧ carry R (p+1)=1",
 OneTenZeroPairProfile:"OneTenZeroFrame e u E L p ∧ p+1<E ∧ p+2<E ∧ ZeroBackNinePoint u L p ∧ e p=8+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧ ((e p=8 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨ (e p=17 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1)) ∧ OneOneOneNineReturn e u E L (p+1) ∧ OneTenZeroFrame e u E L (p+2)",
 OneTenZeroBoundaryProfile:"let T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nOneTenZeroFrame e u E L p ∧ p+1<E ∧ ZeroBackRows (u p) (T p) (R p) (Q p) (carry u (L-(p+1))) (carry T (L-(p+1))) (carry R (L-(p+1))) (carry u (p+1)) (carry T (p+1)) (carry R (p+1)) ∧ OneTenZeroIncomingValues (u p) (e p) (carry e (E-(p-1))) (carry e (E-p)) (carry e (E-(p+1))) (carry e (p+1)) ∧ (u p=9 → OneTenZeroPairProfile e u E L p) ∧ (u p=4 → ZeroBackFourNext e u E L p)",
 OneTenZeroPairRecord:"p+1<selected ∧ OneTenZeroPairProfile e u E L p",
 OneTenZeroPairedStop:"let stop := p+2*n\nlet T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nOneTenZeroBoundaryProfile e u E L stop ∧ stop≤selected ∧ u stop≠9 ∧ (∀ r, r<n → OneTenZeroPairRecord e u E L selected (p+2*r)) ∧ (∀ j, p≤j → j<stop → ZeroBackNinePoint u L j) ∧ ((stop<selected ∧ ZeroBackStrictDepartures (u stop) (T stop) (R stop) (Q stop) (carry u (L-(stop+1))) (carry T (L-(stop+1))) (carry R (L-(stop+1))) (carry u (stop+1)) (carry T (stop+1)) (carry R (stop+1))) ∨ (stop=selected ∧ ZeroBackExitRows (u stop) (T stop) (R stop) (Q stop) (carry u (L-(stop+1))) (carry T (L-(stop+1))) (carry R (L-(stop+1))) (carry u (stop+1)) (carry T (stop+1)) (carry R (stop+1)))) ∧ (u stop=4 → stop+1<selected)"
 };
 for(const[n,goal]of Object.entries(expected))ne("Whole independently specified predicate "+n,ds[n].body,goal,defs);
 const p13=publicParts(f["context/AcceptedThirteenAdvance.lean.txt"].content).physical_low_zero_one_one_lower_two;
 eq("Accepted P13 exact fifteen-argument interface",p13.binders.length,15);
 const p13Next=p13.goal.replace(/\bi\b/g,"(p+1)");
 const fourExpected="p+1<E ∧ e p=3+9*carry e (E-p) ∧ carry e (p+1)=carry e (E-p) ∧ ((e p=3 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨ (e p=12 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1)) ∧ 2≤u (p+1) ∧ ("+p13Next+")";
 ne("Entire accepted P13 result retained at actual successor",ds.ZeroBackFourNext.body,fourExpected,defs);
 const actualOld=declarations(f["context/U14R1.lean.txt"].content);
 const oldRows=splitOp(normal(actualOld.OneOneOneValues.body),"∨");
 eq("Exactly six source-reviewed shifted scalar rows",oldRows.length,6);
 for(let j=0;j<7;j++){
  const [v,tv,rv,qv,eta,theta,phi,ul,tl,rl]=rows[j];
  eq("Supplied row"+j+" actual back cuts",[Math.floor((v+eta)/10),Math.floor((tv+theta)/10),Math.floor((rv+phi)/10)],[0,0,0]);
  eq("Supplied row"+j+" actual emissions",[(v+1)%10+(v+eta)%10,(tv+1)%10+(tv+theta)%10,(rv+1)%10+(rv+phi)%10],[tv,rv,qv]);
  eq("Supplied row"+j+" actual next lows",[Math.floor((v+1)/10),Math.floor((tv+1)/10),Math.floor((rv+1)/10)],[ul,tl,rl]);
  if(j<6){const shadow=rows[j].slice(0,7);shadow[0]+=10;eq("Exact source-reviewed scalar shift row"+j,normal(rowText(shadow,vars)),oldRows[j]);}
 }
 certificates.push({kind:"supplied-row-checks-only",seven_literal_rows:rows,source_shadow_relation:"For x≤8, shadow=x+10; all six existing OneOneOneValues rows transfer with every other variable unchanged. No shadow admissible array is asserted.",exhaustiveness_basis:"The literal existing complete scalar lemma, plus the separate actual x=9 lower-eight argument, not enumeration.",strict_row_indices:[0,4,5],equality_row_indices:[1,2,3],paired_nine_row:6});
}

function review111Mathematics(x){
 const{ck,eq,ne,has,hasCall,ws,pin,source,f,c,ds,defs,findings,certificates,callMatrices}=x;
 const body=n=>ds[n].body,head=n=>splitHeader(ds[n].header);
 function call(label,caller,supplier,args){
  const whole=body(caller),simple=supplier.split(".").pop();
  hasCall(label,whole,supplier+" "+args.join(" "));
  const declaration=ds[simple]||declarations(f["context/AcceptedThirteenAdvance.lean.txt"].content)[simple];
  ck(label+" supplier exists",!!declaration);
  const signature=splitHeader(declaration.header);
  eq(label+" exact argument count",args.length,signature.binders.length);
  callMatrices.push({label,caller,supplier,argument_count:args.length,arguments:args,
   supplier_parameters:signature.binders,full_supplier_goal:signature.goal,source_call_exact:true});
 }
 const newPrivate=["zero_back_values","complete_zero_back_rows","zero_back_coefficient_cover","zero_back_four_projection",
 "one_ten_shifted_balance","one_ten_zero_incoming_values","three_frame_lower_two","physical_one_ten_zero_pair",
 "physical_one_ten_zero_four_next","physical_one_ten_zero_incoming","start_advance_two","second_column_before_selected",
 "zero_back_strict_departure","zero_back_exit_departure","pair_points_and_frame","selected_distance_drops",
 "after_two_columns","one_ten_zero_four_margin"];
 eq("Exact eighteen new private proof helpers",Object.entries(ds).filter(([n,d])=>d.kind==="theorem"&&d.private&&!Object.hasOwn(c.copied_helpers,n)).map(([n])=>n),newPrivate);
 for(const n of newPrivate)ck("Private helper keeps an actual proof "+n,body(n).startsWith("by")&&!/\b(?:sorry|admit|axiom)\b/.test(body(n)));
 has("Zero-back scalar split",body("zero_back_values"),[
  "have hUpper : x≤9 := zero_cut_upper x eta hUB","by_cases hNine : x=9",
  "have hSmall : x≤8 := by omega","have hShiftUpper : x+10≤18 := by omega",
  "have hShiftBack : 1=(x+10+eta)/10 := by omega",
  "have hShiftLowMod : (x+10+1)%10=(x+1)%10 := by omega",
  "have hShiftBackMod : (x+10+eta)%10=(x+eta)%10 := by omega",
  "rcases hShift with h | h | h | h | h | h"]);
 call("Literal complete shifted six-case supplier","zero_back_values","one_one_one_values",
 ["(x+10)","t","r","q","eta","theta","phi","hShiftUpper","hEta","hTheta","hPhi","hShiftBack","hTB","hRB","hShiftT","hR","hQ","hCover"]);
 call("Actual scalar nine branch","zero_back_values","lower_eight_first_three",
 ["x","t","r","eta","theta","(by omega)","hEta","hUB","hTB","hT","hR"]);
 has("Separate nine branch retains every correlated zero cut",body("zero_back_values"),[
  "zero_cut_nine_bit phi (by simpa only [hRValue] using hRB)",
  "have hQValue : q=9","simpa only [hRValue,hPhiZero] using hQ",
  "⟨hX,hTValue,hRValue,hQValue,hEtaZero,hThetaZero,hPhiZero⟩"]);
 has("Actual first public row construction",body("actual_one_one_one_zero_back_rows"),[
  "let eta := carry u (L-(i+1))","let theta := carry T (L-(i+1))","let phi := carry R (L-(i+1))",
  "change carry u (L-i)=(u i+eta)/10 at hUBEq",
  "change carry T (L-i)=(T i+theta)/10 at hTBEq",
  "change carry R (L-i)=(R i+phi)/10 at hRBEq",
  "rw [hUL] at hTF","rw [hTLow] at hRF","rw [hRLow] at hQF",
  "change (u i+carry u i)/10=(u i+1)/10",
  "change (T i+carry T i)/10=(T i+1)/10",
  "change (R i+carry R i)/10=(R i+1)/10"]);
 call("Actual row equations use same i and all three nongrowths","actual_one_one_one_zero_back_rows","actual_three_equations",
 ["u","L","i","hu","hi","hU0","hT0","hR0"]);
 call("Actual full seven-row completion","actual_one_one_one_zero_back_rows","complete_zero_back_rows",
 ["(u i)","(T i)","(R i)","(Q i)","eta","theta","phi","(carry u (i+1))","(carry T (i+1))","(carry R (i+1))",
 "hValues","hUNext","hTNext","hRNext"]);
 eq("Completion keeps exactly seven supplied alternatives",(body("complete_zero_back_rows").match(/obtain ⟨hx,ht,hr,hq,he,hh,hp⟩ := h/g)||[]).length,7);
 ne("Coefficient projection has no lost case",head("zero_back_coefficient_cover").goal,"x=0 ∨ x=1 ∨ x=4 ∨ x=9");
 ne("U4 projection retains all nine consequent fields",head("zero_back_four_projection").goal,
 "t=9 ∧ r=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=0 ∧ ul=0 ∧ tl=1 ∧ rl=1");

 const affine=head("one_ten_shifted_balance");
 eq("Affine helper retains six scalar variables",affine.binders.slice(0,6).map(z=>z[0]),["value","digit","x","alpha","beta","ell"]);
 ne("Actual growth equation used by incoming elimination",affine.binders[6][1],"value+10*alpha=digit+(1+9*alpha)+beta");
 ne("Actual column equation used by incoming elimination",affine.binders[7][1],"digit+10*ell=x+alpha");
 ne("Derived incoming balance",affine.goal,"x+beta+1=value+10*ell");
 const growth=[1,-1,0,1,-1,0,-1],column=[0,1,-1,-1,0,10,0],goal=[-1,0,1,0,1,-10,1];
 eq("Exact affine cancellation certificate",growth.map((v,i)=>v+column[i]),goal.map(v=>-v));
 certificates.push({kind:"linear_identity",variables:["value","digit","x","alpha","beta","ell","constant"],growth,column,goal,
  proof:"The growth residual plus the column residual is exactly the negative goal residual; all index-specific terms are actual caller quantities."});
 const inc=head("one_ten_zero_incoming_values");
 ne("Incoming exact high reflected recurrence",inc.binders.find(z=>z[0]==="hBack")[1],"beta=(value+gamma)/10");
 ne("Incoming exact low recurrence",inc.binders.find(z=>z[0]==="hLow")[1],"ell=(value+alpha)/10");
 ne("Incoming exact balance uses current E coefficient",inc.binders.find(z=>z[0]==="hBalance")[1],"value+beta+1=x+10*ell");
 has("U0 correlations derived, not assumed",body("one_ten_zero_incoming_values"),[
  "have hEllOne : ell=1 := by omega","have hSum : value+beta=9 := by omega",
  "have hValueEight : value=8 := by omega","have hDiv : (value+gamma)/10=0 := Nat.div_eq_of_lt (by omega)",
  "have hValueNine : value=9 := by omega","have hAlphaOne : alpha=1 := by omega","have hGammaZero : gamma=0 := by omega",
  "⟨hZero,hValueNine,hBetaZero,hEllOne,hAlphaOne,hGammaZero⟩"]);
 has("Both U1 boundary correlations retained",body("one_ten_zero_incoming_values"),[
  "by_cases hEllZero : ell=0","⟨hOne,by omega,by omega,hEllZero⟩",
  "have hSum : value+beta=10 := by omega","have hValueTen : value=10 := by omega",
  "have hDiv : (value+gamma)/10=1 := by omega","have hGammaOne : gamma=1 := by omega",
  "⟨hOne,hValueNine,hBetaOne,hEllOne,hAlphaOne,hGammaOne⟩"]);
 hasCall("U4 keeps exact base3 affine call",body("one_ten_zero_incoming_values"),
 "incoming_a_base value alpha gamma beta ell 3 hValue hAlpha hGamma (by decide) (by decide) hBack hLow hShift");
 hasCall("U9 keeps exact base8 affine call",body("one_ten_zero_incoming_values"),
 "incoming_a_base value alpha gamma beta ell 8 hValue hAlpha hGamma (by decide) (by decide) hBack hLow hShift");
 const incomingCases=[
 {u:0,e:9,beta:0,ell:1,alpha:1,gamma:0,qualification:"All six values forced by balance and both quotient recurrences."},
 {u:1,e:0,beta:0,ell:0,alpha:null,gamma:null,qualification:"Alpha/gamma remain their actual bounded bits; neither is selected or equated."},
 {u:1,e:9,beta:1,ell:1,alpha:1,gamma:1,qualification:"The opposite zero/nine boundary correlations are both retained."},
 {u:4,e:"3+9*beta",ell:"beta",qualification:"Both E3 and E12 matched branches, with actual alpha/gamma unconstrained except their original recurrences."},
 {u:9,e:"8+9*beta",ell:"beta",qualification:"Both E8 and E17 matched branches, with actual alpha/gamma unconstrained except their original recurrences."}
 ];
 for(const row of incomingCases.slice(0,3)){
  eq("Explicit incoming branch balance U"+row.u+" E"+row.e,row.e+row.beta+1,row.u+10*row.ell);
  if(row.alpha!==null){eq("Explicit incoming branch low quotient U"+row.u+" E"+row.e,Math.floor((row.e+row.alpha)/10),row.ell);eq("Explicit incoming branch back quotient U"+row.u+" E"+row.e,Math.floor((row.e+row.gamma)/10),row.beta);}
 }
 certificates.push({kind:"five_actual_incoming_families",rows:incomingCases,unselected_bits_retained:true,no_new_predecessor_assumption:true});
 has("Every incoming carry bound uses E and actual indices",body("physical_one_ten_zero_incoming"),[
  "carry_bounded e E he.2.2.1 (E-(p-1)) (Nat.sub_le _ _)",
  "carry_bounded e E he.2.2.1 (E-p) (Nat.sub_le _ _)",
  "carry_bounded e E he.2.2.1 (E-(p+1)) (Nat.sub_le _ _)",
  "carry_bounded e E he.2.2.1 (p+1) (by omega)",
  "growth_identity e E p he heg hp0 hpE","rw [heu p hpL,hPrevious] at hGrowth",
  "have hColumn := column_equation e p","rw [hELow] at hColumn",
  "have hBack := back_equation e E p he hpE"]);
 call("Physical incoming uses actual same-row balance","physical_one_ten_zero_incoming","one_ten_shifted_balance",
 ["(u p)","(output e p)","(e p)","(carry e (E-(p-1)))","(carry e (E-p))","(carry e (p+1))","hGrowth","hColumn"]);
 call("Physical incoming applies exact quotient/balance classifier","physical_one_ten_zero_incoming","one_ten_zero_incoming_values",
 ["(u p)","(e p)","(carry e (E-(p-1)))","(carry e (E-p))","(carry e (E-(p+1)))","(carry e (p+1))",
 "(he.2.2.1 p hpE)","hAlpha","hBeta","hGamma","hEll","hBack","hLow","hBalance","hCases"]);

 const room=head("next_room_from_t_zero");
 ne("Room lemma retains L=E+1",room.binders.find(z=>z[0]==="hEL")[1],"L=E+1");
 ne("Room lemma retains actual reflected T zero",room.binders.find(z=>z[0]==="hTB")[1],"carry T (L-j)=0");
 ne("Room lemma retains actual initial T low2",room.binders.find(z=>z[0]==="hTTwo")[1],"carry T 2=1");
 ne("Room conclusion is strict E room",room.goal,"j+1<E");
 has("Room proof excludes exactly E-1 via same carry",body("next_room_from_t_zero"),["have hBoundary : L-j=2 := by omega","rw [hBoundary,hTTwo] at hTB"]);
 certificates.push({kind:"boundary_index_argument",premises:["L=E+1","j<E","carry T (L-j)=0","carry T 2=1"],
  argument:"If j+1 is not below E, natural-number order forces j=E-1, hence L-j=2 and the same carry is both zero and one.",conclusion:"j+1<E",added_room_hypothesis:false});
 call("U9 first complete actual point","physical_one_ten_zero_pair","actual_one_one_one_zero_backs_lower_eight",
 ["u","L","p","hu","hpL","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hLower"]);
 hasCall("U9 current E8/17 matched incoming call",body("physical_one_ten_zero_pair"),
 "matched_e_step e E p 1 8 he hp0 hpE heg (by decide) (by decide) hPrevious hELow hOutput");
 call("U9 first room derives internally","physical_one_ten_zero_pair","next_room_from_t_zero",
 ["T","E","L","p","hEL","hpE","hTB","hTTwo"]);
 call("U9 entire second point uses reviewed E8/17 supplier","physical_one_ten_zero_pair","physical_eight_seventeen_one_one_one_nine",
 ["e","u","E","L","(p+1)","he","hu","hEL","heg","heu","hNextPositive","hRoom","hPreviousNext","hELowNext",
 "hU0","hT0","hR0","hUNext","hUInner","hTNext","hTInner","hRNext","hRInner"]);
 call("U9 second room derives internally","physical_one_ten_zero_pair","next_room_from_t_zero",
 ["T","E","L","(p+1)","hEL","hRoom","hTBSecond","hTTwo"]);
 has("Whole U9 pair and exact recurrent frame retained",body("physical_one_ten_zero_pair"),[
  "have hNextFrame : OneTenZeroFrame e u E L (p+2)",
  "hUNextSecond,hUInnerSecond,hTNextSecond,hTInnerSecond",
  "hRNextSecond,hRInnerSecond",
  "exact ⟨hFrame,hRoom,hRoomTwo,hFirstPoint,hE.1,hE.2,hAliases,hSecond,hNextFrame⟩"]);
 const lower=head("three_frame_lower_two");
 ne("U4 lower-two identity uses actual old reflected carry",lower.binders.find(z=>z[0]==="hGrowth")[1],
 "x+10*oldBack=digit+(3+9*oldBack)+nextBack");
 ne("U4 lower-two uses only old carry upper one",lower.binders.find(z=>z[0]==="hOld")[1],"oldBack≤1");
 ne("U4 actual next lower bound is derived",lower.goal,"2≤x");
 certificates.push({kind:"derived_next_lower_bound",identity:"x+oldBack=digit+3+nextBack",premises:["oldBack≤1","digit≥0","nextBack≥0"],conclusion:"x≥2",supplier:"three_frame_lower_two"});
 call("U4 actual same-row E3/12 successor lower bound","physical_one_ten_zero_four_next","three_frame_lower_two",
 ["(u (p+1))","(output e (p+1))","(carry e (E-p))","(carry e (E-(p+1)))","hBeta","hGrowth"]);
 call("Accepted P13 exact15-argument invocation at same successor","physical_one_ten_zero_four_next",
 "ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two",
 ["u","L","(p+1)","hu","hNextL","hU0","hT0","hR0","hUNext","hUInner","hTNext","hTInner","hRNext","hRInner","hLower"]);
 has("U4 entire accepted P13 output retained",body("physical_one_ten_zero_four_next"),["exact ⟨hRoom,hE.1,hE.2,hAliases,hLower,hFollowing⟩"]);
 has("Public physical boundary preserves full frame and both guards",body("physical_one_ten_zero_back_boundary"),[
  "refine ⟨hFrame,hRoom,hRows,hIncoming,?_,?_⟩","intro hNine","intro hFour"]);
 call("Public boundary full15 scalar-point application","physical_one_ten_zero_back_boundary","actual_one_one_one_zero_back_rows",
 ["u","L","p","hu","hpL","hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hCover"]);

 const selected=rawDeclaration(f["context/PairedFirstExitR1.lean.txt"].content,"MirroredSelectedExit");
 has("Original selected certificate preserved with actual exits and all cuts",selected,[
  "start≤selected ∧ selected<L","Q selected=10 ∨ Q selected=11 ∨ Q selected=14",
  "Q (selected-1)=9 ∧ carry Q selected=0","carry Q (L-(selected-1))=1",
  "carry S selected=1 ∧ carry S (L+1-selected)=0",
  "carry Z selected=1 ∧ carry Z (L+1-selected)=0",
  "∀ j, start≤j → j<selected → Q j=9"]);
 const finite=body("one_ten_zero_paired_first_departure");
 has("Finite proof keeps actual selected certificate projections",finite,[
  "hSelected.2.2.1","hSelected.2.2.2.2.2.2.2.2.2.2",
  "have hgo : ∀ d b, selected-b=d",
  "OneTenZeroFrame e u E L b → b≤selected → start≤b",
  "induction d using Nat.strongRecOn with","| ind d ih =>",
  "intro b hSize hAt hCursor hFrom"]);
 has("No hidden future cover or room premise in rank helper",finite,[
  "by_cases hEqual : b=selected",
  "exact Or.inr (by simpa only [hEqual] using hExitCases)",
  "exact Or.inl (hPrefix b hFrom (strictly_before b selected hCursor hEqual))"]);
 call("Finite step calls exact25-argument current boundary","one_ten_zero_paired_first_departure","physical_one_ten_zero_back_boundary",
 ["e","u","E","L","b","he","hu","hEL","heg","heu","hb0","hbE","hPrevious","hELow",
 "hU0","hT0","hR0","hUL","hUB","hTL","hTB","hRL","hRB","hTTwo","hCover"]);
 call("Paired Q9 columns stay before same selected exit","one_ten_zero_paired_first_departure","two_nine_columns_before_selected",
 ["(MirroredThirdRow u L)","b","selected","hCursor","hExitNotNine","hFirstQ","hSecondQ"]);
 const drop=head("selected_distance_drops");
 ne("Rank carries exact original distance",drop.binders.find(z=>z[0]==="hSize")[1],"selected-p=d");
 ne("Rank subtraction justified before stepping",drop.binders.find(z=>z[0]==="hNext")[1],"p+2≤selected");
 ne("Rank is strictly smaller",drop.goal,"selected-(p+2)<d");
 hasCall("Induction uses only the strictly smaller actual distance",finite,
 "ih (selected-(b+2)) hDrop (b+2) rfl hNextFrame hNextBefore hNextStart");
 has("Same selected witness and exact shifted pair endpoint",finite,[
  "refine ⟨n+1,?_⟩","rw [shifted_pair_index b n]",
  "hFinalProfile,hFinalBefore,hFinalNonNine","hFinalPosition,hFourMargin",
  "exact ⟨hSelected,hgo (selected-p) p rfl hFrame hBefore hStart⟩"]);
 has("Every prior pair retained under index shift",finite,[
  "intro r hr","cases r with","| zero =>",
  "exact ⟨second_column_before_selected b selected hNextBefore,hPair⟩",
  "have hrn : r<n := Nat.lt_of_succ_lt_succ hr",
  "have hOld := hEarlierPairs r hrn",
  "simpa only [Nat.succ_eq_add_one,shifted_pair_index b r] using hOld"]);
 has("Every earlier actual point retained including both prepended columns",finite,[
  "intro j hLower hUpper","by_cases hFirstIndex : j=b","by_cases hSecondIndex : j=b+1",
  "simpa only [hFirstIndex] using hFirst","simpa only [hSecondIndex] using hSecond",
  "exact hEarlierPoints j","(after_two_columns b j hLower hFirstIndex hSecondIndex) hUpper"]);
 has("Zero-pair terminal covers strict and selected-equality alternatives",finite,[
  "refine ⟨0,?_⟩","refine ⟨hProfile,hCursor,hUNine,?_,?_,?_,?_⟩",
  "Nat.not_lt_zero r","Nat.not_lt_of_ge hLower",
  "exact Or.inr ⟨hEqual,","zero_back_exit_departure",
  "have hStrict : b<selected","exact Or.inl ⟨hStrict,","zero_back_strict_departure",
  "hRows (hPrefix b hFrom hStrict) hUNine"]);
 ne("Strict terminal requires actual Q9 and U non9",head("zero_back_strict_departure").binders.slice(-2).map(v=>v[1]).join(" ∧ "),
 "q=9 ∧ x≠9");
 ne("Equality terminal permits all three actual exit values",head("zero_back_exit_departure").binders.slice(-1)[0][1],
 "q=10 ∨ q=11 ∨ q=14");
 has("U4 terminal margin uses whole old accepted output",body("one_ten_zero_four_margin"),[
  "have hRows := hProfile.2.2.1","have hFirstQ : MirroredThirdRow u L p=9 := hFourRow.2.2.1",
  "have hFourNext := hProfile.2.2.2.2.2 hFour",
  "have hSecondQ : MirroredThirdRow u L (p+1)=9 := hFollowing.2.1",
  "exact second_column_before_selected p selected hNextBefore"]);
 call("U4 margin uses same selected and both real Q9 values","one_ten_zero_four_margin","two_nine_columns_before_selected",
 ["(MirroredThirdRow u L)","p","selected","hBefore","hSelected","hFirstQ","hSecondQ"]);
 certificates.push({kind:"finite_selected_distance_induction",
  state:["same e/u/E/L/start/selected","cursor b","selected-b=d","OneTenZeroFrame at b","start≤b≤selected"],
  paired_step:{criterion:"u b=9",complete_points:["b","b+1"],both_Q9:true,next_cursor:"b+2",next_frame:"original111/000 and E1/10 incoming relation",next_bound:"b+2≤selected",rank_drop:"d' = selected-(b+2) = d-2 < d; d≥2",no_natural_subtraction_underflow:true},
  terminal:{criterion:"u b≠9",n:0,strict_rows:[0,4,5],equality_rows:[1,2,3],u4_margin:"b+1<selected"},
  reassembly:{stop_identity:"b+2*(n+1)=(b+2)+2*n",all_prior_pair_witnesses:true,all_prior_point_witnesses:true,selected_unchanged:true},
  firstness_scope:"All earlier points from supplied p to stop are full nine points; no earlier global firstness before p is asserted."});
 findings.push(
  "All three public APIs retain their exact15/25/20 arguments and complete expanded audits. There is no new later-U9, next-cover, room, or selected-witness assumption.",
  "Actual low111/back000 with all three nongrowths supplies the zero-back scalar equations at the same column; U≤9 follows from its actual reflected quotient.",
  "The x=9 branch is treated separately using the existing complete lower-eight result, retaining eta=theta=phi=0 and all actual next low bits.",
  "For x≤8, only the scalar symbol x+10 is shifted into the six already-reviewed OneOneOneValues cases. No fictitious admissible row or copied physical state is introduced.",
  "All seven correlated rows and all six inner/next carry coordinates are retained. Their explicit emission, quotient and next-low equations match.",
  "The U0 incoming family forces E9 with beta0, low1, alpha1 and gamma0 through the actual recurrence.",
  "The U1/E0 branch retains its actual alpha and gamma without selecting them. The U1/E9 branch keeps the opposite alpha1/gamma1 correlation.",
  "U4 and U9 retain both matched E3/E12 and E8/E17 alternatives, respectively, with actual reflected and low carries.",
  "The growth/column elimination is an exact affine identity. Every scalar parameter is supplied by its actual E-column quantity with width E.",
  "Room follows internally from L=E+1, current p<E, actual T-back0 and actual T-low2=1; the boundary p=E-1 would identify the same carry as both zero and one.",
  "The U9 pair contains the entire first and second nine profiles, both strict E-room conclusions, and the exact111/000 recurrent frame at p+2.",
  "The second U9 point uses the same E/U rows and reviewed E8/E17 supplier; it is not replaced by a FourNine inlet theorem.",
  "The U4 branch derives next U≥2 from the actual E3/E12 growth relation, then applies the genuinely accepted15-argument P13 endpoint at exactly p+1.",
  "The complete P13 result, including both U2/U4 and its carry distinctions, is retained without choosing a branch.",
  "The existing selected certificate is returned unchanged, including its prefix, previous9, three exit values and all six S/Z/Q cuts.",
  "At each finite cursor the Q cover is derived from the original selected equality or its original prefix; no hidden future-cover premise is used.",
  "The induction rank is selected minus the current cursor. Two actual Q9 columns exclude equality at both positions and yield b+2≤selected before subtracting.",
  "The recursive step strictly decreases that same finite rank by two, preserves start≤b+2, and never relies on a global nontermination or A-base descent claim.",
  "Every prepended pair and every earlier actual column are restored in the same final witness after the exact shifted-index identity.",
  "Strict U-non9 departure retains U0/U1/U4 with Q9. Selected equality retains all three U0/Q10, U0/Q11 and U0/Q14 alternatives.",
  "At U4 termination both Q columns are9, so the same selected exit is strictly beyond p+1; this margin is derived, not assumed.",
  "There is no whole-word realization or global contradiction assertion. New source status remains source/API review only until genuine native verification."
 );
}
