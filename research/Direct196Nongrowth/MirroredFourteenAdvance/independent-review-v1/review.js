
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

const U14_PINS={"low_packet":{"bytes":133523,"sha256":"2130969a9aa129915a746d52f76e8446acc6f89e1943f45472d396ff83e035bb","git_blob":"673f1531eea40af95020e43cba8fb69d034150dd"},"generic_packet":{"bytes":459907,"sha256":"7a9b82f8eae306071ef88e6cdfbdc87757727a396ac83cb8b6674d1cb6ae9540","git_blob":"59dc5d5df068d112c6871856c3c0af01200eebad"},"actual_packet":{"bytes":3288845,"sha256":"1a1000796727b00143adc7b2dac7d6c03414886f992e4dc9d7afd981e7327a22","git_blob":"349dbed0b40dcbfb85d5006a6a20db55ec67caf8"},"u13_generic_packet":{"bytes":379032,"sha256":"f7ed78167309af81ae178f694b86dd9c6da4d2081071cd39ecd24aa07c6f2b52","git_blob":"39d5181b7a32b67527a20081a6a6eccdf9d5162f"},"u13_generic_review":{"bytes":113241,"sha256":"6d84120cf52e95906475b56f7856488ca499eefdd521097093288153e6d0d907","git_blob":"8d678ea751dfddac73435629a1cc46ba2cc4e96d"},"u13_actual_review":{"bytes":705024,"sha256":"7e7caf92a77e613dd2312682a3babda1b00771cfc894f75a552ecae9a6c45689","git_blob":"1591c2e09a3eafbcd3a3e41a67deab572d7cda27"},"u13_checker":{"bytes":63272,"sha256":"2afb5ea366914ccaec311405ea734da6dea48245cf1025708858dce37886a4e8","git_blob":"309d8fdbfa8db11347d8f47bc3f06ac62fc523dd"}};

const NS="P196.Direct196Nongrowth.";
const MODS={low:NS+"ElevenFiveFourMirroredOneLowTerminalRows",generic:NS+"ElevenFiveFourMirroredPairedFourteenAdvance",actual:NS+"ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedFourteenAdvance"};
const NAMES={low:["actual_reflected_mirrored_one_low_rows"],generic:["physical_mirrored_fourteen_e_only_rows","paired_first_non_nine_fourteen_advance"],actual:["actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_paired_fourteen_advance"]};
const COUNTS={low:[14],generic:[23,20],actual:[13]},INVENTORY={low:19,generic:32,actual:32},AUTHOR_COUNTS={low:57,generic:78,actual:62};
class Review{constructor(label){this.label=label;this.results=[];this.findings=[];}check(name,passed,details){const x={name,passed:!!passed};if(details!==undefined)x.details=details;this.results.push(x);if(!passed)throw Error(JSON.stringify({scope:this.label,...x}));}finding(title,evidence){this.findings.push({title,evidence});}}
function occurrences(s,x){if(!x)throw Error("empty occurrence");return s.split(x).length-1;}
function oneReplace(s,a,b){if(occurrences(s,a)!==1)throw Error("nonunique replacement "+a.slice(0,100));return s.replace(a,b);}
function renderLow(c){
 const source=c.header+c.definition+"\n\n"+Object.values(c.copies).join("")+c.bounds+c.projections+c.adapter+c.declaration+"\nend "+c.module+"\n\n#print axioms "+c.module+"."+c.endpoint+"\n";
 const pub=Object.values(publicParts(c.declaration))[0],vars=["x","t","r","q","eta","theta","phi","ul","tl","rl"],body=c.definition.slice(c.definition.indexOf(":=\n")+3).trimEnd(),mp=Object.fromEntries(vars.map((n,i)=>[n,c.row_arguments[i]])),expanded=body.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,n=>"("+mp[n]+")");
 const call="MirroredOneLowRows (u k) (T k) (R k) (Q k)\n        (carry u (L-(k+1))) (carry T (L-(k+1))) (carry R (L-(k+1)))\n        (carry u (k+1)) (carry T (k+1)) (carry R (k+1))";
 const type=c.declaration.slice(0,c.declaration.indexOf(" := by")).replace("theorem "+c.endpoint,"example");
 const example=oneReplace(type,call,"(\n"+expanded+"\n)")+" := by\n  simpa only ["+c.module+".MirroredOneLowRows] using\n    "+c.module+"."+c.endpoint+" "+c.arguments.join(" ")+"\n";
 return{source,audit:c.audit_header+example+"\n#print axioms "+c.module+"."+c.endpoint+"\n",examples:[example]};
}
function renderGeneric(c){
 const source=c.header+Object.values(c.definitions).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+Object.values(c.copied_helpers).map(s=>s.trimEnd()).join("\n\n")+"\n\n"+c.private_helpers+c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).join("\n")+"\n"+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n";
 return{source,audit:c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n",examples:c.type_examples};
}
function renderActual(c){
 const added=oneReplace(c.current_added_conclusion,c.previous_consequence,"("+c.previous_consequence+") ∧\n            ("+c.new_consequence+")");
 const expandedAdded=oneReplace(c.current_expanded_added_conclusion,c.previous_expanded_consequence,"("+c.previous_expanded_consequence+") ∧\n            ("+c.expanded_new_consequence+")");
 const goal="    (\n"+c.retained_parent_goal+"\n    ) ∧ (\n"+added+"\n    )",expandedGoal="    (\n"+c.retained_expanded_parent_goal+"\n    ) ∧ (\n"+expandedAdded+"\n    )";
 const example="example\n"+c.original_public_arguments+" :\n"+expandedGoal+" := by\n  exact "+c.endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
 return{source:c.header+c.copied_helpers+"theorem "+c.theorem+"\n"+c.original_public_arguments+" :\n"+goal+" := by\n"+c.proof+"\n#print axioms "+c.theorem+"\n\nend "+c.module+"\n",audit:c.audit_header+example+"\n#print axioms "+c.endpoint+"\n",examples:[example],goal,expandedGoal,added,expandedAdded};
}
function common(r,label,raw){
 const p=JSON.parse(raw),f=Object.fromEntries(Object.entries(p.files).map(([n,d])=>[n,d.content])),s=f[MODS[label].split(".").pop()+".lean.txt"],a=f["ImportedAudit.lean.txt"],c=JSON.parse(f["CONSTRUCTION.json"]),m=JSON.parse(f["ENDPOINTS.json"]),v=JSON.parse(f["PROVENANCE.json"]),pub=publicParts(s),decl=declarations(s),built=label==="low"?renderLow(c):label==="generic"?renderGeneric(c):renderActual(c);
 r.check("immutable packet pin",same(pinText(raw),U14_PINS[label+"_packet"]));
 r.check("exact module/source-only scope",p.module===MODS[label]&&p.status==="SOURCE_ONLY_UNCOMPILED");
 r.check("exact endpoint and argument counts",p.full_endpoints===COUNTS[label].length&&same(p.arguments,COUNTS[label]));
 r.check("complete file inventory",Object.keys(f).length===INVENTORY[label]);
 r.check("safe relative paths",Object.keys(f).every(n=>!n.startsWith("/")&&!n.split("/").includes("..")&&!n.includes("\0")));
 for(const[n,d]of Object.entries(p.files)){const x=pinText(d.content);for(const k of ["bytes","sha256","git_blob"])r.check("file "+k+": "+n,x[k]===d[k]);}
 r.check("whole source reconstructed independently",built.source===s);
 r.check("whole full audit reconstructed independently",built.audit===a);
 r.check("source/audit endpoint pins",same(pinText(s),m.source)&&same(pinText(a),m.audit)&&same(pinText(s),v.source)&&same(pinText(a),v.audit));
 r.check("exact public endpoints only",same(Object.keys(pub),NAMES[label]));
 r.check("qualified endpoint order",same(m.endpoints,NAMES[label].map(n=>MODS[label]+"."+n)));
 r.check("metadata full scope",m.full_endpoints===COUNTS[label].length&&same(m.argument_counts,COUNTS[label])&&m.audit_layout==="batched");
 r.check("literal source import list",same([...s.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),m.imports));
 r.check("literal complete imported examples",same(m.type_examples,built.examples)&&m.audit_header===c.audit_header);
 r.check("native full audit renderer exact",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===a);
 r.check("trimmed full audit renderer exact",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(n=>"#print axioms "+n).join("\n")+"\n"===a);
 r.check("full audit example and axiom counts",[...a.matchAll(/^example$/gm)].length===COUNTS[label].length&&same([...a.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),m.endpoints));
 r.check("source axiom requests complete",same([...s.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),label==="low"?m.endpoints:NAMES[label]));
 for(const opt of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])r.check("unchanged strict source/audit "+opt,occurrences(s,"set_option "+opt)===1&&occurrences(a,"set_option "+opt)===1);
 for(const pat of [/\bsorry\b/,/\badmit\b/,/^\s*axiom\s/m,/\bunsafe\b/,/\bimplemented_by\b/,/\bextern\b/,/\bnative_decide\b/,/\bby_contra\b/,/#eval/,/#reduce/])r.check("no proof escape "+pat,!pat.test(withoutComments(s)));
 const author=JSON.parse(f["AUTHOR_CHECKS.json"]);r.check("actual author static report preserved",author.checks_passed===AUTHOR_COUNTS[label]&&author.checks.length===AUTHOR_COUNTS[label]&&author.checks.every(x=>x.pass)&&author.native_runs===0);
 for(let i=0;i<NAMES[label].length;i++){const d=pub[NAMES[label][i]],ex=auditParts(m.type_examples[i]);r.check("explicit argument count "+d.name,d.binders.length===COUNTS[label][i]);r.check("audit binder names/order "+d.name,same(d.binders.map(x=>x[0]),ex.binders.map(x=>x[0])));const args=d.binders.map(x=>x[0]).join(" ");r.check("literal full endpoint application "+d.name,ex.proof.trim()===(label==="low"?"simpa only ["+MODS.low+".MirroredOneLowRows] using\n    "+m.endpoints[i]+" "+args:"exact "+m.endpoints[i]+" "+args));}
 return{p,f,s,a,c,m,v,pub,decl,built};
}
function report(r,b,programPin,extra){
 return{schema:"p196-independent-u14-source-review-v1",status:"PASS_SOURCE_API_FULL_TYPE_STATIC_ONLY",reviewer:"verification_route",source_author:"direct196_frontier",delegation:"Root assigned independent U14 point, generic and actual source/API/mathematics review.",module:b.p.module,packet:U14_PINS[r.label+"_packet"],source:pinText(b.s),audit:pinText(b.a),full_endpoints:b.m.full_endpoints,endpoints:b.m.endpoints,argument_counts:b.m.argument_counts,checks:r.results.length,all_checks_pass:r.results.every(x=>x.passed),results:r.results,findings_count:r.findings.length,findings:r.findings,complete_public_declarations:b.pub,complete_literal_audit_examples:b.m.type_examples,file_inventory:Object.fromEntries(Object.entries(b.p.files).map(([n,d])=>[n,{bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob}])),input_pins:U14_PINS,executed_program:programPin,execution:{pure_javascript_data_checks:true,host_python:false,lean:0,native:0,provider_original:0,ref:0,main:0,assignment_searches:0},limits:["Independent source/API review is not kernel/native verification.","Previously accepted proof bodies and existing approvals are reused without rebuilding any old dependency or reading provider originals.","Row checks map only the explicit accepted seven rows to the supplied six rows; no new assignment search is performed.","The complete generic public types and new actual consequence are independently normalized; unchanged large prior actual statements remain byte-exact."],...extra};
}


function reviewLow(r,b){
 const{f,c,s,m,v,pub,decl}=b,old=f["context/AcceptedE17R3.lean.txt"],admission=JSON.parse(f["context/AcceptedE17R3.ROOT_ACCEPTANCE.json"]),names=["back_equation","mirrored_upper_sixteen_values","scalar_mirrored_seven_rows"];
 r.check("genuine existing E17 Root authority",pinText(f["context/AcceptedE17R3.ROOT_ACCEPTANCE.json"]).git_blob==="f93b69f1ed46931473590e7d7ee4aa929a54ff2d");
 r.check("whole accepted E17 source pin",same(pinText(old),admission.source)&&admission.source.git_blob==="1759466e0858008f23e6d2e4315880c19ca0e60d");
 r.check("genuine100-check full1 admission",admission.status==="PASS_ORIGINAL_COMPILE_SAME_OBJECT_REPLAY_FULL1_AXIOMS"&&admission.all_checks_pass&&admission.checks_count===100&&admission.checks.length===100&&admission.checks.every(x=>x.pass));
 r.check("actual accepted run/module identity",admission.module===NS+"ElevenFiveFourMirroredSeventeenNineIncoming"&&admission.run===51951524217&&admission.job===160624276555&&admission.attempt===1);
 r.check("same object through original three stages",same(admission.native_records.map(x=>x.stage),["compile","replay","audit"])&&admission.native_records.every(x=>x.status==="PASS"&&x.exit_code===0&&x.object_sha256===admission.object.sha256));
 r.check("sole accepted E17 literal import",same(m.imports,[admission.module]));
 r.check("accepted provenance source/admission exact",same(v.accepted_supplier.source,admission.source)&&v.accepted_supplier.acceptance===pinText(f["context/AcceptedE17R3.ROOT_ACCEPTANCE.json"]).git_blob);
 r.check("three exact accepted private copies",same(Object.keys(c.copies),names));
 for(const n of names){const raw=f["copied/"+n+".lean.txt"];r.check("literal accepted helper "+n,raw.trimEnd()===rawDeclaration(old,n));r.check("current helper exact "+n,rawDeclaration(s,n)===rawDeclaration(old,n)&&c.copies[n]===raw);r.check("helper provenance pin "+n,same(v.copied_private_helpers.find(x=>x.name===n).pin,pinText(raw)));}
 const oldBounded=f["context/OriginalActualMirroredBounded.lean.txt"];
 r.check("exact accepted physical proof fragment",oldBounded.trimEnd()===rawDeclaration(old,"actual_mirrored_bounded").replace(/^private /,""));
 const current=pub[NAMES.low[0]],previous=Object.values(publicParts(oldBounded))[0];
 const expectedNames="u L k hu hk hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB".split(" ");
 r.check("exact fourteen physical arguments",same(current.binders.map(x=>x[0]),expectedNames));
 r.check("physical low ports110",same(current.binders.filter(x=>["hUL","hTL","hRL"].includes(x[0])),[["hUL","carry u k=1"],["hTL","carry (nextColumns u L) k=1"],["hRL","carry (nextColumns (nextColumns u L) L) k=0"]]));
 r.check("physical back ports101",same(current.binders.filter(x=>["hUB","hTB","hRB"].includes(x[0])),[["hUB","carry u (L-k)=1"],["hTB","carry (nextColumns u L) (L-k)=0"],["hRB","carry (nextColumns (nextColumns u L) L) (L-k)=1"]]));
 const sameOld=previous.binders.filter(x=>x[0]!=="hUpper").map(([n,t])=>[n,n==="hUL"?"carry u k=1":t]);
 r.check("only old upper-bound removed and U-low changed",same(current.binders,sameOld));
 const rows=JSON.parse(f["SUPPLIED_ROWS.json"]),vars=["x","t","r","q","eta","theta","phi","ul","tl","rl"],rowText=row=>"("+row.map((n,i)=>vars[i]+"="+n).join(" ∧ ")+")";
 r.check("complete six-row result literal",same(normal(decl.MirroredOneLowRows.body),normal(rows.actual.map(rowText).join(" ∨ "))));
 r.check("whole accepted seven rows literal",same(normal(declarations(old).MirroredSeventeenRows.body),normal(rows.accepted.map(rowText).join(" ∨ "))));
 r.check("literal expected six actual rows",same(rows.actual,[[11,4,9,9,1,0,1,1,0,0],[12,6,14,9,1,1,1,1,0,1],[13,7,15,10,0,0,0,1,0,1],[13,7,15,11,0,0,1,1,0,1],[13,8,17,14,1,0,0,1,0,1],[14,9,9,9,0,0,1,1,1,0]]));
 const mapping=[[1,1,0],[2,1,1],[3,0,2],[4,0,3],[5,1,4],[6,0,5]];
 for(const[oldIndex,actualInner,newIndex]of mapping){const mapped=[...rows.accepted[oldIndex]];if(actualInner===1)mapped[0]-=1;mapped[4]=actualInner;r.check("literal accepted-row shadow projection "+oldIndex+" to "+newIndex,same(mapped,rows.actual[newIndex]));}
 r.check("only supplied rows mapped; no assignment search",mapping.length===6&&new Set(mapping.map(x=>x[2])).size===6);
 r.check("zero-inner impossible old x9 eliminated",decl.shadow_zero_rows.body.includes("have hActual : x=9 := h.1")&&decl.shadow_zero_rows.header.includes("(hLower : 10≤x)"));
 r.check("one-inner exact successor cancellation",occurrences(decl.shadow_one_rows.body,"Nat.succ.inj hX")===3);
 for(const[n,polarity]of [["shadow_zero_rows","(1:Nat)=0"],["shadow_one_rows","(0:Nat)=1"]])r.check(n+" excludes only mismatching accepted inner ports",decl[n].body.includes(polarity)&&occurrences(decl[n].body,"h.2.2.2.2.1")=== (n==="shadow_zero_rows"?3:4));
 const bound=decl.one_low_bounds;
 r.check("bound uses actual18 and real quotient constraints",bound.header.includes("(hx : x≤18)")&&bound.header.includes("(hxBack : 1=(x+eta)/10)")&&bound.header.includes("(htBack : 0=(t+theta)/10)")&&bound.header.includes("(hT : t=(x+1)%10+(x+eta)%10)"));
 r.check("bound retains real low quotient",bound.header.includes("9≤x ∧ x≤14 ∧ (x+1)/10=1")&&bound.body.includes("Nat.mod_add_div (x+1) 10")&&bound.body.includes("Nat.mod_add_div (x+eta) 10"));
 r.check("zero-inner shadow exact commuting remainders",decl.scalar_one_low_shadow.body.includes("hTActual.trans (Nat.add_comm _ _)")&&decl.scalar_one_low_shadow.body.includes("mirrored_upper_sixteen_values x t r 1 theta phi"));
 r.check("one-inner shadow shifts only scalar coefficient",decl.scalar_one_low_shadow.body.includes("mirrored_upper_sixteen_values (x+1) t r 0 theta phi")&&decl.scalar_one_low_shadow.body.includes("scalar_mirrored_seven_rows (x+1) t r q 0 theta phi ul tl rl"));
 r.check("zero-inner low carry equality exact",decl.scalar_one_low_shadow.body.includes("hUL.trans (hBounds.2.2.trans hZero.2.symm)"));
 r.check("one-inner unchanged low carry quotient",decl.scalar_one_low_shadow.body.includes("have hULShadow : ul=(x+1)/10 := hUL"));
 r.check("bounds derived rather than physical extra premise",current.proof.includes("(hu.2.2.1 k hk) hEta hTheta hPhi")&&!current.binders.some(x=>x[0]==="hUpper"));
 for(const[name,text]of [["actual U inner","let eta := carry u (L-(k+1))"],["actual T inner","let theta := carry T (L-(k+1))"],["actual R inner","let phi := carry R (L-(k+1))"],["U emission","change T k=(u k+carry u k)%10+(u k+eta)%10 at hTF"],["T emission","change R k=(T k+carry T k)%10+(T k+theta)%10 at hRF"],["R emission","change Q k=(R k+carry R k)%10+(R k+phi)%10 at hQF"],["U next low","have hUNext : carry u (k+1)=(u k+1)/10"],["T next low","have hTNext : carry T (k+1)=(T k+1)/10"],["R next low","have hRNext : carry R (k+1)=R k/10"]])r.check(name+" from SAME actual coefficient/carry",current.proof.includes(text));
 r.check("complete nongrowth chain gives same widths",current.proof.includes("NormalizationBridge.admissible_next u L hu")&&current.proof.includes("NormalizationBridge.admissible_next T L hTAdm")&&["hTF","hRF","hQF"].every(n=>current.proof.includes("have "+n+" := folded_emission_no_overflow")));
 const defs=definitionMap([{source:c.definition,namespace:MODS.low}]),ex=auditParts(m.type_examples[0]);
 for(let i=0;i<14;i++)r.check("independent full audit argument "+current.binders[i][0],same(normal(current.binders[i][1],defs),normal(ex.binders[i][1],defs)));
 r.check("independent whole14 result expansion",same(normal(current.goal,defs),normal(ex.goal,defs)));
 r.check("full audit no hidden row predicate",!/\bMirroredOneLowRows\b/.test(ex.header));
 const findings=[
 ["Accepted table reused","Three private declarations are exact copies from genuinely accepted E17R3 source1759466e, whose original f93 admission and same-object three-stage receipt remain bound."],
 ["Actual low110/back101","Every physical port is the actual carry of the same U/T/R row at k or its widthL reflection. The function and carry witnesses never change."],
 ["No extra coefficient bound","The previous public≤16 premise is removed. Admissibility supplies≤18, and actual U/T reflected quotient constraints derive9≤x≤14 and next U-low1."],
 ["Symbolic bound","Since both x+1 and x+eta divide by10 to1, the actual T emission is2x+eta−19. T-back0 gives T≤9, hence x≤14."],
 ["Zero-inner shadow","For actual eta0, x≥10 and the two remainders commute. The accepted table is applied to temporary eta1 with the same x; both x/10 and(x+1)/10 equal1."],
 ["One-inner shadow","For actual eta1, the accepted table uses temporary coefficient x+1 and inner0. Both emissions and the actual low quotient are identical; no actual row is replaced."],
 ["Exact six rows","Only the explicit accepted seven-row table is projected. The low110/back101 result is exactly U11/Q9, U12/Q9, three U13/Q10/11/14 rows, and U14/Q9, with all ten correlated fields retained."],
 ["Impossible shadow arms","The old x9/inner1 row is removed only by actual x≥10; every other rejected arm contradicts the explicit temporary inner port. Surviving x+1 equalities use Nat.succ.inj."],
 ["All actual recurrences","The source derives U/T/R emission equations, reflected equations and outgoing low quotients at the real widthL before applying the scalar adapter."],
 ["Full14 type","The complete public14-argument type independently normalizes to the literal expanded audit. No selected exit, future room, A-history or actual196 theorem is claimed here."],
 ["Source-only status","The checker maps the supplied rows and frozen text only. No new scalar assignment search, native stage, accepted rebuild, binary read or provider/ref action occurs."]
 ];findings.forEach(([t,e])=>r.finding(t,e));
 return{defs,accepted_source:pinText(old),accepted_admission:pinText(f["context/AcceptedE17R3.ROOT_ACCEPTANCE.json"]),rows:rows.actual,projection:mapping,complete_type_normalized_pin:pinText(JSON.stringify(normal(current.goal,defs)))};
}


function reviewGeneric(r,b,low,lowReview,I){
 const{f,c,s,m,v,pub,decl}=b,priorPacket=JSON.parse(I.u13_generic_packet),pf=Object.fromEntries(Object.entries(priorPacket.files).map(([n,d])=>[n,d.content])),priorReview=JSON.parse(I.u13_generic_review);
 r.check("genuine completed394+21 U13 review",priorReview.checks===394&&priorReview.findings_count===21&&priorReview.all_checks_pass&&priorReview.results.every(x=>x.passed));
 r.check("exact retained U13 source/audit",same(pinText(f["context/PairedThirteen.lean.txt"]),priorReview.source)&&same(pinText(f["context/PairedThirteen.ImportedAudit.lean.txt"]),priorReview.audit));
 r.check("prior packet and provenance agree",priorPacket.module===priorReview.module&&same(priorReview.packet,U14_PINS.u13_generic_packet)&&v.parent.packet===priorReview.packet.git_blob&&same(v.parent.source,priorReview.source)&&same(v.parent.audit,priorReview.audit));
 r.check("literal complete U13 construction retained",f["context/PairedThirteen.CONSTRUCTION.json"]===pf["CONSTRUCTION.json"]);
 r.check("literal current six-row supplier source/audit",f["context/OneLowTerminalRows.lean.txt"]===low.s&&f["context/OneLowTerminalRows.ImportedAudit.lean.txt"]===low.a);
 r.check("literal six-row definition",f["context/MirroredOneLowRows.lean.txt"]===low.c.definition);
 r.check("point supplier14 arguments current exact",v.point.packet===U14_PINS.low_packet.git_blob&&same(v.point.source,pinText(low.s))&&v.point.argument_count===14);
 r.check("exact three literal imports",same(m.imports,[priorReview.module,MODS.low,NS+"ElevenFiveFourSeventeenNineFollowing"]));
 const acceptedRaw=f["context/AcceptedFollowing.ROOT_ACCEPTANCE.json"],acceptedRoot=JSON.parse(acceptedRaw),accepted=acceptedRoot.accepted.find(x=>x.module===NS+"ElevenFiveFourSeventeenNineFollowing"),acceptedSource=f["context/AcceptedSeventeenNineFollowing.lean.txt"];
 r.check("genuine existing accepted Following approval",pinText(acceptedRaw).git_blob==="03b3cfbcac3d9c4809a475b0195cf8f882ece29d"&&acceptedRoot.status==="ACCEPTED_ORIGINAL_TWO_MODULES_FULL4"&&acceptedRoot.check_count===166&&acceptedRoot.checks.length===166&&acceptedRoot.checks.every(x=>x.pass));
 r.check("existing accepted Following source exact",accepted.status==="ACCEPTED_ORIGINAL_COMPILE_REPLAY_FULL_TYPE_AUDIT"&&same(pinText(acceptedSource),accepted.source)&&accepted.source.git_blob==="1594aff08d7fbc74d94a872158bfecc8def2572e");
 r.check("accepted Following actual same-object stages",accepted.run===51924976775&&accepted.job===160540791775&&accepted.attempt===1&&accepted.native_processes===3&&accepted.old_native_processes===0&&same(accepted.records.map(x=>x.stage),["compile","replay","audit"])&&accepted.records.every(x=>x.status==="PASS"&&x.exit_code===0&&x.object_sha256===accepted.object.sha256));
 r.check("Following provenance exact original approval/object",v.accepted_following.acceptance===pinText(acceptedRaw).git_blob&&same(v.accepted_following.source,accepted.source)&&same(v.accepted_following.recorded_object,accepted.object));
 const following=publicParts(acceptedSource).actual_low_one_zero_one_back_one_following,followingAudit=auditParts(accepted.full_types[0]);
 r.check("exact accepted15-argument point and full type",following.binders.length===15&&same(following.binders,followingAudit.binders)&&same(normal(following.goal),normal(followingAudit.goal)));
 const followingFields=splitOp(normal(following.goal),"∧");r.check("accepted point second result is Q0",same(followingFields[1],normal("let T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\nQ k=0")));
 const helpers=["back_equation","growth_identity","incoming_a_base","matched_frame_balance","matched_e_step","matched_aliases","paired_start_before_stop","selected_nine_strict","twelve_next_room"];
 r.check("exact nine reused helper names",same(Object.keys(c.copied_helpers),helpers));
 for(const n of helpers){
 const origin=n==="twelve_next_room"?pf["context/PairedTwelveExit.lean.txt"]:f["context/PairedThirteen.lean.txt"],raw=f["copied/"+n+".lean.txt"];
 r.check("literal reviewed helper "+n,raw.trimEnd()===rawDeclaration(origin,n)&&rawDeclaration(s,n)===rawDeclaration(origin,n));
 r.check("helper construction/provenance exact "+n,c.copied_helpers[n]===raw&&same(v.copied_helpers.find(x=>x.name===n).pin,pinText(raw)));
 }
 r.check("whole recorded U12 helper block retained",pf["context/PairedTwelveExit.lean.txt"].includes(f["context/PairedTwelve.private_helpers.lean.txt"].trimEnd()));
 r.check("literal original pair definitions unchanged",f["context/PairedFirstExit.definitions.json"]===pf["context/PairedFirstExit.definitions.json"]);
 const firstDefs=JSON.parse(f["context/PairedFirstExit.definitions.json"]),u12c=JSON.parse(pf["context/PairedTwelveExit.CONSTRUCTION.json"]),u13c=JSON.parse(pf["CONSTRUCTION.json"]);
 const defs=definitionMap([
 {source:Object.values(firstDefs).join("\n"),namespace:NS+"ElevenFiveFourMirroredPairedFirstExit"},
 {source:pf["context/PairedTerminal.lean.txt"],namespace:NS+"ElevenFiveFourMirroredPairedTerminal"},
 {source:low.f["context/AcceptedE17R3.lean.txt"],namespace:NS+"ElevenFiveFourMirroredSeventeenNineIncoming"},
 {source:Object.values(u12c.definitions).join("\n"),namespace:u12c.module},
 {source:Object.values(u13c.definitions).join("\n"),namespace:u13c.module},
 {source:low.c.definition,namespace:MODS.low},
 {source:Object.values(c.definitions).join("\n"),namespace:MODS.generic}
 ]);
 r.check("exact three new definitions",same(Object.keys(c.definitions),["MirroredOneLowIncoming","MirroredFourteenFollowingProfile","MirroredPairedFourteenAdvanceProfile"]));
 const incoming=[11,12,13,14].map(x=>{const base=x-6;return"(u q="+x+" ∧ e q="+base+"+9*carry e (E-q) ∧ carry e (q+1)=carry e (E-q) ∧ ((e q="+base+" ∧ carry e (E-q)=0 ∧ carry e (q+1)=0) ∨ (e q="+(base+9)+" ∧ carry e (E-q)=1 ∧ carry e (q+1)=1)))";});
 r.check("complete four incoming E-correlations",same(normal(decl.MirroredOneLowIncoming.body),normal(incoming.join(" ∨ "))));
 const incomingArms=splitOp(normal(decl.MirroredOneLowIncoming.body),"∨");r.check("exact four E families",incomingArms.length===4);for(let i=0;i<4;i++)r.check("complete E-family "+[11,12,13,14][i],same(incomingArms[i],normal(incoming[i])));
 const expectedFollowing="let q := p+1\nlet T := nextColumns u L\nlet R := nextColumns T L\nlet Q := nextColumns R L\ne p=6+9*carry e (E-p) ∧ carry e q=carry e (E-p) ∧ ((e p=6 ∧ carry e (E-p)=0 ∧ carry e q=0) ∨ (e p=15 ∧ carry e (E-p)=1 ∧ carry e q=1)) ∧ MirroredOneLowRows (u q) (T q) (R q) (Q q) (carry u (L-(q+1))) (carry T (L-(q+1))) (carry R (L-(q+1))) (carry u (q+1)) (carry T (q+1)) (carry R (q+1)) ∧ MirroredOneLowIncoming e u E q";
 r.check("complete E6/15 and six-row physical profile",same(normal(decl.MirroredFourteenFollowingProfile.body),normal(expectedFollowing)));
 const expectedPaired="p+2<E ∧ p<selected ∧ MirroredFourteenFollowingProfile e u E L p ∧ u (p+1)≠12 ∧ ((p+1<selected ∧ (u (p+1)=11 ∨ u (p+1)=14)) ∨ (p+1=selected ∧ u (p+1)=13))";
 r.check("exact strict/equality selected alternatives",same(normal(decl.MirroredPairedFourteenAdvanceProfile.body),normal(expectedPaired)));
 const types=[];for(let i=0;i<c.declarations.length;i++){const d=c.declarations[i],pd=pub[d.name],ex=auditParts(m.type_examples[i]);r.check(d.name+" entire header and proof",pd.header===d.arguments+" :\n"+d.goal&&pd.proof===d.proof.trimEnd());for(let j=0;j<pd.binders.length;j++)r.check(d.name+" full parameter "+pd.binders[j][0],same(normal(pd.binders[j][1],defs),normal(ex.binders[j][1],defs)));r.check(d.name+" whole literal audit expansion",same(normal(pd.goal,defs),normal(ex.goal,defs)));r.check(d.name+" no hidden audit profiles",!/\b(?:Mirrored[A-Z][A-Za-z0-9_]*|PairedTerminalProfile)\b/.test(ex.header));types.push({endpoint:m.endpoints[i],full_type:pinText(JSON.stringify(normal(pd.goal,defs)))});}
 const paired=pub[NAMES.generic[1]],oldPaired=publicParts(f["context/PairedThirteen.lean.txt"]).paired_first_non_nine_thirteen_advance;
 r.check("all twenty original generic hypotheses exact",same(paired.binders,oldPaired.binders));
 r.check("whole prior U13/U12/terminal/pair result retained",same(splitOp(normal(paired.goal,defs),"∧")[0],normal(oldPaired.goal,defs)));
 r.check("physical23 arguments exactly actual E/U and local cuts",same(pub[NAMES.generic[0]].binders.map(x=>x[0]),"e u E L p he hu hEL heg heu hU0 hT0 hR0 hRoom hEP hELQ hUL hUB hTL hTB hRL hRB hQCover".split(" ")));


 const expectedPrivate=["fourteen_terminal_fields","fourteen_index_rooms","selected_prefix_cover","zero_not_cover","matched_six_upper","one_low_twelve_fields","one_low_incoming_twelve","nine_not_exit","one_low_positions","following_twelve_impossible","before_not_strict"];
 r.check("exact eleven new private lemmas",same(Object.keys(declarations(c.private_helpers)),expectedPrivate));
 const physical=pub[NAMES.generic[0]].proof,pairedProof=paired.proof,impossible=decl.following_twelve_impossible.body;
 const terminalFields=decl.fourteen_terminal_fields;
 for(const text of ["carry u (L-(p+1))=1","carry (nextColumns u L) (L-(p+1))=0","carry (nextColumns (nextColumns u L) L) (L-(p+1))=1","carry u (p+1)=1","carry (nextColumns u L) (p+1)=1","carry (nextColumns (nextColumns u L) L) (p+1)=0"])r.check("strict U14 retained actual terminal field "+text,terminalFields.header.includes(text));
 r.check("terminal strict branches preserve only actual U14 row",terminalFields.body.includes("rcases hBefore.2 with hTwelve | hThirteen | hFourteenRow")&&terminalFields.body.includes("⟨_hU,_hT,_hR,_hQ,hUB,hTB,hRB,hUL,hTL,hRL⟩")&&terminalFields.body.includes("(Nat.ne_of_lt hStrict) hEqual.1"));
 r.check("strong next room derived from actual T port",pairedProof.includes("twelve_next_room T E L p hEL hRoom hTTwo hTBq"));
 r.check("physical room kept explicit, paired room not added",pub[NAMES.generic[0]].binders.some(x=>same(x,["hRoom","p+2<E"]))&&!paired.binders.some(x=>x[0]==="hRoom"));
 r.check("exact successor q selected cover",pairedProof.includes("have hQBefore : q≤selected := Nat.succ_le_of_lt hStrictAt")&&pairedProof.includes("selected_prefix_cover Q start q selected"));
 const selectedDecl=declarations(Object.values(firstDefs).join("\n")).MirroredSelectedExit,selectedParts=splitOp(normal(selectedDecl.body,defs),"∧");
 r.check("complete original selected certificate has eleven fields",selectedParts.length===11);
 r.check("selected cut projection retains Q10/11/14",same(selectedParts[2],normal("MirroredThirdRow u L selected=10 ∨ MirroredThirdRow u L selected=11 ∨ MirroredThirdRow u L selected=14",defs)));
 r.check("selected prefix projection retains every original column",same(selectedParts[10],normal("∀ j, start≤j → j<selected → MirroredThirdRow u L j=9",defs)));
 r.check("selected-prefix lemma both equality and strict branches",decl.selected_prefix_cover.body.includes("by_cases hEq : i=selected")&&decl.selected_prefix_cover.body.includes("exact Or.inr hExit")&&decl.selected_prefix_cover.body.includes("exact Or.inl (hPrefix i hStart hStrict)"));
 r.check("physical SAME low110 point exact14 application",physical.includes("u L q hu hqL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB")&&occurrences(physical,"actual_reflected_mirrored_one_low_rows")===1);
 r.check("physical full current profile fields retained",physical.includes("refine ⟨hEP,hELQ,hPreviousAliases,hRows,?_⟩"));
 for(const[x,base]of [[11,5],[12,6],[13,7],[14,8]]){
 r.check("actual E transport for U"+x,physical.includes("matched_e_step e E q 6 "+base+" he")&&physical.includes("((heu q hqL).trans h"+x+")"));
 r.check("actual E alternatives for U"+x,physical.includes("(carry e (q+1)) "+base+" hBackBound hAt.1 hAt.2"));
 }
 r.check("matched current E6/15 derived at strict U14",pairedProof.includes("matched_e_step e E p 8 6 he")&&pairedProof.includes("((heu p hpL).trans hFourteenAt)"));
 r.check("same preceding E8/17 frame ports",pairedProof.includes("e (p-1)=8+9*carry e (E-(p-1))")&&pairedProof.includes("carry e p=carry e (E-(p-1))"));
 const twelve=decl.one_low_twelve_fields;
 r.check("U12 full outgoing cut extraction",twelve.header.includes("q=9 ∧ eta=1 ∧ theta=1 ∧ phi=1 ∧ ul=1 ∧ tl=0 ∧ rl=1")&&twelve.body.includes("exact ⟨hQ,hEta,hTheta,hPhi,hUL,hTL,hRL⟩"));
 r.check("U12 incoming E6/15 full equation",decl.one_low_incoming_twelve.header.includes("e q=6+9*carry e (E-q)")&&decl.one_low_incoming_twelve.body.includes("exact h12.2.1"));
 const upper=decl.matched_six_upper;
 r.check("upper16 from real next-column growth only",upper.header.includes("(hDigit : digit≤9)")&&upper.header.includes("(hInner : inner≤1)")&&upper.header.includes("(hGrowth : value+10*beta=digit+(6+9*beta)+inner)")&&upper.header.includes("value≤16"));
 r.check("same q+1 has required E/L room",impossible.includes("let r := q+1")&&impossible.includes("have hrE : r<E := hRoom")&&impossible.includes("Nat.lt_trans hrE (Nat.lt_succ_self E)"));
 r.check("upper16 derives from actual E output/inner",impossible.includes("growth_identity e E r he heg (Nat.zero_lt_succ q) hrE")&&impossible.includes("rw [hIndex,heu r hrL,hEQ] at hGrowth")&&impossible.includes("(carry e (E-q)) (carry e (E-r)) (output_bounded e r) hEInner hGrowth"));
 r.check("accepted Following15 called once with real ports and derived upper",occurrences(impossible,"ElevenFiveFourSeventeenNineFollowing.actual_low_one_zero_one_back_one_following")===1&&impossible.includes("u L r hu hrL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUpper"));
 r.check("only accepted Q0 consequence is used",impossible.includes("have hZero : MirroredThirdRow u L r=0 := hFollowing.2.1"));
 r.check("U12 row Q9 makes q strictly before original selected",impossible.includes("selected_nine_strict (MirroredThirdRow u L) q selected")&&impossible.includes("hBefore hSelected.2.2.1 hQq"));
 r.check("next r before-or-equal selected derived",impossible.includes("have hRBefore : r≤selected := Nat.succ_le_of_lt hStrict"));
 r.check("actual selected prefix or equality forbids Q0",impossible.includes("selected_prefix_cover (MirroredThirdRow u L) start r selected")&&impossible.includes("(Nat.le_trans hStart (Nat.le_succ q)) hRBefore")&&impossible.includes("exact zero_not_cover (MirroredThirdRow u L r) hZero hCover"));
 r.check("only U12 successor is excluded",pairedProof.includes("have hNotTwelve : u q≠12 := by")&&pairedProof.includes("hU0 hT0 hR0 hStrong hRows hIncoming hStartQ hQBefore hOriginal.1 hTwelve"));
 r.check("strict/equality result preserves entire profile",pairedProof.includes("refine ⟨hStrong,hStrictAt,hProfile,hNotTwelve,?_⟩"));
 r.check("strict successor U11 or U14",pairedProof.includes("exact Or.inl ⟨hNextStrict,hPositions.1 hQq⟩"));
 r.check("same selected equality successor U13",pairedProof.includes("have hNextEqual := before_not_strict q selected hQBefore hNextStrict")&&pairedProof.includes("exact Or.inr ⟨hNextEqual,hPositions.2 hExitAt⟩"));
 r.check("whole parent exact20 call",pairedProof.includes("e u E L start k selected he hu hEL heg heu hU0 hT0 hR0 hTTwo\n    hPrefixTwo hPrefixThree hStart hOriginal")&&pairedProof.includes("refine ⟨hWhole,?_⟩"));
 r.check("every original stop witness retained",pairedProof.includes("intro n hStop hFourteen hStrict")&&pairedProof.includes("let previous := k+2*n")&&pairedProof.includes("let p := previous+1"));
 r.check("no changed selected or added existential witness",!/\b(?:choose|classical\s+choose)\b/.test(pairedProof)&&occurrences(pairedProof,"intro n hStop")===1);
 r.check("source-only runtime scope exact",same(v.runtime_actions,{native:0,provider:0,ref:0,main:0}));


 const findings=[
 ["Whole reviewed U13 parent","The exact completed394+21 source/audit authority and all twenty public premises remain. The entire U13/U12/paired/terminal result is the first conjunct."],
 ["Strict U14 scope","The theorem strengthens every original n/stop only when U_p14 and p<selected. Equality-at-selected and all other old alternatives remain unchanged."],
 ["Derived next room","The actual strict U14 terminal row has reflected T carry0 at L−(p+1). Combined with T-low2=1 and p+1<E, this rules out E=p+2 and yields p+2<E."],
 ["Actual outgoing ports","The strict U14 row supplies the same successor low110/back101 ports. No temporary scalar shadow changes the physical coefficient function."],
 ["Full six-row supplier","The new independently reviewed fourteen-argument point gives all six complete successor rows with every outgoing carry; none is silently dropped from the physical profile."],
 ["Current E6/E15 frame","The actual E-growth identity, old matched E8/E17 frame and U_p14 derive E_p6+9back and next-low=back. Both E6/0/0 andE15/1/1 remain."],
 ["All four E successor families","At q, U11/12/13/14 yield bases5/6/7/8 and both matched zero/one reflected-carry alternatives, using the existing exact matched_e_step helper."],
 ["Real selected coverage","Because p<selected, q≤selected. The existing start guard and complete original prefix give Q_q9 or the same selected Q10/11/14; no extra room or exit assumption is added."],
 ["U12 row ports retained","The candidate U_q12 row has Q_q9, outgoing low101/back111 and the matched E_q6/E15 frame."],
 ["Upper16 derived internally","At r=q+1, actual growth gives U_r+beta=output_e(r)+6+inner. Output≤9 and actual inner≤1 imply U_r≤16; the accepted following point receives this derived bound."],
 ["Accepted Following reused","The genuine03b3 full3 approval/source17633 and same-object original stages are bound. Only its fifteen-argument actual low101/back111 point is applied, without rerunning an old proof."],
 ["Precise U12 contradiction","Q_q9 makes q<selected. Thus r≤selected, where the original certificate forces Q_r in9/10/11/14. The accepted point yields Q_r0, excluding only this U12 successor branch."],
 ["Strict successor alternatives","After U12 exclusion, Q_q9 leaves exactly U_q11 orU_q14. The result preserves both complete rows and all E aliases."],
 ["Equality successor alternatives","When q=selected, Q_q10/11/14 leaves U_q13, retaining all three corresponding correlated rows. The selected witness is unchanged."],
 ["Actual widths and indices","Every E carry uses widthE; every U/T/R carry uses widthL. q=p+1,r=p+2 room is derived before actual recurrences are used."],
 ["Complete full23/full20 audits","Every public parameter and entire result independently normalizes to the literal expanded imported audit, including all prior paired witnesses and new six-row/E-family fields."],
 ["No recurrence or A claim","The source asserts no A-base propagation, repeated low110/back101 classifier, or fixed upper selected-distance bound."],
 ["Source-only qualification","The review uses frozen source and existing admissions. No Lean/native verification, old supplier rebuild, original-provider acquisition or ref/main action occurs."]
 ];findings.forEach(([t,e])=>r.finding(t,e));
 return{defs,full_types:types,accepted_following:{approval:pinText(acceptedRaw),source:accepted.source,object:accepted.object,endpoint:accepted.endpoints[0],full_type:accepted.full_types[0]},low_supplier:{packet:U14_PINS.low_packet,source:pinText(low.s),full_type:lowReview.complete_type_normalized_pin},incoming_families:incoming};
}


function reviewActual(r,b,generic,gd,I){
 const{f,c,s,a,m,v,pub,decl}=b,prior=JSON.parse(I.u13_actual_review),parent=f["context/CurrentActualParent.lean.txt"],parentAudit=f["context/CurrentActualParent.ImportedAudit.lean.txt"],parentPub=Object.values(publicParts(parent))[0],current=Object.values(pub)[0],parentEx=auditParts(prior.complete_literal_audit_examples[0]),ex=auditParts(m.type_examples[0]),defs=gd.defs;
 r.check("genuine completed U13 actual255+18 authority",prior.checks===255&&prior.findings_count===18&&prior.all_checks_pass&&prior.results.every(x=>x.passed));
 r.check("whole current parent source/audit exact",same(pinText(parent),prior.source)&&same(pinText(parentAudit),prior.audit)&&same(v.parent.source,prior.source)&&same(v.parent.audit,prior.audit));
 r.check("parent immutable packet identity",v.parent.packet===prior.packet.git_blob);
 r.check("whole reviewed parent construction context exact",same(pinText(f["context/CurrentActualParent.CONSTRUCTION.json"]),prior.file_inventory["CONSTRUCTION.json"]));
 r.check("whole original literal audit example retained",parentAudit.includes(prior.complete_literal_audit_examples[0])&&[...parentAudit.matchAll(/^example$/gm)].length===1);
 for(const[local,raw]of [["context/PairedFourteenAdvance.lean.txt",generic.s],["context/PairedFourteenAdvance.ImportedAudit.lean.txt",generic.a],["context/PairedFourteenAdvance.ENDPOINTS.json",generic.f["ENDPOINTS.json"]],["context/MirroredOneLowRows.lean.txt",generic.f["context/MirroredOneLowRows.lean.txt"]],["context/PairedFirstExit.definitions.json",generic.f["context/PairedFirstExit.definitions.json"]],["expand_paired.mjs",generic.f["expand_paired.mjs"]],["expand_fourteen.mjs",generic.f["expand_fourteen.mjs"]]])r.check("literal current generic context "+local,f[local]===raw);
 r.check("full current U14 definitions exact",same(JSON.parse(f["context/FourteenAdvance.definitions.json"]),generic.c.definitions));
 r.check("generic endpoint20/source/audit binding",v.generic_supplier.packet===U14_PINS.generic_packet.git_blob&&v.generic_supplier.module===MODS.generic&&v.generic_supplier.arguments===20&&v.generic_supplier.endpoint===NAMES.generic[1]&&same(v.generic_supplier.source,pinText(generic.s))&&same(v.generic_supplier.audit,pinText(generic.a)));
 const oldc=JSON.parse(f["context/CurrentActualParent.CONSTRUCTION.json"]);
 r.check("literal inherited helper block",c.copied_helpers===oldc.copied_helpers&&c.copied_helpers===f["copied/InitialLowTwoHelpers.lean.txt"]);
 for(const n of ["reflected_carry","nongrowth_equation","initial_successor_low_two"])r.check("same inherited helper "+n,rawDeclaration(s,n)===rawDeclaration(parent,n)&&rawDeclaration(c.copied_helpers,n)===rawDeclaration(parent,n));
 r.check("only three inherited helpers and new intended theorem",same(Object.keys(decl),["reflected_carry","nongrowth_equation","initial_successor_low_two",NAMES.actual[0]]));
 r.check("original13 public argument bytes unchanged",current.arguments===parentPub.arguments&&current.arguments===c.original_public_arguments);
 r.check("literal original13 argument names",same(current.binders.map(x=>x[0]),"t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal".split(" ")));
 r.check("full audit original13 arguments unchanged",same(current.binders,ex.binders)&&same(ex.binders,parentEx.binders));
 r.check("saved original argument context exact",f["context/CurrentActualParent.PUBLIC_ARGUMENTS.txt"].trim()===current.arguments.trim());
 for(let i=0;i<13;i++)r.check("original argument type "+current.binders[i][0],same(current.binders[i],parentPub.binders[i]));
 const[whole,added]=wrappedConjunction(current.goal),[wholeAudit,addedAudit]=wrappedConjunction(ex.goal);
 r.check("entire compact U13 parent first conjunct",whole===parentPub.goal.trim());
 r.check("entire expanded U13 parent first conjunct",wholeAudit===parentEx.goal.trim());
 r.check("recorded entire original parent conclusions",c.retained_parent_goal.trim()===parentPub.goal.trim()&&c.retained_expanded_parent_goal.trim()===parentEx.goal.trim());
 r.check("whole previous second source/audit conjunct retained",c.current_added_conclusion.trim()===wrappedConjunction(parentPub.goal)[1]&&c.current_expanded_added_conclusion.trim()===wrappedConjunction(parentEx.goal)[1]);
 for(const[tag,old,newer,base,now]of [["source",c.previous_consequence,c.new_consequence,c.current_added_conclusion,added],["audit",c.previous_expanded_consequence,c.expanded_new_consequence,c.current_expanded_added_conclusion,addedAudit]]){
 const insert="("+old+") ∧\n            ("+newer+")";r.check(tag+" unique old consequence",occurrences(base,old)===1);r.check(tag+" whole append-only strengthening",oneReplace(base,old,insert).trim()===now);r.check(tag+" full exact inverse",oneReplace(now,insert,old)===base.trim());r.check(tag+" unique new consequence",occurrences(now,newer)===1);
 }
 r.check("old U13 consequence independently expands fully",same(normal(c.previous_consequence,defs),normal(c.previous_expanded_consequence,defs)));
 r.check("new U14 consequence independently expands fully",same(normal(c.new_consequence,defs),normal(c.expanded_new_consequence,defs)));
 const tailAt=c.new_consequence.indexOf("∀ pairs,"),oldAt=c.previous_consequence.indexOf("∀ pairs,");
 r.check("all earlier indices and selected conditions unchanged",tailAt>=0&&oldAt>=0&&c.new_consequence.slice(0,tailAt)===c.previous_consequence.slice(0,oldAt));
 const tail="∀ pairs, ElevenFiveFourMirroredPairedFirstExit.MirroredPairedStop (columnSum e E) u E L k selected pairs → u (k+2*pairs+1)=14 → k+2*pairs+1<selected → ElevenFiveFourMirroredPairedFourteenAdvance.MirroredPairedFourteenAdvanceProfile (columnSum e E) u E L (k+2*pairs+1) selected";
 r.check("SAME stop strict-U14 tail only",same(parseExpr(c.new_consequence.slice(tailAt).trim().slice(0,-2)),parseExpr(tail)));
 const delta=JSON.parse(f["CONSEQUENCE_DELTA.json"]);
 r.check("recorded whole old/new consequences exact",delta.old===c.previous_consequence&&delta.new===c.new_consequence&&occurrences(c.new_consequence,delta.compactStop)===1&&occurrences(c.new_consequence,delta.compactProfile)===1);
 r.check("two intended imports only",same(m.imports,[prior.module,MODS.generic]));
 const opens=x=>[...x.matchAll(/^open (.+)$/gm)].map(z=>z[1]);
 r.check("all original source and audit opens retained",same(opens(s),opens(parent))&&same(opens(a),opens(parentAudit)));
 r.check("UniformNineRun audit scope retained",a.includes("open "+NS+"ElevenSixFourteenUniformNineRun\n"));
 r.check("exact proof construction",current.proof===c.proof.trimEnd());
 r.check("complete whole original proof context",f["context/CurrentActualParent.PROOF.txt"].trimEnd()===parentPub.proof);
 const dp=JSON.parse(f["PROOF_DELTAS.json"]);
 r.check("six exact proof edits",dp.edits.length===6&&dp.inverse_exact===true&&v.proof_delta.edits===6);
 r.check("whole original proof pin exact",same(pinText(f["context/CurrentActualParent.PROOF.txt"]),dp.original_proof));
 let forward=f["context/CurrentActualParent.PROOF.txt"];for(const[from,to]of dp.edits)forward=oneReplace(forward,from,to);
 r.check("six forward edits reproduce all current proof bytes",forward===c.proof);
 let inverse=c.proof;for(const[from,to]of [...dp.edits].reverse())inverse=oneReplace(inverse,to,from);
 r.check("six inverse edits restore all parent proof bytes",inverse===f["context/CurrentActualParent.PROOF.txt"]);
 const proof=current.proof,required=[
 ["same original13 call","t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"],
 ["whole original result returned","refine ⟨hparent,?_⟩"],
 ["same outer conditional","hparent.2 h16 hU10 hQ11 f a e F A E hf ha he"],
 ["same inner original run","hRun hQNextNine hThirteen"],
 ["complete six-digit actual prefix","[u 0,u 1,u 2,u 3,u 4,u 5]=[1,7,15,11,6,14] := hp"],
 ["original U2 derived","have hPrefixTwo : u 2=15 := hThirdPrefix.1"],
 ["original U3 derived","have hPrefixThree : u 3=11 := hFourthPrefix.1"],
 ["same T-low2 from original first digits","initial_successor_low_two u L huAdm hL hcU hFirstPrefix.1 hSecondPrefix.1"],
 ["same paired selected certificate","have hOriginal := hPaired hFive hQFour hQNine selected hSelectedExit"],
 ["same actual E admissibility","NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"],
 ["one exact20 generic application","(columnSum e E) u E L k k selected heAdm huAdm hLE heg heu\n    hcU hcT hcR hTTwo hPrefixTwo hPrefixThree (Nat.le_succ k) hOriginal"],
 ["same complete local index chain","let i := ((x+2)+n)\n  let j := (i+1)+1\n  let m := j+1\n  let k := m+1"],
 ["same S/Z widths","let S := nextColumns Q L\n  let Z := nextColumns S (L+1)"],
 ["every same stop strengthened","intro pairs hStop hFourteenAt hStrict\n  exact hBound.2 pairs hStop hFourteenAt hStrict"]
 ];for(const[title,text]of required)r.check(title,proof.includes(text));


 const outer="hL30 x r hxr hx13 hcenter hr hState hFour hBefore hProfiles hEA hLE hroomA hroomE hroomL hQPorts hQProfile hAfter hNo hNext hSecondGap hNoSecond hRun".split(" ");
 const inner="hEightSeed hPhaseFour hFA hfg hag heg hfa hae heu hFrame n hn hFrameN hExit hEarlier hPoints hTerminal hFiveFollowing hReturned hReturnedWidth hFourFollowing hMirrored hInlet hPaired hPairedTerminal hPairedTwelve hPairedThirteen".split(" ");
 const obtains=[...proof.matchAll(/obtain ⟨([^⟩]+)⟩\s*:=/g)].map(x=>x[1].trim().split(/\s*,\s*/)),returns=[...proof.matchAll(/refine ⟨([^⟩]+)⟩/g)].map(x=>x[1].trim().split(/\s*,\s*/));
 r.check("all SAME outer witnesses projected",same(obtains[0],outer));
 r.check("all SAME inner witnesses projected",same(obtains[1],inner));
 r.check("all outer fields returned unchanged",same(returns[1],[...outer.slice(0,-1),"?_"]));
 r.check("all inner fields including U12/U13 returned unchanged",same(returns[2],[...inner,"?_"]));
 r.check("no witness replacement",obtains.length===2&&returns.length===3&&same(returns[0],["hparent","?_"]));
 for(const name of ["hTerminal","hPairedTerminal","hPairedTwelve","hPairedThirteen"])r.check("distinct retained field "+name,occurrences(proof,name)===2);
 r.check("one generic20 endpoint call only",occurrences(proof,"ElevenFiveFourMirroredPairedFourteenAdvance.paired_first_non_nine_fourteen_advance")===1);
 r.check("selected certificate introduced once",occurrences(proof,"intro hQFour hQNine selected hSelectedExit")===1);
 r.check("no new actual scalar search",["omega","decide","choose","rcases","by_cases","interval_cases","fin_cases","sorry","admit"].every(x=>!new RegExp("\\b"+x+"\\b").test(proof)));
 for(const n of ["MirroredOneLowIncoming","MirroredFourteenFollowingProfile","MirroredPairedFourteenAdvanceProfile","MirroredOneLowRows","MirroredThirteenAdvanceProfile","MirroredPairedThirteenAdvanceProfile","MirroredPairedTwelveExitProfile","PairedTerminalProfile","MirroredSeventeenRows","MirroredStrictTerminalRows","MirroredSelectedTerminalRows","MirroredPairedStop","MirroredPairFrame","MirroredPairProfile","MirroredPairRecord","MirroredSelectedExit","MirroredThirdRow","MirroredNinePoint"])r.check("full literal actual audit expands "+n,!new RegExp("\\b"+n+"\\b").test(ex.header));
 r.check("source-only parent/current metadata exact",v.parent.status==="SOURCE_ONLY_NATIVE_PENDING"&&v.generic_supplier.status==="SOURCE_ONLY_NATIVE_PENDING"&&v.native_runs===0&&v.provider_original_acquisitions===0&&v.ref_or_main_writes===0);
 const note=JSON.parse(f["NEXT_FRAME_NOTE.json"]);
 r.check("future note explicitly non-theorem",note.status==="SYMBOLIC_API_REUSE_NOTE_NOT_NEW_NATIVE_THEOREM"&&v.future_scope.status==="Symbolic/API note only; no added theorem or native claim.");
 r.check("note not an additional imported supplier",!m.imports.some(n=>n.endsWith("FifteenFourteenFollowing"))&&Object.keys(pub).length===1);
 for(const n of ["growth_lower_seven","lower_eight_from_seven"])r.check("future note helper remains literal pending context "+n,f["context/"+n+".lean.txt"].trimEnd()===rawDeclaration(f["context/ReviewedFifteenFourteenFollowing.lean.txt"],n));
 const findings=[
 ["Whole completed U13 parent","The entire87227-byte source and479813-byte expanded audit bind the completed255+18 independent review. They remain source-only parents."],
 ["Original13 public hypotheses","All thirteen original actual196 arguments and types are byte-identical. No new scalar bound, room, future U9, selected exit or prefix assumption is introduced."],
 ["Entire parent retained","The complete old compact and expanded parent is returned first, including every U12/U13, paired-stop, terminal and earlier selected alternative."],
 ["Append-only U14 consequence","One exact prior consequence is retained alongside the new strict-U14 implication. The source and expanded-audit insertions invert to the whole prior second conjunct."],
 ["Same original witnesses","The original x,r,n and every selected Q exit are reused. The complete hInlet/hPaired/hPairedTerminal/hPairedTwelve/hPairedThirteen fields are returned unchanged."],
 ["Actual prefix transport","The old six-digit prefix still derives T-low2, U2=15 andU3=11 through the same copied helpers and List.cons.inj projections; no new physical premise is supplied."],
 ["Same actual E/U rows","The new generic20 call uses columnSum e E and the original u, E/L, growth and row-agreement witnesses, nongrowth clocks and selected certificate."],
 ["Internal start bound","The actual caller sets start=k and discharges start≤k+1 with Nat.le_succ k."],
 ["Every same strict U14 stop","The added conclusion universally quantifies the existing paired stop and strengthens it only under Ustop14 and stop<selected."],
 ["Complete physical output retained","The full six successor rows and all matched E families remain in the expanded result. U12 is separately excluded using the generic actual-growth argument; strict U11/U14 and selected-equality U13 remain."],
 ["Full literal audit","The549290-byte audit retains the entire prior expansion and independently normalizes the new tail. All paired, row and E-profile shorthand is fully expanded."],
 ["Scope and proof inverses","Every inherited source/audit open directive remains, including UniformNineRun. All six exact forward/inverse proof substitutions reproduce the entire current/prior proof."],
 ["Future note kept separate","NEXT_FRAME_NOTE is explicitly symbolic, not a new theorem or import. It correctly distinguishes changed outgoing back001 ports from the original back101 classifier, and preserves its pending helper context."],
 ["No A descent or repeated frame claim","The new actual theorem makes no A-base propagation, fixed selected-distance bound or classifier recurrence claim."],
 ["No native execution","Only independent frozen-text/data review runs. There is no Lean/native stage, original-provider acquisition, accepted proof rebuild or ref/main action."]
 ];findings.forEach(([t,e])=>r.finding(t,e));
 return{whole_parent_source:pinText(parent),whole_parent_audit:pinText(parentAudit),original_public_arguments:current.arguments,new_consequence:c.new_consequence,expanded_new_consequence:c.expanded_new_consequence,normalized_new_type_pin:pinText(JSON.stringify(normal(c.new_consequence,defs))),proof_inverse:{edits:6,original:dp.original_proof,current:pinText(c.proof)},future_note:{pin:pinText(f["NEXT_FRAME_NOTE.json"]),status:note.status}};
}
function reviewU14(I,programPin){
 const pins={};for(const[n,w]of Object.entries(U14_PINS)){if(typeof I[n]!=="string")throw Error("missing input "+n);const p=pinText(I[n]);if(!same(p,w))throw Error("input mismatch "+n);pins[n]=p;}
 const rs={low:new Review("low"),generic:new Review("generic"),actual:new Review("actual")};
 for(const r of Object.values(rs))for(const[n,p]of Object.entries(pins))r.check("immutable authority "+n,same(p,U14_PINS[n]));
 const low=common(rs.low,"low",I.low_packet),generic=common(rs.generic,"generic",I.generic_packet),actual=common(rs.actual,"actual",I.actual_packet);
 const ld=reviewLow(rs.low,low),gd=reviewGeneric(rs.generic,generic,low,ld,I),ad=reviewActual(rs.actual,actual,generic,gd,I);
 const{defs:lowDefs,...lo}=ld,{defs:genericDefs,...ge}=gd;
 return{low:report(rs.low,low,programPin,{mathematical_bindings:lo}),generic:report(rs.generic,generic,programPin,{mathematical_bindings:ge}),actual:report(rs.actual,actual,programPin,{parent_and_new_consequence:ad})};
}
