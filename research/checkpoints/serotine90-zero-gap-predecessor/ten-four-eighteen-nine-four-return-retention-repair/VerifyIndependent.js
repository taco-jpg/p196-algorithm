"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}



function flat(s){return s.replace(/\s+/g," ").trim();}
function theoremHeader(source,name){const start=source.indexOf("theorem "+name);if(start<0)throw Error("Missing theorem "+name);const end=source.indexOf(" := by",start);if(end<0)throw Error("Missing proof "+name);return source.slice(start,end);}
function parenthesisBinders(header){const start=header.indexOf("\n"),out=[];let i=start;while(i<header.length){while(i<header.length&&/\s/.test(header[i]))i++;if(header[i]===":")break;if(header[i]!=="(")throw Error("Unexpected binder at "+i);let depth=0,j=i;for(;j<header.length;j++){if(header[j]==="(")depth++;if(header[j]===")"&&--depth===0)break;}if(j===header.length)throw Error("Unclosed binder");const body=header.slice(i+1,j),colon=body.indexOf(":");if(colon<0)throw Error("Untyped binder");for(const n of body.slice(0,colon).trim().split(/\s+/))out.push({name:n,type:flat(body.slice(colon+1))});i=j+1;}return {binders:out,result:header.slice(i+1).trim()};}
function declBlock(source,start){const i=source.indexOf(start);if(i<0)throw Error("Missing "+start);const tail=source.slice(i+start.length),m=/\n(?:\/--|\/-!|private theorem|theorem|def|#print|end )/.exec(tail);return source.slice(i,m?i+start.length+m.index:source.length).trim();}
function equal(a,b){return JSON.stringify(a)===JSON.stringify(b);}

function verifyRawRetentionPeer(input) {
  const checks=[]; const check=(name,ok,detail=null)=>{checks.push({name,pass:!!ok,detail});if(!ok)throw Error(name);};
  for(const [name,f] of Object.entries(input.files))check("exact Git identity: "+name,git(f.body)===f.sha);
  const b=input.files.before.body,a=input.files.after.body,j=JSON.parse(input.files.inverse.body),api=JSON.parse(input.files.api.body),audit=input.files.audit.body;
  const expected=[
    ["retain-nearest-profile-before-destructuring","  obtain ⟨hA4, hA9, haNG, ha0, ha1, ha2, ha3,\n","  have haProfileRetained : NearestProfile a A := haProfile\n  obtain ⟨hA4, hA9, haNG, ha0, ha1, ha2, ha3,\n"],
    ["retain-complete-clock-before-destructuring","  obtain ⟨hV4, hC5, hVplus, hvG, hcNG, hc0, hc1, hcl1, hcl2,\n","  have hClockRetained := hClock\n  obtain ⟨hV4, hC5, hVplus, hvG, hcNG, hc0, hc1, hcl1, hcl2,\n"],
    ["return-the-same-retained-complete-hypotheses","  exact ⟨hBA', hCB', hClock, haProfile, hbProfile, hcProfile, hV8, hThird, hFourth⟩","  exact ⟨hBA', hCB', hClockRetained, haProfileRetained, hbProfile, hcProfile, hV8, hThird, hFourth⟩"]
  ];
  check("complete source snapshots and endpoint pins",j.before===b&&j.after===a&&j.before_git_blob===input.files.before.sha&&j.after_git_blob===input.files.after.sha);
  check("exact three permitted edits",equal(j.changes.map(x=>[x.label,x.before,x.after]),expected));
  let t=b;
  for(const x of j.changes){check("forward positioned span: "+x.label,t.slice(x.position,x.position+x.before.length)===x.before);t=t.slice(0,x.position)+x.after+t.slice(x.position+x.before.length);}
  check("whole forward source",t===a);
  for(const x of [...j.changes].reverse()){check("inverse positioned span: "+x.label,t.slice(x.position,x.position+x.after.length)===x.after);t=t.slice(0,x.position)+x.before+t.slice(x.position+x.after.length);}
  check("whole inverse source",t===b);
  const endpoint="four_incoming_ten_four_eighteen_nine_return",header=theoremHeader(a,endpoint),oldHeader=theoremHeader(b,endpoint),parsed=parenthesisBinders(header),start=b.indexOf("theorem "+endpoint);
  check("literal entire public statement",header===oldHeader&&header===api.full_public_type);
  check("all 23 inputs retain exact order",parsed.binders.length===23&&equal(parsed.binders.map(x=>x.name),["v","c","b","a","V","C","B","A","hv","hc","hb","ha","hVC","hCB","hBA","hvc","hcb","hba","hW","h0","h1","h2","h3"]));
  check("unchanged prefix: imports, options, seven support definitions and six private helpers",a.slice(0,start)===b.slice(0,start)&&(b.slice(0,start).match(/^def /gm)||[]).length===7&&(b.slice(0,start).match(/^private theorem /gm)||[]).length===6);
  check("same nine-field return definition",declBlock(a,"def FourIncomingReturn")===declBlock(b,"def FourIncomingReturn")&&declBlock(a,"def FourIncomingReturn").includes("TwoElevenIncomingClockProfile v c V C"));
  check("nearest saved term precedes its exact obtain",a.includes("  have haProfile : NearestProfile a A :=\n    ten_four_eighteen_nine_incoming_profile a A ha hW h0 h1 h2 h3\n  have haProfileRetained : NearestProfile a A := haProfile\n  obtain")&&a.indexOf("have haProfileRetained")<a.indexOf("⟩ := haProfile"));
  check("clock saved term precedes its exact obtain",a.includes("  have hClockRetained := hClock\n  obtain")&&a.indexOf("have hClockRetained")<a.indexOf("⟩ := hClock"));
  check("no additional assumptions or witness replacement",parsed.result==="FourIncomingReturn v c b a V C B A"&&a.includes(expected[2][2]));
  check("all final public print commands unchanged",a.slice(a.indexOf("#print axioms"))===b.slice(b.indexOf("#print axioms")));
  check("full imported audit keeps entire telescope and result",audit.includes(header.replace("theorem "+endpoint,"example")+" := by"));
  const call="exact "+endpoint+" "+parsed.binders.map(x=>x.name).join(" ");
  check("full imported application uses same 23 actual arguments",flat(audit).includes(call)&&audit.includes("#check @"+api.endpoint));
  check("API selects exact source and unchanged audit",api.source_git_blob===input.files.after.sha&&api.original_source===input.files.before.sha&&api.imported_audit===input.files.audit.sha&&api.explicit_arguments===23);
  check("no proof holes, new axiom or meta shortcut",!/^\s*(axiom|unsafe|elab|macro)\b/m.test(a)&&! /\b(sorry|admit|native_decide)\b/.test(a));
  const report=JSON.parse(input.files.report.body),tail=report.phases.build.diagnostic_tail;
  check("actual235 source and failed build only",report.source_commit==="f8ceef77b16bcad28a312f9a39c077e96d349caa"&&report.status==="failed"&&tail.length===8000);
  check("exact observed missing hClock diagnostic",tail.includes("ZeroGapTenFourEighteenNineFourIncomingReturn.lean:403:21: unknown identifier 'hClock'"));
  check("exact observed missing haProfile diagnostic",tail.includes("ZeroGapTenFourEighteenNineFourIncomingReturn.lean:403:29: unknown identifier 'haProfile'"));
  check("failed output axiom print is not accepted",tail.includes("sorryAx")&&input.qualification.native_executed===false&&input.qualification.acceptance_claim===false);
  const author=Function(input.files.authorVerifier.body+";return verifyRetainedHypotheses;")()(JSON.parse(input.files.authorInput.body));
  check("independently reproduce complete author24",author.check_count===24&&equal(author,JSON.parse(input.files.authorChecks.body)));
  return {schema:"p196-actual235-raw104189-retention-independent-peer-v1",status:"PASS_SOURCE_ONLY_NATIVE_PENDING",checks,check_count:checks.length,source_git_blob:input.files.after.sha,source_bytes:utf8(a).length,public_arguments:23,inverse_stages:3,source_changes:expected.map(x=>x[0]),author_checks_reproduced:24,qualification:input.qualification};
}
