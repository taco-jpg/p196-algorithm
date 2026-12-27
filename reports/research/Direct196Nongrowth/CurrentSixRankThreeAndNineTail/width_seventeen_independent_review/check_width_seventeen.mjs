const U=(function(){const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
return {declarations,pin,args};})();

function signature(source,name,example=false){
 const marker=example?"example":"theorem "+name,re=new RegExp("^"+marker+"\\b","m"),m=re.exec(source);if(!m)throw Error("Missing declaration "+marker);
 const start=m.index,after=start+m[0].length,stack=[],close={")":"(","]":"[","}":"{"};let colon=-1,end=-1;
 for(let p=after;p<source.length;p++){const c=source[p];if(!stack.length&&source.slice(p,p+2)===":="){end=p;break;}if(!stack.length&&colon<0&&c===":")colon=p;if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Header delimiter "+marker+" at "+p);}
 if(colon<0||end<0)throw Error("Incomplete header "+marker);
 return{header:source.slice(start,end),binders:source.slice(after,colon),type:source.slice(after,end).trim(),result:source.slice(colon+1,end).trim()};
}
function strip(x){x=x.trim();while(x.startsWith("(")){let d=0,end=-1;for(let i=0;i<x.length;i++){if(x[i]==="(")d++;if(x[i]===")"&&--d===0){end=i;break;}}if(end!==x.length-1)break;x=x.slice(1,-1).trim();}return x;}
function split(x,op){x=strip(x);const stack=[],close={")":"(","]":"[","}":"{"};for(let p=0;p<x.length;p++){const c=x[p];if(!stack.length&&x.startsWith(op,p))return[x.slice(0,p).trim(),x.slice(p+op.length).trim()];if("([{".includes(c))stack.push(c);else if(")]}".includes(c)&&stack.pop()!==close[c])throw Error("Expression delimiter");}throw Error("Missing top-level "+op);}
function project(x,path){for(const i of path)x=split(x,"∧")[i-1];return strip(x);}
function parseLiteral(s,name){let p=s.indexOf(":=",s.indexOf("def "+name));p=s.indexOf("[",p);function ws(){while(p<s.length&&/\s/.test(s[p]))p++;}function read(){ws();const c=s[p];if(c==="["||c==="("){const e=c==="["?"]":")";p++;const a=[];ws();while(s[p]!==e){a.push(read());ws();if(s[p]===",")p++;else if(s[p]!==e)throw Error("Literal separator");ws();}p++;return a;}const m=/^\d+/.exec(s.slice(p));if(!m)throw Error("Nonliteral table");p+=m[0].length;return +m[0];}return read();}
function subst(s,map){return s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,k=>Object.prototype.hasOwnProperty.call(map,k)?map[k]:k);}

const inspectFixed=(function(){

return function inspectFixedWords(packet,U){
 const files=Object.fromEntries(packet.files.map(f=>[f.path,f])),source=files["ActualElevenCurrentSixWidthSeventeen.lean.txt"].content,ds=U.declarations(source),saved=JSON.parse(files["NUMERIC_DATA.json"].content),checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function ok(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(id);}
 function reverse(n){let out=0n;while(n>0n){out=10n*out+n%10n;n/=10n;}return out;}
 function digits(n){const out=[];do{out.push(Number(n%10n));n/=10n;}while(n>0n);return out;}
 function value(a){let n=0n,p=1n;for(const d of a){n+=BigInt(d)*p;p*=10n;}return n;}
 function positionalStep(n){
  const d=digits(n),out=[],carry=[];let c=0;
  for(let i=0;i<d.length;i++){carry.push(c);const x=d[i]+d[d.length-1-i]+c;out.push(x%10);c=Math.floor(x/10);}
  if(c)out.push(c);return {value:value(out),digits:out,carry};
 }
 const symbolicCases=[];
 for(const y of [11,13]){
  const xSmall=y-9,xLarge=y;
  for(const[x,low,branch]of[[xSmall,0,"small"],[xLarge,1,"large"]]){
   const center=2*((x+low)%10),expected=y===11?4:8;
   ok("Analytic exact retained center "+y+"/"+branch,center===expected,{H5:y,J5:x,low,H6:center});
   symbolicCases.push({H5:y,J5:x,low,H6:center,branch});
  }
  ok("Retained wrap y=9 impossible for "+y,y!==9);
 }
 ok("Four saved center cases exact",same(symbolicCases,saved.center_cases));
 const results=[];
 for(const[caseName,y,center,finalDefinition]of[
  ["eleven",11,4,"finalElevenDigits"],["thirteen",13,8,"finalThirteenDigits"]]){
  const word=[4,11,15,10,11,y,center,y,11,10,15,11,4];
  const record=saved.rows.find(r=>r.case===caseName);
  ok("Fixed word exact "+caseName,same(word,record.folded_word));
  for(let i=0;i<13;i++)ok("Actual H13 reflection index "+caseName+"/"+i,word[i]===word[12-i],{i,reflected:12-i,value:word[i]});
  ok("Fixed H13 center even "+caseName,word[6]%2===0);
  const start=value(word);
  ok("Accepted folded word value is first next integer "+caseName,start.toString()===record.first_ordinary_step_value,{value:start.toString()});
  let n=start;const steps=[],stepDetails=[];
  for(let step=0;step<4;step++){
   const next=n+reverse(n),pos=positionalStep(n);
   ok("Two independent ordinary-step calculations "+caseName+"/"+step,next===pos.value,{before:n.toString(),reverse:reverse(n).toString(),next:next.toString(),positional_digits:pos.digits});
   n=next;steps.push(n.toString());stepDetails.push({before:step?steps[step-1]:start.toString(),next:n.toString(),digits:pos.digits,carry:pos.carry});
  }
  ok("All four subsequent steps exactly retained "+caseName,same(steps,record.four_further_steps));
  const final=digits(n),decl=ds[finalDefinition].text,match=/\(\[(.*?)\] : List Nat\)/s.exec(decl);
  const sourceDigits=JSON.parse("["+match[1]+"]");
  ok("Actual final digit definition exact "+caseName,same(final,sourceDigits)&&same(final,record.final_digits));
  ok("Canonical16 positive width/nonzero leader/value "+caseName,final.length===16&&final[15]>0&&value(final)===n,{value:n.toString(),length:final.length,leader:final[15]});
  for(let i=0;i<16;i++)ok("Canonical16 digit bound "+caseName+"/"+i,Number.isInteger(final[i])&&0<=final[i]&&final[i]<=9,{digit:final[i]});
  const prefix=final.slice(0,6).map((d,i)=>d+final[15-i]);
  ok("Exact current six actual folded coefficients "+caseName,same(prefix,record.final_current_six),prefix);
  ok("Actual fifth coefficient contradicts14 "+caseName,prefix[5]!==14&&prefix[5]===(y===11?5:13));
  ok("Retained forbidden six is current caller "+caseName,same(record.forbidden_current_six,[1,7,15,11,6,14])&&record.matches_required_six===false);
  ok("Source binds exact four-step numeral pair "+caseName,source.includes(start.toString()+" "+n.toString()+" "+prefix[5]));
  results.push({case:caseName,folded_word:word,first_ordinary_step_value:start.toString(),four_further_steps:steps,steps:stepDetails,final:n.toString(),final_digits:final,final_current_six:prefix,total_steps_from_actual_H:5});
 }
 ok("Only two fixed necessary words evaluated",saved.rows.length===2&&saved.search_performed===false&&saved.total_future_steps_from_H===5);
 return {checks,center_cases:symbolicCases,rows:results,scope:"Two analytically forced H13 folded words only. No enumeration over arbitrary words, native execution, actual-occurrence claim or choice of a substitute H integer."};
};
})();

return function reviewWidthSeventeen(input){
const checks=[];
const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),compact=s=>s.replace(/\s+/g,"");
function ok(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("Independent width17: "+id);}
function bind(id,text,p){const q=U.pin(text);ok(id,["bytes","sha256","git_blob"].every(k=>q[k]===p[k]),{actual:q,expected:{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob}});return q;}
function need(id,text,part){ok(id,text.includes(part),{required:part});}
const packetPin={bytes:720878,sha256:"16a5d3d989d11099b3b04a347762928ecd9c76d0823b87fbbaec3a57f17644f5",git_blob:"86865537939eae27df64441f8b79da2268994bba"};
bind("Exact genuine frozen packet",input.packet_raw,packetPin);
const p=JSON.parse(input.packet_raw),f=Object.fromEntries(p.files.map(x=>[x.path,x]));
ok("Exactly12 complete members",p.files.length===12&&Object.keys(f).length===12);
for(const x of p.files)bind("Whole member "+x.path,x.content,x);
const ai=JSON.parse(f["AUTHOR_INPUTS.json"].content),ctx=Object.fromEntries(ai.contexts.map(x=>[x.path,x]));
ok("All9 complete context bodies",ai.contexts.length===9);
for(const x of ai.contexts)bind("Context raw pin "+x.path,x.text,x.pin);
const mapPin={bytes:125641,sha256:"be075f1c2c2cda577848186c17045fb1ecdd332a17830956b3b1583741ce11ab",git_blob:"c72f6b7233c3eb8b051727174eafedaaf939e162"};
bind("Existing fixed15/old31 exact authority map",input.closure_manifest_raw,mapPin);
const map=JSON.parse(input.closure_manifest_raw),old=Object.fromEntries(map.accepted_copy_only_order.map(x=>[x.module,x])),fresh=Object.fromEntries(map.new_topological_order.map(x=>[x.module,x]));
for(const[path,module]of[
 ["contexts/Foundation.lean.txt","P196.Foundations.LychrelDigitSums"],
 ["contexts/PrefixObstruction.lean.txt","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"],
 ["contexts/ActualPrefix.lean.txt","P196.Agent104P620Witness.ActualPrefix"]]){
 ok("Accepted API present "+module,!!old[module]);bind("Accepted exact source "+module,ctx[path].text,old[module].source);
}
const combined=ctx["contexts/Combined.lean.txt"].text,first=ctx["contexts/First.lean.txt"].text,F=ctx["contexts/Foundation.lean.txt"].text;
for(const[path,module]of[
 ["contexts/Combined.lean.txt","P196.Direct196Nongrowth.ActualElevenCurrentSixMinimumWidth"],
 ["contexts/First.lean.txt","P196.Direct196Nongrowth.ActualElevenFirstOlderSixthColumn"]]){
 ok("Reviewed pending dependency exists "+module,!!fresh[module]);bind("Current pending source "+module,ctx[path].text,fresh[module].source);
}
const combinedReviewPin={bytes:102530,sha256:"bec5ab444b45adc1da0e0ec40a468a207eb35cd6197f9a8c9504ac63adb2adce",git_blob:"df5dc931469ed4650d6f1b788b42f32d92a626f4"};
const firstReviewPin={bytes:95581,sha256:"7358ebbb95fde19757b0058c76e3817130b49cc1c84904d543a5dfc17774d4d2",git_blob:"448a775d23f4a55b7fa044173e0f5ddea8c02389"};
bind("Combined completed238+22 review reused",ctx["contexts/CombinedPeer.json"].text,combinedReviewPin);
bind("First completed253+22 review reused",ctx["contexts/FirstPeer.json"].text,firstReviewPin);
const cr=JSON.parse(ctx["contexts/CombinedPeer.json"].text),fr=JSON.parse(ctx["contexts/FirstPeer.json"].text);
ok("Both prior reviewed results pass without reexecution",cr.passed===238&&cr.failed===0&&cr.findings_count===22&&fr.passed===253&&fr.failed===0&&fr.findings_count===22&&input.scope.prior_reviews_reexecuted===false);
bind("Combined source matches its peer verdict",combined,cr.source);
bind("Combined audit matches its peer verdict",ctx["contexts/CombinedAudit.lean.txt"].text,cr.audit);
bind("First source matches its peer verdict",first,fr.source);
bind("First audit matches its peer verdict",ctx["contexts/FirstAudit.lean.txt"].text,fr.audit);
const src=f["ActualElevenCurrentSixWidthSeventeen.lean.txt"].content,audit=f["ImportedAudit.lean.txt"].content,meta=JSON.parse(f["ENDPOINTS.json"].content),ds=U.declarations(src),cd=U.declarations(combined),fd=U.declarations(first);
bind("Current source root pin",src,p.source);bind("Current audit root pin",audit,p.audit);
ok("Root source/audit identities exact",p.source.git_blob==="e638b56e4f39c6230c13b370daf2c88bac900c69"&&p.audit.git_blob==="890441171eabb8ad856c19392e7c27c8d7257525");
bind("Metadata source",src,meta.source);bind("Metadata audit",audit,meta.audit);
const names=["actual196_current_six_width_seventeen","actual196_current_six_width_seventeen_direct"],oldNames=["actual196_current_six_width_and_older_split","actual196_current_six_older_split"],counts=[24,6];
const auditOffsets=[...audit.matchAll(/^example\b/gm)].map(m=>m.index);
ok("Exactly2 public declarations and literal examples",Object.values(ds).filter(x=>x.kind==="theorem"&&!x.private).length===2&&auditOffsets.length===2);
const fullEndpoints=[];
for(let n=0;n<2;n++){
 const sig=signature(src,names[n]),oldSig=signature(combined,oldNames[n]),ex=signature(audit.slice(auditOffsets[n]),"",true),args=U.args(sig.header,names[n]),md=meta.endpoints[n];
 ok("Full"+counts[n]+" original domain exact",sig.binders===oldSig.binders);
 ok("Full"+counts[n]+" source/audit entire type exact",sig.type===ex.type);
 ok("Full"+counts[n]+" exact arguments",args.length===counts[n]&&same(args,md.arguments));
 ok("Full"+counts[n]+" entire metadata public type",sig.header.trimEnd()===md.full_type);
 ok("Full"+counts[n]+" entire metadata audit type",ex.header.trimEnd()===md.audit_full_type);
 ok("Full"+counts[n]+" fully qualified endpoint",md.name===meta.module+"."+names[n]);
 const call="exact "+md.name+"\n    "+args.join(" ");
 need("Full"+counts[n]+" complete literal audit call",audit,call);
 need("Full"+counts[n]+" independent axiom-print suffix",audit,"#print axioms "+md.name);
 fullEndpoints.push({name:md.name,arguments:args,argument_count:args.length,complete_public_header:sig.header,complete_public_result:sig.result,complete_literal_audit_header:ex.header});
}
ok("Full24 exactly conclusion-side guards",signature(src,names[0]).result==="r = 6 → columnSum d L 5 = 14 → 17 ≤ L");
ok("Direct6 exactly unconditional width conclusion",signature(src,names[1]).result==="17 ≤ L");
ok("Source imports only the two reviewed pending suppliers",same([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Direct196Nongrowth.ActualElevenCurrentSixMinimumWidth","P196.Direct196Nongrowth.ActualElevenFirstOlderSixthColumn"]));
ok("Audit imports only the current module",same([...audit.matchAll(/^import (.+)$/gm)].map(x=>x[1]),[meta.module]));
for(const part of [src,audit])for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])need("Exact source/audit option "+option+" "+U.pin(part).git_blob,part,option);
for(const[label,part]of[["source",src],["audit",audit]]){
 need(label+" required lexical backCarry scope",part,"SevenColumn.Certificate DecimalZeroGap");
 const code=part.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 ok(label+" no proof bypass",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
}
ok("Exact private canonical join copied from reviewed source",ds.canonical_next_columns.text===fd.canonical_next_columns.text);
const oldDirect=cd[oldNames[1]].body,newDirect=ds[names[1]].body;
const oldPrefix=oldDirect.slice(0,oldDirect.indexOf("  have hAll :=")),newPrefix=newDirect.slice(0,newDirect.indexOf("  exact actual196_current_six_width_seventeen"));
ok("Five canonical predecessors and complete six-value extraction unchanged",oldPrefix===newPrefix);
ok("Only fixed-word/private arithmetic helpers newly added",same(Object.keys(ds),["canonical_next_columns","foldedWord","finalElevenDigits","finalThirteenDigits","final_eleven_canonical","final_thirteen_canonical","thirteen_folded_representation","twelve_growth_center","retained_center_cases","fixed_word_final_column",...names]));
const combinedSig=signature(combined,oldNames[0]),firstSig=signature(first,"actual196_first_older_sixth_refinement");
const fork=project(combinedSig.result,[1,1]),clock=project(fork,[1,1]),jexist=project(fork,[2,2]),combinedFresh=strip(split(combinedSig.result,"∧")[1]);
let firstResult=strip(split(firstSig.result,"∧")[1]);const firstAntecedents=[];
for(let n=0;n<4;n++){const [a,b]=split(firstResult,"→");firstAntecedents.push(a);firstResult=b;}
ok("First supplier guards exactly r6/D5 and same canonical J",firstAntecedents[0]==="r = 6"&&firstAntecedents[1]==="columnSum d L 5 = 14"&&compact(firstAntecedents[2])===compact("∀ (j : Nat → Nat) (J : Nat), Canonical (orbit 196 (t-6)) j J"));
ok("First supplier antecedent exactly held first-family record",strip(firstAntecedents[3])===ai.inherited_first_record);
const jnode="∃ (j : Nat → Nat) (J : Nat),";
ok("Parent canonical J exists under exact same time",jexist.startsWith(jnode+"\n      Canonical (orbit 196 (t-6)) j J ∧"));
const jRecord=strip(jexist.slice(jexist.indexOf(jnode)+jnode.length)),branches=split(jRecord,"∧")[1],[parentFirst,parentOlder]=split(branches,"∨");
ok("Application antecedent is same parent's first branch",strip(parentFirst)===ai.inherited_first_record);
need("Exact parent clock projection yields L=C+3",project(clock,[2,2,1]),"L = C+3");
need("Exact parent first record yields C=J+1",project(parentFirst,[2,2,2,2,1]),"C = J+1");
need("Exact parent first record yields actual J growth",project(parentFirst,[2,2,2,2,2,2,2,1]),"carry (columnSum j J) J = 1");
const joined=project(firstResult,[2,2,1]),jresult=project(firstResult,[2,2,2,2]);
ok("Entire J refinement exactly prior independently reviewed result",jresult===ai.inherited_J_result);
const [six,fifteen]=split(joined,"∨");
ok("Joined six branch H5 projection exact",project(six,[2,1])==="columnSum c C 5 = 11");
ok("Joined fifteen branch H5 projection exact",project(fifteen,[2,1])==="columnSum c C 5 = 13");
const three=project(jresult,[2,2,2,1]),[small,other]=split(three,"∨"),[wrap,large]=split(other,"∨");
ok("Small-row equality/low projections exact",project(small,[2,1])==="(columnSum c C) 5 = (columnSum j J) 5+9"&&project(small,[2,2,1])==="carry (columnSum j J) 6 = 0");
ok("Wrap-row H5 projection exact",project(wrap,[2,2,1])==="(columnSum c C) 5 = 9");
ok("Large-row equality/low projections exact",project(large,[2,2,2,1])==="(columnSum c C) 5 = (columnSum j J) 5"&&project(large,[2,2,2,2,1])==="carry (columnSum j J) 6 = 1");

const main=ds[names[0]].body;
need("Same combined24 invocation",main,"ActualElevenCurrentSixMinimumWidth.actual196_current_six_width_and_older_split\n      t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
need("Guarded lower bound projected before L=16",main,"have hL16Lower : 16 ≤ L := hResult.1\n    have hL16 : L = 16 := by omega");
need("Third branch invokes existing L>=17 implication",main,"exact False.elim (hL17 (hResult.2.2 hThird))");
need("Same parent first-branch witness retained",main,"obtain ⟨j, J, hj, hBranches⟩ := hFork.2.2");
need("Same j/J passed to exact first refinement",main,"hFirstAll.2 hrSix hD5 j J hj hFirst");
need("First source full24 invocation literal",main,"ActualElevenFirstOlderSixthColumn.actual196_first_older_sixth_refinement\n          t c b f a e d C B U V W L r hc hb hf ha he hd hL hr0 hr1 hcurrent");
ok("Actual constrained widths derive C13/J12",16-3===13&&13-1===12);
need("C13 is internal width equality",main,"have hC13 : C = 13 := by omega");
need("J12 is internal width equality",main,"have hJ12 : J = 12 := by omega");
need("Actual numeric age from canonical width bound",main,"DecimalWidthGrowth.numeric196_width_bounds t");
need("Current canonical width tied to same supplied d",main,"(orbit 196 t) d z L N hd hz).1");
need("Internal time bound retained",main,"have ht25 : 25 ≤ t := by omega");
ok("Numeric time lower25 follows at width16",2*16-7===25);
need("Same actual J to C time transport",main,"show t-6+1 = t-5 by omega");
need("Canonical J12/C13 same actual bridge",main,"j c 12 13 hj12 hCanonicalJC");
need("Actual center equals same successor column",main,"(hJC 6 (by decide)).symm");
need("Actual outer J growth passed to center identity",main,"twelve_growth_center j hJG12");
need("All row variables are actual same-index quantities",main,"(columnSum j 12 5) (columnSum c 13 5) (columnSum c 13 6)\n        (carry (columnSum j 12) 6) hH5C hRows hCenter");
need("Same H source rep used in eleven row",main,"thirteen_folded_representation c 11 4 hPrefix13 hFive hMiddle");
need("Same H source rep used in thirteen row",main,"thirteen_folded_representation c 13 8 hPrefix13 hFive hMiddle");
need("Both old branch contradictions use literal prefix coefficient1",main,"change columnSum c C 1 = 11 at hFirstOne");
need("Middle branch still excluded by actual14 coefficient",main,"change columnSum c C 1 = 14 at hMiddleOne");
need("Third branch still excluded by actual14 coefficient",main,"change columnSum c C 1 = 14 at hThirdOne");
ok("No canonical witness reselection in full24 proof",!main.includes("canonical_exists"));
const center=ds.twelve_growth_center.text;
need("Exact J12 spatial symmetry",center,"change columnSum j 12 6 = columnSum j 12 5 at hSym");
need("Correct growing emission index",center,"folded_emission_overflow (columnSum j 12) 12 6 (by decide) hGrow");
need("Reflected center term explicitly normalized",center,"extended (columnSum j 12) 12 6 at hEmission");
need("Center extension is actual interior output",center,"have hExtended : extended (columnSum j 12) 12 6 =\n      (columnSum j 12 6 + carry (columnSum j 12) 6) % 10 := by rfl");
need("Exact normalized center atom reused",center,"rw [hExtended, hSym] at hEmission");
ok("Both spatial reflection formulas specialize correctly",12-1-6===5&&12-6===6&&6<12);
const rows=ds.retained_center_cases.text;
need("All small/wrap/large cases explicitly split",rows,"rcases hRows with ⟨hSmall, hLow⟩ | hWrap | ⟨hLarge, hLow⟩");
ok("Exact four solved J5 possibilities",["2","11","4","13"].every(n=>rows.includes("have hX : x = "+n+" := by omega")));
ok("Row proof has four same-index substitutions",rows.split("rw [hX, hLow] at hCenter").length-1===4);
const rep=ds.thirteen_folded_representation.text;
need("Representation only claims actual finite13 domain",rep,"∀ i, i < 13 → columnSum c 13 i = foldedWord fifth center i");
ok("Representation does not require unseen tail values",!rep.includes("funext")&&!rep.includes("Canonical"));
for(let i=0;i<5;i++){
 need("Exact current H prefix projection "+i,rep,"congrArg (fun w : Word => w["+i+"]!) hPrefix");
 need("Exact literal H prefix index normalization "+i,rep,"change columnSum c 13 "+i+" = "+[4,11,15,10,11][i]+" at h"+i);
}
for(let i=7;i<13;i++){
 need("Accepted H13 reflected proof "+i,rep,"(columnSum_symmetric c 13 "+i+" (by decide)).trans h"+(12-i));
 ok("H13 reflected index arithmetic "+i,13-1-i===12-i);
}
ok("All13 exact finite representation branches",rep.includes("i = 11 ∨ i = 12 := by omega")&&Array.from({length:13},(_,n)=>"· exact h"+n).every(s=>rep.includes(s)));
need("Folded word exact symbolic template",ds.foldedWord.text,"[4,11,15,10,11,fifth,center,fifth,11,10,15,11,4]");
for(const[name,number,digitName]of[
 ["final_eleven_canonical","1069251454042970","finalElevenDigits"],
 ["final_thirteen_canonical","1069249989942970","finalThirteenDigits"]]){
 const w=ds[name].text;
 need(name+" exact canonical16 target",w,"Canonical "+number+" "+digitName+" 16");
 need(name+" correct four canonical fields",w,"refine ⟨by decide, ?_, by decide, by decide⟩");
 need(name+" finite digit witness bounds",w,"∀ i : Fin 16, "+digitName+" i.val ≤ 9 := by decide");
 need(name+" arbitrary finite-index transfer",w,"exact h ⟨i, hi⟩");
}
const fixed=ds.fixed_word_final_column.text;
need("Fixed transport keeps actual supplied H and current representations",fixed,"(hc : Canonical (orbit 196 (t-5)) c 13)\n    (hd : Canonical (orbit 196 t) d 16)");
need("Entire folded representation explicitly supplied",fixed,"(hRep : ∀ i, i < 13 → columnSum c 13 i = q i)");
need("Folded value is step of H, not H itself",fixed,"have hStep : step (orbit 196 (t-5)) = start :=\n    (step_eq_word_value (orbit 196 (t-5)) c q 13 hc hRep).trans hValue");
need("Exactly five total steps from actual H",fixed,"have hIndex : t-5+5 = t := by omega");
need("Exact orbit-add orientation",fixed,"_ = orbit (orbit 196 (t-5)) 5 := orbit_add 196 (t-5) 5");
need("Four further steps after first ordinary step",fixed,"(orbit_from_step (orbit 196 (t-5)) 4).symm");
need("Only known first step is substituted",fixed,"congrArg (fun n : Nat => orbit n 4) hStep");
need("Canonical final value keeps same supplied d",fixed,"have hCurrent : Canonical finish d 16 := by\n    rw [← hOrbit]\n    exact hd");
need("Same final canonical object comparison",fixed,"finish d digits 16 16 hCurrent hDigits).2");
need("Actual current index5 is transferred",fixed,"exact (hColumns 5 (by decide)).trans hFifth");
const acceptedApiRequirements=[
 ["Canonical","0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"],
 ["step_eq_word_value","(hrep : ∀ i, i < L → columnSum d L i = q i) :\n    Lychrel196.step n = value q L"],
 ["columnSum_symmetric","columnSum d L i = columnSum d L (L - 1 - i)"],
 ["folded_emission_overflow","(hi : i < L) (hc : carry q L = 1) :\n    nextColumns q L i =\n      (q i + carry q i) % 10 + extended q L (L - i)"],
 ["orbit_add","orbit n (a + b) = orbit (orbit n a) b"],
 ["orbit_from_step","orbit (step n) k = orbit n (k + 1)"],
 ["numeric196_width_bounds","K+11 ≤ 4*W ∧ 2*W ≤ K+7"],
 ["extended","if i < L then output q i else carry q L"]
];
for(const[name,part]of acceptedApiRequirements)need("Exact accepted API "+name,F,part);
need("Canonical successor join's actual direction",ds.canonical_next_columns.text,"exact (hrep i (by omega)).symm.trans (hcols i (by omega))");
const numeric=inspectFixed(p,U);for(const c of numeric.checks)ok("Independent fixed numeric: "+c.id,c.pass,c.detail);
for(const[target,value]of[["final_eleven_canonical","5"],["final_thirteen_canonical","13"]]){
 need("Exact concrete current14 contradiction "+target,main,"(by decide : (14 : Nat) ≠ "+value+") (hCurrentFive.symm.trans hActualFive)");
 need("Canonical final witness passed literally "+target,main,target+" (by decide)");
}
need("Direct6 uses exact current coefficient14",newDirect,"change columnSum d L 5 = 14 at h5");
need("Direct6 full24 application introduces no age/history premise",newDirect,"t c b f a e d C B U V W L 6 hc hb hf ha he hd hL\n    (by decide) (by decide) hFive rfl h5");
ok("Five actual canonical earlier times only",newDirect.split("canonical_exists (orbit 196 (t-").length-1===5);
const outputs=new Function(f["AUTHOR_CHECKER.js"].content+";return build;")()(ai),author=JSON.parse(outputs["AUTHOR_REPORT.json"]);
ok("All five author outputs present",Object.keys(outputs).length===5);
for(const[path,raw]of Object.entries(outputs))ok("Whole author DATA reproduction "+path,raw===f[path].content,{pin:U.pin(raw)});
ok("Author210+20 exactly reproduced",author.passed===210&&author.failed===0&&author.findings_count===20);
ok("Two public source-only endpoints",p.full_endpoint_count===2&&same(p.public_argument_counts,[24,6])&&p.native===0&&p.status==="SOURCE_ONLY_UNCOMPILED");
ok("Fixed15/full18 closure untouched",same(input.scope,{source_only:true,prior_reviews_reexecuted:false,unchanged_fixed_native_closure:{modules:15,full_endpoints:18},host:0,native:0,provider_original:0,controller:0,refs:0}));
const findings=[
 "The exact868655 source and full2 audit pass independent source/API/mathematical inspection without a requested correction; native verification remains pending.",
 "The new public full24 endpoint preserves every original combined-supplier argument and assumption. The r=6 and currentD5=14 guards remain conclusion-side.",
 "The direct full6 endpoint keeps only the current canonical representation, width>=6 and exact current six-prefix. It copies the prior five-canonical-witness construction without an added age or history premise.",
 "This is a width corollary, not a replacement or claimed whole-return extension of the existing combined theorem; all supplier source bodies remain unchanged.",
 "The completed combined238+22 and first253+22 reports and exact sources/audits are bound and reused without reexecution or promotion to native acceptance.",
 "The existing combined result supplies L>=16 and the first/third split. Its third branch already implies L>=17, so only L=16 with the first family requires new proof.",
 "The same retained L=C+3 and C=J+1 relations force C=13 and J=12. The same original canonical j/J witness is passed to the universally quantified first-sixth refinement.",
 "All first-result conjunction projections were checked against complete actual types, including both H5=11/13 alternatives and all small/wrap/large J rows.",
 "The new J12 center identity uses actual overflow emission at index6, its reflected index12-6=6, and spatial symmetry q6=q5. No current/reflected carry equality is assumed.",
 "The retained four possible (J5,low6) cases give H6=4 or8 respectively. The H5=9 wrap is excluded only by the already supplied H5=11/13 disjunction.",
 "The first five H coefficients, same actual fifth and center, and accepted reflection determine exactly13 coefficients. The theorem claims equality only on indices below13, not arbitrary function tails.",
 "Only the two analytically forced H13 folded words are evaluated. No228-word search, new scalar census, arbitrary-width model search or occurrence claim is used.",
 "The accepted step_eq_word_value identifies the folded word value with the first ordinary successor of the actual H integer, not with H itself.",
 "Independent BigInt reverse/add and positional digit/carry addition agree on all eight evaluated subsequent steps across the two rows.",
 "The exact final16-digit witnesses satisfy all canonical conditions, including value, each digit bound and nonzero leading digit.",
 "The resulting current sixth folded coefficient is5 or13, each contradicting the same supplied D5=14; the first five target coefficients remain1,7,15,11,6.",
 "The accepted numeric width bound internally yields t>=25 at L=16. Both truncated-subtraction identities used for the J-to-H edge and five-step transport are therefore justified.",
 "The orbit_add and orbit_from_step orientations give exactly one step to the folded value plus four further steps. Canonical agreement transfers to the same supplied d/16 representation.",
 "The fallback older branches are excluded by their actual H-prefix coefficient1=14 versus the selected first-family coefficient1=11, using typed numeral contradictions.",
 "Both full public statements, complete literal imported examples, all24/6 argument names and exact endpoint axiom suffixes are preserved in this report.",
 "The private canonical_next_columns helper is a literal copy from the separately reviewed first supplier; its source-only provenance remains explicit.",
 "The author210+20 checker and all five source/audit/metadata/report/numeric outputs reproduce byte-for-byte. Prior dependency proofs are not rerun.",
 "Source options, lexical scopes and proof-bypass checks are exact. Kernel acceptance, resource behavior and observed axiom sets cannot be inferred from these source/DATA checks.",
 "The fixed15-module/full18 native batch remains unchanged. No host, native, original-provider, controller, ref or admission action was performed."
];
const numericalReport={...numeric};delete numericalReport.checks;
return{schema:"p196-independent-current-six-width-seventeen-source-review-v1",status:"PASS_INDEPENDENT_SOURCE_API_MATHEMATICS_NATIVE_PENDING",packet:packetPin,module:meta.module,source:U.pin(src),audit:U.pin(audit),full_endpoint_count:2,public_argument_counts:[24,6],passed:checks.length,failed:0,findings_count:findings.length,full_endpoint_table:fullEndpoints,complete_literal_audit:audit,checks,findings:findings.map((text,i)=>({id:i+1,text})),prior_reviews:{combined:combinedReviewPin,first:firstReviewPin,reexecuted:false},same_witness_projections:{combined_guarded_result:combinedFresh,parent_first_record:strip(parentFirst),first_refinement_joined:joined,complete_J_result:jresult,small,wrap,large},independent_numeric:numericalReport,author_reproduction:{checks:210,findings:20,all_five_outputs_whole_exact:true,report:U.pin(outputs["AUTHOR_REPORT.json"])},qualification:input.scope};
};