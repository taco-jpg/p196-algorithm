
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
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


function compact(s){return s.replace(/\s+/g,"");}
function trimComments(s){
 let o="",i=0,n=0;
 while(i<s.length){
  if(n){if(s.slice(i,i+2)==="/-"){n++;i+=2;}else if(s.slice(i,i+2)==="-/"){n--;i+=2;}else{i++;}continue;}
  if(s.slice(i,i+2)==="/-"){n=1;i+=2;continue;}
  if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue;}
  o+=s[i++];
 }
 if(n)throw Error("unterminated comment");return o;
}
function topAt(s,needle,start=0){
 const st=[],pairs={")":"(","]":"[","}":"{"};
 for(let i=start;i<s.length;i++){
  if(!st.length&&s.startsWith(needle,i))return i;
  const c=s[i];
  if("([{".includes(c))st.push(c);
  else if(")]}".includes(c)){if(st.pop()!==pairs[c])throw Error("unbalanced delimiter at "+i);}
 }if(st.length)throw Error("unclosed delimiter");return -1;
}
function closeAt(s,start){
 const st=[],pairs={")":"(","]":"[","}":"{"};
 for(let i=start;i<s.length;i++){
  const c=s[i];if("([{".includes(c))st.push(c);
  else if(")]}".includes(c)){if(st.pop()!==pairs[c])throw Error("mismatched delimiter");if(!st.length)return i;}
 }throw Error("missing delimiter");
}
function outer(s){
 s=s.trim();while(s[0]==="("&&closeAt(s,0)===s.length-1)s=s.slice(1,-1).trim();return s;
}
function binders(s){
 let pos=0,groups=[],names=[];
 while(pos<s.length){while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;if(pos===s.length)break;
  if(s[pos]!=="(")throw Error("unexpected domain token "+s.slice(pos,pos+30));
  const end=closeAt(s,pos),body=s.slice(pos+1,end),colon=topAt(body,":");
  if(colon<0)throw Error("untyped binder");
  const ns=body.slice(0,colon).trim().split(/\s+/);
  groups.push({names:ns,type:body.slice(colon+1).trim(),raw:s.slice(pos,end+1)});
  names.push(...ns);pos=end+1;
 }return {groups,names};
}
function decl(s,marker,from=0){
 const start=s.indexOf(marker,from);if(start<0)throw Error("missing "+marker);
 const tail=s.slice(start+marker.length),colon=topAt(tail,":"),asgn=topAt(tail,":= by");
 if(colon<0||asgn<0||colon>=asgn)throw Error("declaration delimiters "+marker);
 const domain=tail.slice(0,colon).trim(),result=tail.slice(colon+1,asgn).trim();
 const after=start+marker.length+asgn+2;
 const rest=s.slice(after),next=rest.search(/\n(?:theorem |#print axioms |end )/);
 const body=(next<0?rest:rest.slice(0,next)).trim();
 return {marker,start,header:s.slice(start,after-2).trim(),domain,result,body,...binders(domain)};
}
function prop(s){
 s=outer(s);
 if(s.startsWith("∀")){ const comma=topAt(s,","); if(comma<0)throw Error("universal delimiter"); return {kind:"forall",raw:s,binders:s.slice(1,comma).trim(),body:prop(s.slice(comma+1))}; }
 if(s.startsWith("∃")){
  const comma=topAt(s,",");if(comma<0)throw Error("existential delimiter");
  return {kind:"exists",raw:s,binders:s.slice(1,comma).trim(),body:prop(s.slice(comma+1))};
 }
 for(const [op,kind]of[["→","arrow"],["∨","or"],["∧","and"]]){
  const i=topAt(s,op);if(i>=0)return{kind,raw:s,left:prop(s.slice(0,i)),right:prop(s.slice(i+op.length))};
 }
 return{kind:"atom",raw:s};
}
function project(n,path){for(const p of path){if(n.kind!=="and")throw Error("projection into "+n.kind);n=p===1?n.left:n.right;}return n;}
function spine(n){const r=[];while(n.kind==="and"){r.push(n.left);n=n.right;}r.push(n);return r;}
function afterArrows(n,expected){for(const e of expected){if(n.kind!=="arrow"||compact(n.left.raw)!==compact(e))throw Error("wrong implication guard "+e);n=n.right;}return n;}

 function args(body,needle,n,start=0){
  const at=body.indexOf(needle,start);if(at<0)throw Error("call "+needle);let p=at+needle.length,out=[];const pairs={")":"(","]":"[","}":"{","⟩":"⟨"};
  for(let k=0;k<n;k++){while(p<body.length&&/\s/.test(body[p]))p++;let e=p;
   if("([{⟨".includes(body[p])){const stack=[];for(;e<body.length;e++){const c=body[e];if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)){if(stack.pop()!==pairs[c])throw Error("delimiter");if(!stack.length){e++;break;}}}}
   else while(e<body.length&&!/\s/.test(body[e])&&!")]}⟩,".includes(body[e]))e++;
   while(body[e]==="."&&/[A-Za-z0-9_]/.test(body[e+1]||"")){e++;while(/[A-Za-z0-9_]/.test(body[e]||""))e++;}
   out.push(body.slice(p,e));p=e;
  }return{out,after:p};
 }
 function call(label,body,name,expected,start=0){const a=args(body,name,expected.length,start);expected.forEach((v,k)=>bind(label+" operand"+k,a.out[k],v));return a.after;}

function verify(I) {
 const checks=[],calls=[],certificates=[],findings=[],history=[];
 function ck(label,ok,detail={}){checks.push({label,pass:!!ok,detail});if(!ok){const e=Error(label);e.review={status:"FAIL",checks:checks.length,records:checks,calls,certificates,findings};throw e;}}
 function eq(label,a,b){ck(label,compact(a)===compact(b),{actual:a,expected:b});}
 function D(s,m){const p=s.indexOf(m);if(p<0)throw Error("missing "+m);const t=s.slice(p),n=t.slice(m.length).search(/\n(?:private theorem |theorem |#print axioms |end )/);return decl(n<0?t:t.slice(0,m.length+n),m);}
 function Def(s,name){s=trimComments(s);const m="def "+name,p=s.indexOf(m);if(p<0)throw Error("missing definition "+name);const t=s.slice(p+m.length),c=topAt(t,":"),a=topAt(t,":=");const rest=t.slice(a+2),n=rest.search(/\n(?:private def |private theorem |def |theorem |#print axioms |end )/);return{domain:t.slice(0,c).trim(),type:t.slice(c+1,a).trim(),body:(n<0?rest:rest.slice(0,n)).trim()};}
 function callx(label,body,name,expected,start=0){const found=args(body,name,expected.length,start);expected.forEach((v,k)=>eq(label+" argument "+(k+1),found.out[k],v));calls.push({label,name,arity:expected.length,arguments:found.out});return found.after;}
 function hash(label,raw,pin){const b=utf8(raw);ck(label+" bytes",b.length===pin.bytes);ck(label+" Git",gitBlob(b)===pin.git_blob);ck(label+" SHA256",sha256(b)===pin.sha256);}
 const S=I.sources;
 for(const k of Object.keys(S)) hash("intake "+k,S[k],I.pins[k]);
 hash("seven-profile addendum",I.fourthProfiles.raw,I.fourthProfiles.pin);
 hash("parent peer addendum",I.parentPeer.raw,I.parentPeer.pin);
 const peer=JSON.parse(I.parentPeer.raw);
 ck("parent peer closed",peer.status==="PASS_SOURCE_API_MANUAL"&&peer.checks===540&&peer.findings.length===18);
 for(const [k,v] of [["core",I.fourthProfiles.pin],["original",I.pins.parent],["originalAudit",I.pins.parentAudit]])
   ck("reused peer exact "+k,peer.selected[k].git_blob===v.git_blob&&peer.selected[k].sha256===v.sha256);
 ck("parent report exact",peer.selected_report.git_blob===I.parentPeerReport.git_blob);
 ck("no replay in review scope",I.scope.oldComparisonsReplayed===0&&I.scope.classifiersReplayed===0&&I.scope.native===0);

 const h=S.selectedHistory,old=S.originalHistory,add=S.historyAddition;
 ck("one literal added block",h.split(add).length===2);
 ck("full old-source inverse",h.replace(add,"")===old);
 ck("history appended only before final namespace",h.endsWith("\nend P196.Direct196Nongrowth.ElevenFifthSamePredecessors\n"));
 ck("two private and one public new declarations",(add.match(/^private theorem /gm)||[]).length===2&&(add.match(/^theorem /gm)||[]).length===1);
 ck("no axioms or placeholders",!/\b(?:sorry|admit|axiom)\b/.test(trimComments(add))&&!/\b(?:sorry|admit|axiom)\b/.test(trimComments(S.selectedActual)));
 const g=Def(old,"GCell"),fh=Def(old,"FifthHistory");
 eq("GCell unchanged exact domain",g.domain,"(out prev l back x u b v : Nat)");
 eq("GCell bounded quotient interface",g.body,
 "x ≤ 18 ∧ u ≤ 1 ∧ b ≤ 1 ∧ v ≤ 1 ∧ u = (x+l)/10 ∧ b = (x+v)/10 ∧ out + 10*(u+back) = x+prev+l+b");
 const c=D(h,"private theorem boundary_current_fifth_small"),z=D(h,"private theorem boundary_fifth_after_zero_cases");
 eq("current helper domain",c.domain,"(r x u b v : Nat) (hBoundary : r = 4 ∨ r = 9) (hxsmall : x ≤ 10) (h : GCell r 2 0 0 x u b v)");
 eq("current helper result",c.result,"x = r-2 ∧ u = 0 ∧ b = 0");
 eq("current helper exposes every quotient bound",c.body,"by obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h rcases hBoundary with rfl | rfl <;> omega");
 eq("following helper domain",z.domain,"(r x u b v : Nat) (hBoundary : r = 4 ∨ r = 9) (h : GCell (r-2) 0 0 0 x u b v)");
 eq("following helper retains both phases",z.result,"x = r-2 ∨ x = r+7");
 eq("following helper proof",z.body,"by obtain ⟨hx,hu,hb,hv,hl,hh,he⟩ := h rcases hBoundary with rfl | rfl <;> omega");
 const o=D(old,"theorem numeric_after_five"),n=D(h,"theorem numeric_after_five_four_or_nine");
 ck("new full17 names",n.names.join(" ")==="n t hn ht a e d V W L r ha he hd hL hBoundary hcurrent");
 ck("old full18 stays",o.names.length===18);
 eq("full17 domain uses only boundary alternative",n.domain,o.domain.replace("(hr0 : 5 ≤ r) (hr1 : r ≤ 8)","(hBoundary : r = 4 ∨ r = 9)"));
 eq("full17 preserves FifthHistory",n.result,o.result);
 const mapped=o.body.replaceAll("current_fifth_small","boundary_current_fifth_small").replaceAll("fifth_after_zero_cases","boundary_fifth_after_zero_cases").replaceAll("hr0 hr1","hBoundary");
 ck("new main proof exact reuse after declared substitution",mapped===n.body);
 ck("new helper names not imported or shadowed",!old.includes("boundary_current_fifth_small")&&!old.includes("boundary_fifth_after_zero_cases"));
 const fa=spine(prop(fh.body));
 ck("FifthHistory ten fields",fa.length===10);
 eq("FifthHistory widths",fa.slice(0,4).map(x=>x.raw).join(" ∧ "),"5 ≤ V ∧ 6 ≤ W ∧ W = V+1 ∧ L = W+1");
 eq("FifthHistory same current incoming",fa[4].raw,"P196.Direct196Nongrowth.Prefix1715SamePredecessor.Incoming (columnSum e W) W L 11");
 eq("FifthHistory exact five earlier alternatives",fa[9].raw,
 "[columnSum a V 0,columnSum a V 1,columnSum a V 2,columnSum a V 3,columnSum a V 4] ∈ [[9,16,2,0,r-2],[9,16,2,0,r+7],[9,16,11,0,r-2],[9,16,11,0,r+7],[9,16,11,9,r+7]]");
 let start=0;
 for(let i=0;i<3;i++) start=callx("current boundary call "+i,n.body,"boundary_current_fifth_small",
 ["r","(q 4)","(carry q 5)","(carry q (W-4))","(carry q (W-5))","hBoundary",i===2?"(by omega)":"hbound","hcellE"],start);
 start=0;for(let i=0;i<2;i++)start=callx("following boundary call "+i,n.body,"boundary_fifth_after_zero_cases",
 ["r","(p 4)","(carry p 5)","(carry p (V-4))","(carry p (V-5))","hBoundary","hc"],start);
 const qfields=spine(prop(g.body));
 eq("GCell first field bounds x",qfields[0].raw,"x ≤ 18");
 ["u ≤ 1","b ≤ 1","v ≤ 1"].forEach((v,i)=>eq("GCell binary "+i,qfields[i+1].raw,v));
 ck("all new boundary calls preserve hBoundary",calls.filter(v=>v.label.includes("boundary")).every(v=>v.arguments.includes("hBoundary")));

 // Exact affine identities over arbitrary natural x,v,r after binary u,b split.
 // Vector order is x,v,r,constant. Each inequality has nonnegative value;
 // equality vectors may be added/subtracted without changing the implication.
 function sum(ts){return ts.reduce((a,[k,v])=>a.map((x,i)=>x+k*v[i]),[0,0,0,0]);}
 function cert(label,ts,target){const value=sum(ts);ck(label,value.every((v,i)=>v===target[i]),{terms:ts,result:value});certificates.push({label,terms:ts,identity:target});}
 cert("u1 b0 impossible: floor U lower + floor B upper + v>=0",
 [[1,[1,0,0,-10]],[1,[-1,-1,0,9]],[1,[0,1,0,0]]],[0,0,0,-1]);
 cert("u0 b1 impossible: floor B lower + v<=1 - balance",
 [[1,[1,1,0,-10]],[1,[0,-1,0,1]],[-1,[1,0,-1,3]]],[0,0,1,-12]);
 cert("small u1 b1 impossible: x<=10 + balance",
 [[1,[-1,0,0,10]],[1,[1,0,-1,-7]]],[0,0,-1,3]);
 cert("u0 b0 balance gives x=r-2",[[1,[1,0,-1,2]]],[1,0,-1,2]);
 cert("u1 b1 balance gives x=r+7",[[1,[1,0,-1,-7]]],[1,0,-1,-7]);
 for(const r of [4,9]){
   ck("Nat subtraction defined at boundary "+r,r>=2&&Math.max(0,r-2)===r-2);
   ck("u0 b1 contradiction at boundary "+r,r-12<0);
   ck("small u1 b1 contradiction at boundary "+r,3-r<0);
   ck("small output exact coefficient "+r,(r-2)+2===r);
   for(const phase of [0,1])for(const v of [0,1]){
     const x=phase===0?r-2:r+7,u=phase,b=phase;
     ck("following feasible phase "+r+"/"+phase+"/"+v,
       x<=18&&u===Math.floor(x/10)&&b===Math.floor((x+v)/10)&&r-2+10*u===x+b,
       {r,x,u,b,v});
   }
 }
 // No old classifier, orbit producer, scalar table, or author checker is invoked.
 const A=D(S.selectedActual,"theorem global_not_nine_fifteen_sixteen_fifth_history");
 const P=D(S.parent,"theorem global_not_nine_fifteen_sixteen_fourth_profiles");
 ck("actual original8",A.names.join(" ")==="t ell W d e g hCommon hK3");
 eq("actual original8 domain retained",A.domain,P.domain);
 const ap=prop(A.result),pp=prop(P.result);
 ck("actual top conjunction",ap.kind==="and"&&pp.kind==="and");
 eq("existing full head retained",ap.left.raw,pp.left.raw);
 ck("same existential witnesses",ap.right.kind==="exists"&&pp.right.kind==="exists");
 eq("same p,L existential",ap.right.binders,pp.right.binders);
 const ac=spine(ap.right.body),pc=spine(pp.right.body);
 ck("exact one new actual conjunct",ac.length===pc.length+1&&pc.length===10);
 pc.forEach((v,i)=>eq("whole parent conjunct "+i,ac[i].raw,v.raw));
 const guards=["columnSum g W 0 = 11","carry (columnSum p L) L = 0",
 "carry (T (columnSum p L) L) L = 0","carry (R (columnSum p L) L) L = 0",
 "columnSum g W 1 = 2","columnSum p L 2 = 15","columnSum p L 3 = 11",
 "Q (columnSum p L) L 3 = 16"];
 const newResult=afterArrows(ac.at(-1),guards);
 eq("actual appended exact predicate",newResult.raw,"ActualFifthPredecessors t L p");
 const oldLast=afterArrows(pc.at(-1),guards);
 ck("seven-profile branch pair",oldLast.kind==="and");
 eq("seven-profile same input",oldLast.left.raw,"SixteenSevenProfiles (columnSum p L) L");
 const sf=Def(S.parent,"SixteenSevenProfiles");
 const sfparts=spine(prop(sf.body));
 ck("seven-profile fourth field path",sfparts.length===4);
 eq("hSeven exact .1.2.2.2 source",args(A.body,"have hRows :=",1).out[0],"hSeven.1.2.2.2");
 ck("projection reaches FourthProfiles",sfparts[3].raw.startsWith("P196.Direct196Nongrowth.GrowingSixteenFourthProfiles.FourthProfiles"));
 const fp=Def(I.fourthProfiles.raw,"FourthProfiles");
 eq("FourthProfiles thirteen fields",fp.domain,"(u v r g e ua va ra gn gb un vn rn : Nat)");
 const seven=[];let pn=prop(fp.body);while(pn.kind==="or"){seven.push(pn.left);pn=pn.right;}seven.push(pn);
 ck("seven exact alternatives",seven.length===7);
 const rows=seven.map((row,i)=>{
   const hit=row.raw.match(/=\s*\[([0-9,\s]+)\]\s*$/);
   ck("list equality row "+i,!!hit);
   const nums=hit[1].split(",").map(x=>Number(x.trim()));
   ck("thirteen tuple fields "+i,nums.length===13);
   ck("r split covers row "+i,nums[0]===4||nums[0]===9||(5<=nums[0]&&nums[0]<=8));
   return nums;
 });
 ck("seven head values retained",rows.map(x=>x[0]).join(",")==="4,5,5,6,6,6,9");
 ck("no new scalar classification in actual",A.body.includes("have hHead := (List.cons.inj h).1")&&A.body.includes("rcases hRows with h | h | h | h | h | h | h"));
 const af=Def(S.selectedActual,"ActualFifthPredecessors"),an=prop(af.body);
 eq("ActualFifthPredecessors domain",af.domain,"(t L : Nat) (p : Nat → Nat)");
 ck("two canonical predecessors existential",an.kind==="exists");
 eq("predecessor witness types",an.binders,"(a b : Nat → Nat) (V H : Nat)");
 const afp=spine(an.body);ck("predecessor predicate three fields",afp.length===3);
 ["Canonical (orbit 196 ((t - 6) - 2)) a V","Canonical (orbit 196 ((t - 6) - 1)) b H",
 "FifthHistory a b V H L (columnSum p L 4)"].forEach((x,i)=>eq("same-clock predecessor field "+i,afp[i].raw,x));
 const eh=Def(S.earlierHistory,"EarlierHistory");const ei=eh.body.indexOf("Canonical ");ck("EarlierHistory local u definition",eh.body.slice(0,ei).trim()==="let u := columnSum p L");
 const ehp=spine(prop(eh.body.slice(ei)));ck("EarlierHistory eight fields",ehp.length===8);
 eq("retained actual canonical p",ehp[0].raw,"Canonical (orbit 196 (t - 6)) p L");
 eq("retained width29",ehp[1].raw,"29 ≤ L");
 const et=afterArrows(ehp[7],["columnSum g W 0 = 11","carry u L = 0","carry (T u L) L = 0","carry (R u L) L = 0"]);
 eq("earlier prefix implication path",project(et,[2,1]).raw,"columnSum g W 1 = 2 → ThreeZeroPrefix u L");
 const tprefix=spine(prop(Def(S.earlierHistory,"ThreeZeroPrefix").body));
 eq("prefix first",tprefix[0].raw,"u 0 = 1");eq("prefix second",tprefix[1].raw,"u 1 = 7");
 const common=spine(prop(Def(S.originalSpec,"CommonFrame").body));
 eq("CommonFrame first-hit time",common[0].raw,"110 ≤ T");
 ck("time room affine",110-6>=5);
 ck("width room affine",29>=6);
 eq("actual same prefix proof",A.body.slice(A.body.indexOf("have hCurrent"),A.body.indexOf("have hTime")),
 "have hCurrent : [columnSum p L 0, columnSum p L 1, columnSum p L 2,columnSum p L 3, columnSum p L 4] = [1,7,15,11,columnSum p L 4] := by simp only [hPrefix.1,hPrefix.2.1,hFifteen,hThird]");
 ck("no replacement current witness",A.body.includes("refine ⟨hExisting, p, L, hHistory, hOldBranch, hFutureBranch,")&&A.body.includes("hTenBranch, hSixteenBranch, hSevenBranch, ?_⟩"));
 callx("actual parent8",A.body,"global_not_nine_fifteen_sixteen_fourth_profiles",["t","ell","W","d","e","g","hCommon","hK3"]);
 callx("same seven antecedents8",A.body,"have hSeven := hSevenBranch",["hEleven","hcU","hcT","hcR","hTwo","hFifteen","hThird","hSixteen"]);
 callx("same earlier-history antecedents4",A.body,"hTail",["hEleven","hcU","hcT","hcR"],A.body.indexOf("have hPrefix"));
 callx("new full17 actual call",A.body,"numeric_after_five_four_or_nine",
 ["196","(t - 6)","(by decide)","hTime","a","b","p","V","H","L","(columnSum p L 4)","ha","hb","hp","(by omega)","hBoundary","hCurrent"]);
 callx("unchanged full18 middle call",A.body,"exact numeric_after_five ",
 ["196","(t - 6)","(by decide)","hTime","a","b","p","V","H","L","(columnSum p L 4)","ha","hb","hp","(by omega)","hr0","hr1","hCurrent"]);
 const ce=D(S.foundation,"theorem canonical_exists"),op=D(S.foundation,"theorem orbit_positive");
 eq("canonical_exists exact full2",ce.domain,"(n : Nat) (hn : 0 < n)");
 eq("canonical_exists existential",ce.result,"∃ d L, Canonical n d L");
 eq("orbit_positive exact full3",op.domain,"(n : Nat) (hn : 0 < n) (k : Nat)");
 eq("orbit_positive conclusion",op.result,"0 < Lychrel196.orbit n k");
 let cp=0,po=0;
 for(const k of [2,1]){
   cp=callx("canonical predecessor "+k,A.body,"DecimalDigits.canonical_exists",
    ["(orbit 196 ((t - 6) - "+k+"))","(DecimalDigits.orbit_positive 196 (by decide) ((t - 6) - "+k+"))"],cp);
   po=callx("positive predecessor "+k,A.body,"DecimalDigits.orbit_positive",
    ["196","(by decide)","((t - 6) - "+k+")"],po);
 }
 ck("actual does not strengthen selected r to middle interval",A.body.includes("rcases hCases with hBoundary | ⟨hr0, hr1⟩"));
 const na=D(S.selectedHistoryAudit,"example"),aa=D(S.selectedActualAudit,"example");
 eq("provider full audit domain",na.domain,n.domain);eq("provider full audit conclusion",na.result,n.result);
 eq("actual full audit domain",aa.domain,A.domain);eq("actual full audit conclusion",aa.result,A.result);
 callx("provider audit17",na.body,"numeric_after_five_four_or_nine",n.names);
 callx("actual audit8",aa.body,"global_not_nine_fifteen_sixteen_fifth_history",A.names);
 ck("provider audit exact axiom query",S.selectedHistoryAudit.includes("#print axioms P196.Direct196Nongrowth.ElevenFifthSamePredecessors.numeric_after_five_four_or_nine"));
 ck("actual audit exact axiom query",S.selectedActualAudit.includes("#print axioms Direct196Nongrowth.K3NotNineFifteenSixteenFifthHistory.global_not_nine_fifteen_sixteen_fifth_history"));
 ck("source-only not promoted",I.scope.qualification.includes("not Lean compilation"));
 findings.push(
 "The selected provider is the exact old source plus one 7060-byte block; all old5..8 theorems and proofs remain literal.",
 "Both new scalar helpers use the complete bounded GCell interface. The two incompatible bit phases have explicit unbounded affine contradictions; both allowed predecessor phases remain.",
 "The new full17 main proof is a byte-exact reuse of old full18 after only the two helper names and boundary-proof arguments are substituted.",
 "The full17 has no extra canonical, room, future, guard or phase premise. The old same-row inverse contracts are reused without proof replay.",
 "The seven inherited tuple heads are4,5,5,6,6,6,9. List-head projection supplies the new boundary/middle split without a new classifier.",
 "All ten original existential conjuncts and the exact original8 caller domain remain at the same p,L; the appended field uses the same eight conditional antecedents.",
 "The predecessor rows are canonical at (t-6)-2 and (t-6)-1. The current row p is not replaced, and no total digit-function equality is introduced.",
 "CommonFrame110<=t supplies t-6>=5 and retained EarlierHistory29<=L supplies all current-width room.",
 "The source and both fully applied audits agree on every public binder and conclusion.",
 "Closed parent540/18 is bound by exact cfff/f078/e89 and reused; its proof/classifier and prior author81 are not rerun.",
 "Reviewer386 authored adjacent earlier-history and crop interfaces, not the two Root candidate proofs. This disclosure does not give independent credit to those ancestors.",
 "One new source/API/manual comparison, zero native or ancestor comparisons. Inherited uncompiled qualifications and the absence of global closure remain explicit."
 );
 return{schema:"p196-fifth-boundary-independent-report-v1",status:"PASS_SOURCE_API_MANUAL",reviewer:386,owner:370,
 checks:checks.length,findings:findings.length,calls:calls.length,operands:calls.reduce((s,c)=>s+c.arity,0),
 affineCertificates:certificates.length,boundaryPhasesRetained:4,sevenHeadProjection:rows.map(x=>x[0]),
 selected:{history:I.pins.selectedHistory,historyAudit:I.pins.selectedHistoryAudit,actual:I.pins.selectedActual,actualAudit:I.pins.selectedActualAudit},
 parentReuse:{checks:540,findings:18,binding:I.parentPeer.pin,report:I.parentPeerReport,complete:I.parentPeerComplete},
 records:checks,callLedger:calls,certificates,findingsText:findings,failures:[],
 scope:I.scope,adjacentDisclosure:I.manualNotes[6],qualification:I.scope.qualification};
}

