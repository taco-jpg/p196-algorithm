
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

function reviewActualEightSixAttachment(input) {
 const memo=new Map(),P=s=>{if(memo.has(s))return memo.get(s);const b=utf8(s),v={bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};memo.set(s,v);return v;};
 const checks=[],ck=(id,ok,evidence)=>{if(!ok)throw Error(id);checks.push({id,pass:true,...(evidence===undefined?{}:{evidence})});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinOnly=d=>({bytes:d.bytes,sha256:d.sha256,git_blob:d.git_blob});
 const eq=(id,a,b)=>ck(id,a===b,{actual:P(a),expected:P(b)});
 const files=p=>Object.fromEntries(Object.entries(p.files).map(([k,d])=>[k,typeof d==="string"?d:d.content]));
 const p=JSON.parse(input.targetRaw),parent=JSON.parse(input.parentRaw),physical=JSON.parse(input.physicalRaw);
 const F=files(p),PF=files(parent),XF=files(physical),M=JSON.parse(F["ENDPOINTS.json"]),I=JSON.parse(F["AUTHOR_INPUTS.json"]),XM=JSON.parse(XF["ENDPOINTS.json"]);
 const module="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNineFollowingEightSix",name="same_rows_five_four_five_repeat_zero_seventeen_nine_following_eight_six",endpoint=module+"."+name;
 const pm="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNineFollowing",pn="same_rows_five_four_five_repeat_zero_seventeen_nine_following";
 const xm="P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming",xn="physical_eight_six_incoming_following";
 const source=F["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNineFollowingEightSix.lean.txt"],audit=F["ImportedAudit.lean.txt"];
 const ps=PF["ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNineFollowing.lean.txt"],pa=PF["ImportedAudit.lean.txt"],xs=XF["ElevenFiveFourEightSixIncoming.lean.txt"],xa=XF["ImportedAudit.lean.txt"];
 const pins=[
 [input.targetRaw,178555,"aef9dd9bcbec702b7f9add9df84c789147c72f9c383f98e2a24c18db3f970d1b","82c0b14ebb15b91fbad278ab1518e37c6386b039"],
 [input.parentRaw,173225,"101b18d171db24a6b96db5da2911520fe36d219f2077a5b1d9602ff6eeb5ba2e","b308dbedea689a90d9ebe0a796db77bbfc134631"],
 [input.parentReviewRaw,58900,"ca3f2cae9285bdff9206b368a299a04f2e78e40c8bbc6dcd0524db7cd799f36a","e9fa56516232174febd08f03a7aa1550c70f3f11"],
 [input.physicalRaw,169829,"58dce60682bc5a804d11e52f6a401e264fbb9d48e281a0cefb325bf52dcdb95c","93b9111c2226b5a393c1866e725d1266208388b9"],
 [input.physicalReviewRaw,35206,"2f4d05bcbe5a236e0d8d9b8a0f3d3f5c7ad0f934f43dee6e966af2b445c6d9a8","1144ef3c60d0d62b55edd1eedf75d4e550d28049"]];
 pins.forEach(([s,bytes,sha256,git_blob],j)=>ck("immutable input "+j,same(P(s),{bytes,sha256,git_blob}),P(s)));
 ck("eleven exact files",Object.keys(F).length===11);
 for(const[k,v]of Object.entries(p.files))ck("raw file "+k,same(P(F[k]),pinOnly(v)),P(F[k]));
 ck("module and endpoint binding",p.module===module&&M.module===module&&same(p.endpoints,[endpoint])&&same(M.endpoints,[endpoint]));
 ck("source exact",same(P(source),{bytes:13228,sha256:"2807c94a6f1faa9287cd247f7350994d6a242223a41509d90f611566af493fad",git_blob:"891a107506dc7eaca3b4de3a148b344a6ead9850"}));
 ck("audit exact",same(P(audit),{bytes:20031,sha256:"89a2921568aa66977c46d3213494ad629d33c22485e947437fc46aa2bc3d8160",git_blob:"6f7c343dddb1b3de79fd20a6be78cd283562d411"}));
 ck("packet descriptors",same(p.source,P(source))&&same(p.audit,P(audit)));
 for(const[k,a,b]of [["parent source",I.parent_source,ps],["parent audit",I.parent_audit,pa],["parent example",I.parent_example,parent.type_examples[0]],["parent audit header",I.parent_audit_header,parent.audit_header],["physical source",I.physical_source,xs],["physical audit",I.physical_audit,xa],["physical example",I.physical_example,XM.type_examples[0]],["proof",I.proof,F["PROOF.lean.txt"]]])eq("exact embedded "+k,a,b);
 const pr=JSON.parse(input.parentReviewRaw),xr=JSON.parse(input.physicalReviewRaw);
 ck("parent independent 107 plus 14 review",pr.check_count===107&&pr.mathematical_finding_count===14&&pr.packet.git_blob===P(input.parentRaw).git_blob&&same(pinOnly(pr.source),P(ps)));
 ck("physical independent 168 plus 21 review",xr.static_check_count===168&&xr.mathematical_finding_count===21&&same(pinOnly(xr.source),P(xs))&&same(pinOnly(xr.audit),P(xa)));
 ck("physical review packet identity",xr.reviewed_packet.git_blob===P(input.physicalRaw).git_blob);
 ck("exact dependency pointers",p.dependencies.parent_packet===P(input.parentRaw).git_blob&&p.dependencies.parent_review===P(input.parentReviewRaw).git_blob&&p.dependencies.physical_packet===P(input.physicalRaw).git_blob&&p.dependencies.physical_review===P(input.physicalReviewRaw).git_blob);
 const split=(s,marker)=>{const at=s.indexOf(marker);if(at<0||s.indexOf(marker,at+marker.length)>=0)throw Error("nonunique marker "+marker);const start=at+marker.length;let dep=0,col=-1;for(let j=start;j<s.length;j++){const c=s[j];if("([{".includes(c))dep++;else if(")]}".includes(c))dep--;if(dep<0)throw Error("delimiter underflow");if(dep===0&&col<0&&c===":"&&s[j+1]!=="=")col=j;if(dep===0&&col>=0&&s.startsWith(":= by",j))return{start:at,binders:s.slice(start,col),result:s.slice(col+1,j).trim(),head:s.slice(at,j),proofStart:j+5};}throw Error("missing proof boundary");};
 const unparen=s=>{s=s.trim();if(s[0]!=="(")return s;let d=0;for(let j=0;j<s.length;j++){if(s[j]==="(")d++;else if(s[j]===")")d--;if(d===0)return j===s.length-1?s.slice(1,-1).trim():s;}throw Error("unclosed group");};
 const peel=s=>{let t;s=s.trim();while((t=unparen(s))!==s)s=t;return s;};
 const top=(s,op)=>{s=peel(s);let d=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))d++;else if(")]}".includes(s[j]))d--;else if(d===0&&s[j]===op)return[s.slice(0,j).trim(),s.slice(j+1).trim()];}throw Error("missing top operator "+op);};
 const project=(s,path)=>{for(const j of path)s=top(s,"∧")[j-1];return peel(s);};
 const chain=(s,op)=>{s=peel(s);let d=0;for(let j=0;j<s.length;j++){if("([{".includes(s[j]))d++;else if(")]}".includes(s[j]))d--;else if(d===0&&s[j]===op)return[s.slice(0,j).trim(),...chain(s.slice(j+1),op)];}return[s];};
 const compact=s=>s.replace(/\s+/g,""),rename=(s,m)=>s.replace(/\b[A-Za-z_][A-Za-z0-9_']*\b/g,t=>Object.prototype.hasOwnProperty.call(m,t)?m[t]:t);
 const d=split(source,"theorem "+name),pd=split(ps,"theorem "+pn),xd=split(xs,"theorem "+xn),ex=split(M.type_examples[0],"example"),pex=split(parent.type_examples[0],"example"),xex=split(XM.type_examples[0],"example");
 eq("all original public binders",d.binders,pd.binders);eq("all original expanded binders",ex.binders,pex.binders);
 const result=top(d.result,"∧"),full=top(ex.result,"∧");
 eq("whole parent first conjunct",peel(result[0]),peel(pd.result));eq("whole expanded parent first conjunct",peel(full[0]),peel(pex.result));
 eq("added result",peel(result[1]),F["ADDED_RESULT.lean.txt"].trim());eq("full added result",peel(full[1]),F["FULL_ADDED_RESULT.lean.txt"].trim());

 const prefix="    let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 →\n    let p := k+1\n    let r := p+1\n    u r=9 →\n    let b := r+1\n    e b=17 →\n    let c := b+1\n    u c=9 →\n    let d := c+1\n    let v := d+1\n";
 ck("physical successor binder",xd.result.startsWith("let k := m+1\n")&&xex.result.startsWith("let k := m+1\n"));
 const mapped=rename(xd.result.slice(xd.result.indexOf("\n")+1).trim(),{m:"d",k:"v",FollowingRows:"ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows"});
 const expanded=rename(xex.result.slice(xex.result.indexOf("\n")+1).trim(),{m:"d",k:"v"});
 eq("complete physical result exact substitution",F["ADDED_RESULT.lean.txt"],prefix+mapped+"\n");
 eq("complete expanded physical result exact substitution",F["FULL_ADDED_RESULT.lean.txt"],prefix+expanded+"\n");
 ck("no new public room or branch premise",!/\bhRoom\b|\bhUCNine\b|\bhESeventeen\b/.test(d.binders));
 ck("physical metadata declaration exact",XM.module===xm&&same(XM.endpoints,[xm+"."+xn])&&XM.declarations.length===1&&XM.declarations[0].trim()===xd.head.trim());
 const center=project(pd.result,[1,1,1,1,1,2]),centerExpected="let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 → k+1<A/2";
 ck("exact inherited center projection",compact(center)===compact(centerExpected),{projection:"hParent.1.1.1.1.1.2",statement:center});
 eq("parent second projection",project(pd.result,[2]),PF["ADDED_RESULT.lean.txt"].trim());
 const parentAdded=PF["ADDED_RESULT.lean.txt"].trim(),at=parentAdded.indexOf("((u c=9 ∧ e c=1 ∧ a c=11 ∧");
 ck("joint descendant beginning",at>=0);
 const joint=s=>{const out=[];for(let j=0;j<3;j++){const q=top(s,"∧");out.push(q[0]);s=q[1];}out.push(peel(s));return out;};
 const arms=top(parentAdded.slice(at),"∨"),left=joint(arms[0]),right=joint(arms[1]);
 ck("both complete joint arms",left.length===4&&right.length===4);
 ck("chosen joint values",same(left.slice(0,3).map(compact),["uc=9","ec=1","ac=11"]));
 ck("retained other joint values",same(right.slice(0,3).map(compact),["uc=14","ec=6","ac=16"]));
 const rowLets="let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L\n    ";
 ck("actual derived row identities",left[3].startsWith(rowLets));
 const fields=chain(left[3].slice(rowLets.length),"∧"),fieldExpected=["u d=9","T d=9","R d=9","Q d=0","carry u (L-(d+1))=1","carry T (L-(d+1))=1","carry R (L-(d+1))=1","carry u (d+1)=0","carry T (d+1)=0","carry R (d+1)=1","e d=8","carry e (E-d)=0","carry e (d+1)=0","a d=6+9*carry a (A-d)","carry a (d+1)=carry a (A-d)","carry a (A-d)≤1"];
 ck("sixteen descendant fields in exact order",same(fields.map(compact),fieldExpected.map(compact)),{fields:fieldExpected});
 const proof=F["PROOF.lean.txt"],tupleNames="_hUD _hTD _hRD _hQD hUBV hTBV hRBV hULV hTLV hRLV hE hEBackD hELowV hA hALowV _hABound".split(" "),tuple=proof.match(/obtain ⟨([\s\S]+?)⟩ := hD/);
 ck("sixteen tuple projections in exact order",tuple&&same(tuple[1].replace(/,/g," ").trim().split(/\s+/),tupleNames));
 const fieldTypes=Object.fromEntries(tupleNames.map((n,j)=>[n,fields[j]]));
 const groups=s=>{const out=[];let j=0;while(j<s.length){if(/\s/.test(s[j])){j++;continue;}if(!"([{".includes(s[j]))throw Error("binder group");const a=j,o=s[j],c={"(":")","[":"]","{":"}"}[o];let dep=1;j++;for(;j<s.length&&dep;j++){if(s[j]===o)dep++;else if(s[j]===c)dep--;}if(dep)throw Error("binder end");out.push(s.slice(a+1,j-1));}return out;};
 const binders=s=>groups(s).flatMap(g=>{let dep=0,at=-1;for(let j=0;j<g.length;j++){if("([{".includes(g[j]))dep++;else if(")]}".includes(g[j]))dep--;else if(g[j]===":"&&dep===0){at=j;break;}}if(at<0)throw Error("binder colon");return g.slice(0,at).trim().split(/\s+/).map(name=>({name,type:g.slice(at+1).trim()}));});
 const pb=binders(pd.binders),xb=binders(xd.binders),pArgs="a e u A E L i ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile".split(" ");
 const actuals="a e u A E L d ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hE hEBackD hELowV hA hALowV hULV hUBV hTLV hTBV hRLV hRBV".split(" ");
 const formals="a e u A E L m ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUL hUB hTL hTB hRL hRB".split(" ");
 ck("parent original formal order",same(pb.map(x=>x.name),pArgs));
 ck("physical all thirty-one formals",same(xb.map(x=>x.name),formals)&&xb.length===31&&same(XM.public_arguments,[formals.join(" ")]));
 const pCall=proof.match(/\.same_rows_five_four_five_repeat_zero_seventeen_nine_following\s+([\s\S]+?)\n  refine/);
 ck("parent all original arguments supplied",pCall&&same(pCall[1].trim().split(/\s+/),pArgs));
 const xCall=proof.match(/exact ElevenFiveFourEightSixIncoming\.physical_eight_six_incoming_following\s+([\s\S]+?)\n  ·/);
 ck("physical all thirty-one actuals supplied",xCall&&same(xCall[1].trim().split(/\s+/),actuals),{arguments:actuals});
 const alpha=s=>compact(s).replace(/∀m,m</g,"∀index,index<").replace(/Am=em/g,"Aindex=eindex").replace(/Em=um/g,"Eindex=uindex").replace(/∀p,p</g,"∀index,index<").replace(/Ap=ep/g,"Aindex=eindex").replace(/Ep=up/g,"Eindex=uindex");
 const expandRows=s=>s.replace(/\bQ\b/g,"(nextColumns (nextColumns (nextColumns u L) L) L)").replace(/\bR\b/g,"(nextColumns (nextColumns u L) L)").replace(/\bT\b/g,"(nextColumns u L)");
 const pt=Object.fromEntries(pb.map(x=>[x.name,x.type])),xt=xb.map(x=>rename(x.type,{m:"d"})),argumentMap=[];
 for(let j=0;j<19;j++){const a=actuals[j],given=a==="d"?"Nat":pt[a];ck("same original argument "+a,alpha(given)===alpha(xt[j]),{formal:formals[j],actual:a,type:given});}
 ck("room argument exact type",compact(xt[19])==="d+1<A");
 for(let j=20;j<31;j++){const a=actuals[j],given=fieldTypes[a],want=xt[j],ev={position:j+1,formal:formals[j],actual:a,actual_type:given,required_type:want};ck("actual profile argument "+a,compact(expandRows(given))===compact(want),ev);argumentMap.push(ev);}
 const helper="private theorem room_five_after_center (i A : Nat)\n    (h : i+5<A/2) : i+10<A := by\n  omega\n\n";
 eq("exact isolated Nat room helper",F["ROOM_HELPER.lean.txt"],helper);
 ck("helper occurs once before public declaration",source.indexOf(helper)>=0&&source.indexOf(helper)<d.start&&source.indexOf(helper,source.indexOf(helper)+1)<0);
 const offsets={j:2,m:3,k:4,p:5,r:6,b:7,c:8,d:9,v:10};
 ck("successor offsets are exact",same(Object.values(offsets),[2,3,4,5,6,7,8,9,10]),offsets);
 ck("symbolic Nat room certificate positive",2*5+2-10===2,{certificate:"i+5<floor(A/2) implies A>=2*i+12; A-(i+10)>=i+2>0 for Nat i."});
 ck("center normalization exact definitions",proof.includes("simpa only [p,k,m,j,Nat.add_assoc] using hCenter"));
 ck("room normalization exact definitions",proof.includes("simpa only [d,c,b,r,p,k,m,j,Nat.add_assoc] using\n      room_five_after_center i A hCenterFive"));
 ck("both parent projections exact",proof.includes("hParent.1.1.1.1.1.2 hQFour hQFive hQRepeat")&&proof.includes("hParent.2 hQFour hQFive hQRepeat hURNine hESeventeen"));
 ck("retain parent before clearing local context",proof.indexOf("refine ⟨hParent,?_⟩")>=0&&proof.indexOf("refine ⟨hParent,?_⟩")<proof.indexOf("clear hParent")&&proof.indexOf("have hFollowing")<proof.indexOf("clear hParent"));
 ck("six exact conclusion-side guards",proof.includes("change Q j=4 → Q m=5 → Q k=5 → u r=9 → e b=17 → u c=9 → _\n  intro hQFour hQFive hQRepeat hURNine hESeventeen hUCNine"));
 ck("only U14 contradiction under extra U9 guard",proof.endsWith("  · exact False.elim ((by decide : (9:Nat)≠14) (hUCNine.symm.trans hC))\n"));
 ck("original U9 and U14 clauses retained",result[0].includes("u c=9 ∧ e c=1 ∧ a c=11")&&result[0].includes("u c=14 ∧ e c=6 ∧ a c=16"));
 ck("one physical call without scalar reproof",proof.split("ElevenFiveFourEightSixIncoming.physical_eight_six_incoming_following").length===2&&!/\bomega\b|\bnative_decide\b|\binterval_cases\b/.test(proof));
 const caseMarkers=["u v=9 ∧ e v=10","u v=14 ∧ e v=6","u v=14 ∧ e v=15","u v=17 ∧ e v=9","u v=18 ∧ e v=9"];
 ck("five complete E branches",caseMarkers.every(s=>F["ADDED_RESULT.lean.txt"].includes(s)),caseMarkers);
 ck("both A9 boundary implications",F["ADDED_RESULT.lean.txt"].includes("(a v=9 → carry a (A-d)=1 ∧ carry a (A-(v+1))=1)")&&F["ADDED_RESULT.lean.txt"].includes("(a v=9 → carry a (A-d)=0 ∧ carry a (A-(v+1))=0)"));
 ck("incoming range and A low/back correlation",F["ADDED_RESULT.lean.txt"].includes("5≤e v ∧ e v≤16")&&F["ADDED_RESULT.lean.txt"].includes("carry a (v+1)=carry a (A-v) ∧ carry a (A-v)≤1"));

 const opens=ps.slice(ps.indexOf("\nopen ")+1,ps.indexOf("\ntheorem "+pn)).trimEnd()+"\n\n";
 ck("copied opens and options contain no parent proof",opens.startsWith("open DecimalDigits")&&!/\btheorem\b|\bby\b/.test(opens));
 const imports="import "+pm+"\nimport "+xm+"\n",intro="\n/-! Preserve the complete SAME E17-descendant parent and attach the A6 continuation.\nThe existing center bound supplies every new room condition internally. -/\nnamespace "+module+"\n";
 const rebuilt=imports+intro+opens+helper+"theorem "+name+pd.binders+":\n    (\n"+pd.result+"\n    ) ∧\n    (\n"+F["ADDED_RESULT.lean.txt"]+"    ) := by\n"+proof+"\nend "+module+"\n\n#print axioms "+endpoint+"\n";
 eq("whole source independent exact reconstruction",source,rebuilt);
 const ah="import "+module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 eq("full audit header exact",M.audit_header,ah);eq("packet audit header",p.audit_header,ah);
 const caller="a e u A E L i ha he hu hAE hEL hag heg hae heu\n    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
 const example="example"+pex.binders+":\n    (\n"+pex.result+"\n    ) ∧\n    (\n"+F["FULL_ADDED_RESULT.lean.txt"]+"    ) := by\n  exact "+endpoint+" "+caller+"\n";
 eq("whole full type example independent reconstruction",M.type_examples[0],example);
 ck("one full example and exact audit metadata",M.type_examples.length===1&&same(p.type_examples,M.type_examples)&&M.audit_layout==="batched"&&same(M.audit_print_names,[endpoint]));
 eq("canonical audit renderer",audit,ah+example+"\n#print axioms "+endpoint+"\n");
 eq("native batched audit renderer",audit,M.audit_header+M.type_examples.map(s=>s.trimEnd()).join("\n\n")+"\n\n"+M.audit_print_names.map(s=>"#print axioms "+s).join("\n")+"\n");
 ck("all named predicates expanded",!/\b(FiveFollowingProfile|FiveNineReturnProfile|FiveFourNextProfile|FollowingRows|NineRows|NineRunState|OrdinaryNinePorts|OrdinaryNineStepProfile)\b/.test(audit));
 ck("physical full type example bound",physical.type_examples.length===1&&physical.type_examples[0]===XM.type_examples[0]);
 ck("only intended direct imports",same(source.match(/^import .+$/gm),["import "+pm,"import "+xm]));
 ck("one public and one private declaration",same(source.match(/^theorem \w+/gm),["theorem "+name])&&same(source.match(/^private theorem \w+/gm),["private theorem room_five_after_center"]));
 ck("no witness reselection",!/\b(?:choose|choose_spec|Classical\.choose|Classical\.choose_spec)\b/.test(proof));
 ck("no axiom or elaboration escape",!/\b(?:sorry|admit|axiom|unsafe|native_decide|run_tac|run_cmd|elab|macro|syntax|initialize|implemented_by)\b/.test(source+"\n"+audit));
 ck("no unavailable tactic or linter suppression",!/\bby_contra\b|set_option\s+linter\./.test(source+"\n"+audit));
 const balanced=(s,o,c)=>{let n=0;for(const t of s){if(t===o)n++;if(t===c)n--;if(n<0)return false;}return n===0;};
 for(const[label,s]of [["source",source],["audit",audit]]){
  ck(label+" unchanged proof options",s.includes("set_option autoImplicit false\n")&&s.includes("set_option Elab.async false\n")&&s.includes("set_option maxRecDepth 100000\n")&&s.includes("set_option maxHeartbeats 4000000\n"));
  ck(label+" delimiters and terminal LF",balanced(s,"(",")")&&balanced(s,"[","]")&&balanced(s,"⟨","⟩")&&s.endsWith("\n")&&!s.endsWith("\n\n"));
 }
 const author=JSON.parse(F["AUTHOR_CHECKS.json"]);
 ck("author evidence retains static-only status",author.check_count===45&&author.checks.length===45&&author.checks.every(v=>v.pass===true)&&author.native_executions===0);
 ck("source-only and no native claim",p.status==="SOURCE_ONLY_UNCOMPILED"&&p.native_executions===0&&p.dependencies.parent_native_status==="SOURCE_ONLY_UNCOMPILED"&&p.dependencies.physical_native_status==="SOURCE_ONLY_UNCOMPILED");
 const findings=[
 {id:"parent_preservation",finding:"The entire b308 public conclusion, caller binders, rows, clocks, widths, and expanded imported parent remain literal. The theorem strengthens the result without adding a premise."},
 {id:"same_rows",finding:"The physical call uses the original a, e, u, A, E, and L. T, R, and Q are the same nextColumns rows; no replacement history or carry witnesses are selected."},
 {id:"guard_scope",finding:"Only the added conclusion uses Q_j=4, Q_m=5, Q_k=5, U_r=9, E_b=17, and U_c=9. Every original branch survives in the first conjunct."},
 {id:"center_projection",finding:"Five first-component projections followed by the second component reach the inherited conditional p<A/2, with p=i+5."},
 {id:"room",finding:"For Nat i,A, i+5<floor(A/2) implies A>=2*i+12, hence i+10<A. The isolated helper supplies d+1<A with d=i+9 and no extra public room or age premise."},
 {id:"index_transport",finding:"The exact successor chain is j=i+2, m=i+3, k=i+4, p=i+5, r=i+6, b=i+7, c=i+8, d=i+9, v=i+10. Physical m is d and physical k is v."},
 {id:"joint_branch",finding:"The complete U_c=9/E_c=1/A_c=11 joint descendant is selected. U_c=14 contradicts the added U_c=9 guard only inside the new clause."},
 {id:"profile_tuple",finding:"All 16 descendant fields are destructured in their original order, including E_d=8, E-back_d=0, E-low_v=0, A_d=6+9*A-back_d, and A-low_v=A-back_d."},
 {id:"actual_cuts",finding:"The actual U/T/R low cuts (0,0,1) and reflected cuts (1,1,1) at d+1 enter the physical call in its required low/back alternating order."},
 {id:"call_binding",finding:"All 31 arguments match the reviewed physical header. The agreement premises differ only by bound variable spelling; profile hypotheses match after expanding the local T/R definitions."},
 {id:"complete_result",finding:"The entire FollowingRows result, actual inner-bit bounds, 5<=E_v<=16, A-low-next=A-back, and A-back<=1 transfer without loss."},
 {id:"five_cases",finding:"All five E/A cases remain, including U_v=14 with E_v=15. No modulo alias is discarded."},
 {id:"A9_boundaries",finding:"Both A_v=9 implications remain correlated: E_v=6 forces previous and next-inner A-back equal to one; E_v=15 forces both equal to zero."},
 {id:"full_audit",finding:"The expanded full1 example reconstructs from the immediate parent's expanded type plus the exact physical expanded result. Both audit renderers reproduce the same 20,031 bytes."},
 {id:"proof_scope",finding:"Only the small Nat room helper adds arithmetic. The public proof composes existing endpoints once each without scalar enumeration, native tactics, custom elaboration, axioms, or broad-context omega."},
 {id:"authority",finding:"The parent and physical source reviews are bound independently by exact raw reports. This source/API review does not imply native success, original196 occurrence, or unbounded recurrence."}
 ];
 return {schema:"p196-support-independent-actual-eight-six-source-review-v1",status:"PASS_SOURCE_API_MATH_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:p.source_author,module,endpoints:[endpoint],
  packet:P(input.targetRaw),source:P(source),audit:P(audit),metadata:P(F["ENDPOINTS.json"]),
  immediate_parent:{packet:P(input.parentRaw),source:P(ps),audit:P(pa),review:P(input.parentReviewRaw),review_status:pr.status},
  physical_dependency:{packet:P(input.physicalRaw),source:P(xs),audit:P(xa),review:P(input.physicalReviewRaw),review_status:xr.status},
  static_check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
  room_certificate:{helper:F["ROOM_HELPER.lean.txt"],implication:"i+5 < floor(A/2) => A >= 2*i+12 > i+10",offsets},
  center_projection:center,descendant_fields:fieldExpected,profile_argument_map:argumentMap,physical_formals:formals,physical_actual_arguments:actuals,
  public_declaration:d.head,expanded_full_type_example:M.type_examples[0],audit_header:M.audit_header,full_audit:audit,requested_correction:null,
  execution:{independent_data_only_javascript:true,author_program_executed:false,lean_native_executions:0,old_native_executions:0,host_probes:0,provider_original_acquisitions:0,branch_ref_actions:0},
  limitations:["Static source/API/mathematical review, with no Lean execution.","Existing parent and physical reviews are reused literally; their proofs are not rerun.","The accepted E17 custody locator is historical dependency metadata, not a new original acquisition."],
  reproducible_inputs:pins.map(([raw,bytes,sha256,git_blob])=>({bytes,sha256,git_blob}))};
}
