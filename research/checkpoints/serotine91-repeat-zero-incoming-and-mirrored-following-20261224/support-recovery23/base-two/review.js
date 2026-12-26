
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


function reviewBaseTwo(input,H) {
 const cache=new Map(),P=s=>{if(cache.has(s))return cache.get(s);const b=H.utf8(s),p={bytes:b.length,sha256:H.sha256(b),git_blob:H.gitBlob(b)};cache.set(s,p);return p};
 const checks=[],ck=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error("CHECK FAILED: "+name)};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), pinEq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const norm=s=>s.replace(/\s+/g," ").trim();
 function clean(s){let o="",i=0,depth=0,str=false;while(i<s.length){if(depth){if(s.slice(i,i+2)==="/-"){depth++;i+=2}else if(s.slice(i,i+2)==="-/"){depth--;i+=2}else i++;continue}if(str){if(s[i]==="\\"){i+=2;continue}if(s[i]==='"')str=false;o+=" ";i++;continue}if(s.slice(i,i+2)==="/-"){depth=1;i+=2;continue}if(s.slice(i,i+2)==="--"){while(i<s.length&&s[i]!=="\n")i++;continue}if(s[i]==='"'){str=true;i++;continue}o+=s[i++]}return o}
 function balanced(s){s=clean(s);const st=[],op="([{⟨",cl=")]}⟩";for(const c of s){if(op.includes(c))st.push(c);else if(cl.includes(c)&&st.pop()!==op[cl.indexOf(c)])return false}return st.length===0}
 function top(s,needle){let d=0;for(let i=0;i<=s.length-needle.length;i++){const c=s[i];if("([{⟨".includes(c))d++;if(")]}⟩".includes(c))d--;if(d===0&&s.slice(i,i+needle.length)===needle)return i}return -1}
 function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")"&&--d===0){end=i;break}}if(end!==s.length-1)break;s=s.slice(1,-1).trim()}return s}
 function split(s,t){s=strip(s);const out=[];let p;while((p=top(s,t))>=0){out.push(strip(s.slice(0,p)));s=s.slice(p+t.length)}out.push(strip(s));return out}
 function noLets(s){s=s.trim();while(s.startsWith("let ")){const i=s.indexOf("\n");if(i<0)throw Error("bad let");s=s.slice(i+1).trim()}return s}
 function binders(s){let i=0,n=[];while(i<s.length){if(s[i]!=="("){i++;continue}let d=1,j=i+1;for(;j<s.length&&d;j++){if(s[j]==="(")d++;else if(s[j]===")")d--}const b=s.slice(i+1,j-1),c=top(b,":");if(c<0)throw Error("bad binder");n.push(...b.slice(0,c).trim().split(/\s+/));i=j}return n}
 function decl(s,name){const re=new RegExp("^(?:private )?theorem "+name+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing theorem "+name);const begin=m.index;const tail=s.slice(begin),next=/\n(?=(?:private )?(?:theorem|def) |#print axioms |end )/.exec(tail);return(next?tail.slice(0,next.index):tail).trimEnd()+"\n"}

 const expected={packet:{bytes:101517,sha256:"70a0150b7b5ea95cd6cc4e9d42c4093d98005a04da136afc429b07f56672a069",git_blob:"88db57160b4392e86b747bcf7e9e34f83eb41a39"},
 source:{bytes:12135,sha256:"058f6d02f55721cf2f50e2007158b3962fd30f992a516b19d1fe757f3f9163dd",git_blob:"15624a763d4712be9125217d6473bd9a6b42c503"},
 audit:{bytes:3316,sha256:"7233b2fcd29f4408552a7c522e8758e12e2a8c37a47dd63c144e44cda4531ef5",git_blob:"0380ddaf5feed65fde76487204d885cf5651d4f3"},
 incoming_review:"cba52411c569cc48b33215e465921e21d552dbdb",return_review:"57c0cfc840c7afbcbc836e348ad1925872e69e21",point_review:"42d2dab1ef2fe2aee806be277840cd3c8e25c431"};
 ck("complete pinned source packet",pinEq(P(input.packet_raw),expected.packet));
 const K=JSON.parse(input.packet_raw),F={},filePins={};
 ck("complete13-file corpus",Object.keys(K.files).length===13);
 for(const[path,v]of Object.entries(K.files)){F[path]=v.content;filePins[path]=P(v.content);ck("file integrity "+path,pinEq(filePins[path],v))}
 const IR=JSON.parse(input.incoming_review_raw),RR=JSON.parse(input.return_review_raw),PR=JSON.parse(input.point_review_raw);
 ck("exact bounded incoming140+20 review",P(input.incoming_review_raw).git_blob===expected.incoming_review&&IR.check_count===140&&IR.findings_count===20);
 ck("exact guarded-return86+14 review",P(input.return_review_raw).git_blob===expected.return_review&&RR.check_count===86&&RR.finding_count===14);
 ck("exact current point128+20 review",P(input.point_review_raw).git_blob===expected.point_review&&PR.check_count===128&&PR.finding_count===20);
 const module=K.module,name="physical_base_two_incoming_rows",source=F["ElevenFiveFourMirroredBaseTwoIncoming.lean.txt"],audit=F["ImportedAudit.lean.txt"],incoming=F["context/BOUNDED_BASE_INCOMING.lean.txt"],ret=F["context/BOUNDED_BASE_RETURN.lean.txt"],pointSource=F["context/EIGHT_ONE_INCOMING.lean.txt"],copies=JSON.parse(F["COPIED_HELPERS.json"]);
 ck("module and exact current source/audit identities",module==="P196.Direct196Nongrowth.ElevenFiveFourMirroredBaseTwoIncoming"&&pinEq(P(source),expected.source)&&pinEq(P(source),K.source)&&pinEq(P(audit),expected.audit)&&pinEq(P(audit),K.audit));
 ck("incoming context exact reviewed bytes",pinEq(P(incoming),IR.source));
 ck("guarded-return context exact reviewed bytes",pinEq(P(ret),RR.source));
 ck("point context exact reviewed bytes",pinEq(P(pointSource),PR.source));
 const pdecl=F["public/"+name+".lean.txt"],proof=F["proofs/"+name+".lean.txt"];
 ck("whole public declaration and proof embedded",pdecl.endsWith(" := by\n")&&source.includes(pdecl+proof));
 const type=pdecl.slice(0,-" := by\n".length),argStart=type.indexOf("\n")+1,colon=top(type.slice(argStart),":\n"),args=type.slice(argStart,argStart+colon).trimEnd(),goal=type.slice(argStart+colon+2);
 const names=binders(args);
 ck("complete31-argument current interface",names.length===31&&names.join(" ")==="a e u A E L k ha he hu hEA hLE hag heg hae heu hRoom hAPrevious hALow hEPrevious hELow hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9");
 const oldDecl=decl(incoming,"physical_bounded_base_incoming_rows"),oldType=oldDecl.slice(0,oldDecl.indexOf(" := by\n")),oldHead=oldType.slice(0,oldType.indexOf("\n    let p :="));
 const head=type.slice(0,type.indexOf("\n    let p :="));
 const fixedHead=oldHead.replace("physical_bounded_base_incoming_rows",name).replace("(A E L k base : Nat)","(A E L k : Nat)").replace("(hRoom : k+1<A) (hBase : 4≤base ∧ base≤9)","(hRoom : k+1<A)").replace("(hAPrevious : a k=base+9*carry a (A-k))","(hAPrevious : a k=2+9*carry a (A-k))");
 ck("whole33-to31 header fixed-base specialization exact",head===fixedHead&&!args.includes("hBase")&&!names.includes("base"));
 ck("one-column physical room unchanged",args.includes("(hRoom : k+1<A)")&&!args.includes("k+2"));
 ck("both actual E8/E17 predecessor modes retained",args.includes("(hEPrevious : e k=8+9*carry e (E-k))")&&args.includes("(hELow : carry e (k+1)=carry e (E-k))"));
 ck("actual A2 producer retains matching low",args.includes("(hAPrevious : a k=2+9*carry a (A-k))")&&args.includes("(hALow : carry a (k+1)=carry a (A-k))"));
 ck("current Q9 remains actual and no U9 premise",args.includes("(hQ9 : nextColumns (nextColumns (nextColumns u L) L) L (k+1)=9)")&&!args.includes("u (k+1)=9"));
 const copyNames=["back_equation","growth_identity","shifted_balance","incoming_column_balance","regular_incoming_data","regular_e_bounds","incoming_a_base"];
 ck("exact seven intended helper names",eq(Object.keys(copies),copyNames));
 const copyRecords=[];
 for(const n of copyNames){
  const owner=n==="incoming_a_base"?ret:incoming,old=decl(owner,n),here=decl(source,n);
  ck("literal helper copy "+n,copies[n].trimEnd()+"\n"===old&&here===old);
  copyRecords.push({name:n,owner:n==="incoming_a_base"?"BoundedBaseReturn":"BoundedBaseIncoming",pin:P(copies[n]),normalized_declaration:P(old)});
 }
 ck("regular remainder bounds retain exact quotient identity",copies.regular_e_bounds.includes("have hMod := Nat.mod_add_div (a+alpha) 10")&&copies.regular_e_bounds.includes("rw [← hLow] at hMod")&&copies.regular_e_bounds.includes("base≤e+1 ∧ e≤base+10"));
 const header="import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming\n\n/-! Complete terminal base-two alternatives with SAME current Q9 and one-column room. Both U9 branches and the opposite A9 cuts are retained. -/\nnamespace "+module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const helperBlock=copyNames.slice(0,5).map(n=>copies[n]).join("\n")+"\n"+copies.regular_e_bounds+"\n"+copies.incoming_a_base+"\n";
 const newBegin=source.indexOf("private def BaseTwoECases "),newEnd=source.indexOf("\ntheorem "+name,newBegin),newBlock=source.slice(newBegin,newEnd);
 ck("complete source frame independently reconstructed",source===header+helperBlock+"\n"+newBlock+"\n"+pdecl+proof+"\nend "+module+"\n\n#print axioms "+module+"."+name+"\n");
 ck("literal sole point import and strict options",source.match(/^import /gm).length===1&&source.startsWith("import P196.Direct196Nongrowth.ElevenFiveFourMirroredEightOneIncoming\n")&&source.includes("set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n"));
 ck("one public theorem and one public output definition",source.match(/^theorem /gm).length===1&&source.match(/^def /gm).length===1&&source.match(/^private def /gm).length===1);
 ck("source and audit delimiters balanced",balanced(source)&&balanced(audit));
 ck("protected source guard",!/\b(sorry|admit|axiom|unsafe|opaque|native_decide|elab|macro|syntax|run_tac|implemented_by)\b|#(?:eval|reduce)|linter\.[A-Za-z]/.test(clean(source+"\n"+audit)));
 function definition(n){const start=source.indexOf("def "+n+" "),next=source.slice(start).search(/\n(?:private theorem|private def|def|theorem) /);return source.slice(start,next<0?source.length:start+next).trimEnd()}
 const edef=definition("BaseTwoECases"),adef=definition("BaseTwoIncomingCases"),eCases=edef.slice(edef.indexOf(" :=\n")+4).trim(),aCases=adef.slice(adef.indexOf(" :=\n")+4).trim();
 const eFields=split(eCases,"∨").map(x=>split(x,"∧").map(norm)),aFields=split(aCases,"∨").map(x=>split(x,"∧").map(norm));
 const expectedE=[["u=9","e=1","back=0","low=0"],["u=9","e=10","back=1","low=1"],["u=12","e=4","back=0","low=0"],["u=13","e=5","back=0","low=0"],["u=14","e=6","back=0","low=0"]];
 ck("complete five E/U/carry alternatives",eq(eFields,expectedE));
 const expectedA=[
 ["u=9","e=1","eb=0","el=0","a=9","back=0","low=1","alpha=1","inner=0"],
 ["u=9","e=10","eb=1","el=1","a=8+9*back","low=back"],
 ["u=12","e=4","eb=0","el=0","a=2+9*back","low=back"],
 ["u=13","e=5","eb=0","el=0","a=3+9*back","low=back"],
 ["u=14","e=6","eb=0","el=0","a=4+9*back","low=back"]];
 for(let i=0;i<5;i++)ck("complete correlated incoming family "+(i+1),eq(aFields[i],expectedA[i]));
 const pointBody=PR.exact_predicate.slice(PR.exact_predicate.indexOf(" :=\n")+4).trim();
 ck("point expansion exact fresh reviewed four-row definition",F["POINT_AUDIT.txt"]===pointBody);
 const substitution={a:"(a p)",e:"(e p)",u:"(u p)",eb:"(carry e (E-p))",el:"(carry e (p+1))",alpha:"alpha",inner:"delta",back:"beta",low:"low"};
 const fullCases=aCases.replace(/\b(a|e|u|eb|el|alpha|inner|back|low)\b/g,x=>substitution[x]);
 const predicateApplication="BaseTwoIncomingCases (a p) (e p) (u p) (carry e (E-p))\n      (carry e (p+1)) alpha delta beta low";
 ck("exact actual-carry predicate application",goal.includes(predicateApplication));
 const fullGoal=goal.replace("MirroredInletFourRows u L p","("+pointBody+")").replace(predicateApplication,"("+fullCases+")");
 const auditHeader="import "+module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenFiveFourMirroredNext\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 const auditExample=head.replace("theorem "+name,"example")+"\n"+fullGoal+" := by\n  simpa only [MirroredInletFourRows, "+module+".BaseTwoIncomingCases] using\n    ("+module+"."+name+" "+names.join(" ")+")\n";
 const auditRebuilt=auditHeader+auditExample+"\n#print axioms "+module+"."+name+"\n";
 ck("entire full1 expanded audit independently reconstructed",auditRebuilt===audit);
 ck("only exact two public definitions are unfolded in audit",audit.includes("simpa only [MirroredInletFourRows, "+module+".BaseTwoIncomingCases] using")&&!audit.includes("BaseTwoECases"));
 ck("all31 actual caller arguments retained in audit",audit.includes("("+module+"."+name+" "+names.join(" ")+")"));
 ck("two exact SAME regular incoming applications",proof.includes("regular_incoming_data a e A E k 2 ha hEA hag hae\n    hRoom hAPrevious hALow")&&proof.includes("regular_incoming_data e u E L k 8 he hLE heg heu\n    hpE hEPrevious hELow"));
 const pointCall="u L p hu hpL hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hQ9";
 ck("exact15-argument actual point call",pointCall.split(" ").length===15&&proof.includes("ElevenFiveFourMirroredEightOneIncoming.actual_reflected_mirrored_nine_rows\n    "+pointCall)&&PR.public_argument_names[0].length===15);
 ck("whole four-row point retained and projected",proof.includes("have hUCover : u p=9 ∨ u p=12 ∨ u p=13 ∨ u p=14")&&proof.includes("exact ⟨hRows,hAlpha,hDelta,hBeta,hEAlpha,hEDelta,hELower,hEUpper,"));
 ck("positive-room transport uses only current physical widths",proof.includes("have hpE : p<E := by dsimp [p]; omega")&&proof.includes("have hpL : p<L := by omega"));
 ck("derived A-range specializes base2 without old base-range premise",proof.includes("(carry a (A-p)) (carry a (p+1)) (e p) 2\n    hAlpha hBeta hANext hABalance")&&proof.includes("have hLower := hRange.1\n    omega")&&proof.includes("have hEUpper : e p≤12 := hRange.2")&&!proof.includes("physical_bounded_base_incoming_rows"));
 const eLemma=decl(source,"base_two_e_cases"),boundary=decl(source,"base_two_one_boundary"),complete=decl(source,"base_two_complete_cases");
 ck("five-case helper unfolds its exact predicate",eLemma.includes("unfold BaseTwoECases\n")&&eLemma.includes("(hLower : 1≤e) (hUpper : e≤12)")&&eLemma.includes("(hBalance : e+back+8=u+10*low)"));
 ck("E partition is small then nine then ten-to-twelve",eLemma.includes("by_cases hSmall : e≤8")&&eLemma.includes("by_cases hNine : e=9")&&(eLemma.match(/rcases hCover with h9 \| h12 \| h13 \| h14/g)||[]).length===3);
 ck("both E quotient recurrences retained",eLemma.includes("(hBack : back=(e+inner)/10) (hLow : low=(e+alpha)/10)"));
 ck("exceptional A boundary retains all actual bits",boundary.includes("(hBalance : a+back+2=1+10*low)")&&boundary.includes("a=9 ∧ back=0 ∧ low=1 ∧ alpha=1 ∧ inner=0")&&boundary.includes("by_cases hSmall : a≤8")&&boundary.includes("by_cases hNine : a=9"));
 ck("complete classifier calls exact one-boundary once",complete.includes("unfold BaseTwoIncomingCases")&&(complete.match(/base_two_one_boundary a alpha inner back low/g)||[]).length===1);
 for(const c of[8,2,3,4])ck("exact existing regular A offset "+c,complete.includes("incoming_a_base a alpha inner back low "+c+"\n")&&complete.includes("have hBal : a+back="+c+"+10*low := by omega"));
 ck("physical E-case call uses actual previous and inner carry bounds",proof.includes("hELower hEUpper hEAlpha hEDelta hEBack hENext hEBalance hUCover"));
 ck("physical A-case call uses actual coefficient quotient and balance",proof.includes("hA hAlpha hDelta hABack hANext hABalance hECases"));
 const fields=split(noLets(goal),"∧"),expectedFields=["MirroredInletFourRows u L p","alpha≤1","delta≤1","beta≤1","carry e (E-k)≤1","carry e (E-(p+1))≤1","1≤e p","e p≤12","a p+beta+2=e p+10*low","e p+carry e (E-p)+8=u p+10*carry e (p+1)"];
 ck("complete actual bounds and both balances returned",fields.length===11&&eq(fields.slice(0,10).map(norm),expectedFields.map(norm))&&norm(fields[10])===norm(predicateApplication));
 ck("complete eleven-component public conclusion returned",proof.trimEnd().endsWith("exact ⟨hRows,hAlpha,hDelta,hBeta,hEAlpha,hEDelta,hELower,hEUpper,\n    hABalance,hEBalance,hACases⟩"));
 ck("no new U9 or future Q9 guarantee",aFields.some(f=>f.includes("u=12"))&&aFields.some(f=>f.includes("u=13"))&&aFields.some(f=>f.includes("u=14"))&&!goal.includes("∀")&&!goal.includes("selected"));
 const findings=[
 "The full31-argument interface is the exact bounded-base incoming interface with base fixed to2 and the obsolete4..9 range premise removed. The new proof uses physical helpers rather than applying the old theorem outside its domain.",
 "The SAME A/E/U rows, both actual growing agreements and clocks, three nongrowth clocks, six actual low010/back101 ports, current Q9 and one-column room remain explicit.",
 "Both preceding E8/back0 and E17/back1 are retained through e_k=8+9*Eback_k with the matched forward low. No predecessor alias is discarded.",
 "The exact imported fifteen-argument point provides the complete four U9/12/13/14 rows and all their next carries; it does not force current U9.",
 "Seven existing private carry and growth declarations are byte-identical to the independently reviewed bounded incoming/return contexts.",
 "The subtraction-free A balance is a_p+Aback_p+2=E_p+10*Alow_next, with actual quotient equations and bit bounds.",
 "The exact existing remainder identity gives2<=E_p+1 and E_p<=12, hence1<=E_p<=12 internally.",
 "The E-to-U balance is E_p+Eback_p+8=U_p+10*Elow_next. Actual previous and inner E carry bits remain parameters of its genuine quotient recurrences.",
 "For E<=8 both E quotients are0, and the retained U cover selects E1/4/5/6. E9 gives only7/8/17/18, incompatible with that cover.",
 "For10<=E<=12 both quotients are1; the same cover retains only E10/U9. No E13/14/15 alias survives the actual upper12.",
 "The exceptional E1 A-balance forces A9, reflected back0, next-low1, previous back1 and inner back0. Its complete opposite-cut frame is retained.",
 "The other four E branches reuse the exact incoming_a_base helper at offsets8,2,3,4, each preserving next-low=current-back and both admissible base aliases.",
 "The E-case and A-case classifiers explicitly unfold their own predicates before the finite branches; no custom elaborator, native decision procedure or admitted axiom is introduced.",
 "All current actual bounds and both growing balances remain in the public result before the five-family disjunction.",
 "The full imported audit retains every one of the31 inputs and expands both the complete four-row point and the entire five-family incoming predicate.",
 "The public result is a necessary local classification only. U12/U13/U14 remain, so no next U9/Q9, automatic descent or recurrence is asserted.",
 "All scalar reasoning is written in small Nat lemmas. Source inspection does not claim successful Lean elaboration, warning freedom, resource improvement or object acceptance.",
 "The independent verifier checks exact supplied bytes, declarations, API maps and symbolic case structure with zero carry enumeration, native execution, host probes or provider-original acquisition."
 ];
 return{schema:"p196-support-base-two-incoming-independent-review-v1",status:"PASS_INDEPENDENT_FULL1_SOURCE_API_NATIVE_PENDING",reviewer:"/root/support_witness_lean",source_author:"/root",
 packet:expected.packet,module,endpoints:[module+"."+name],source:expected.source,audit:expected.audit,
 contexts:{incoming:{packet:IR.target_packet,source:P(incoming),review:P(input.incoming_review_raw),checks:140,findings:20},guarded_return:{packet:RR.packet,source:P(ret),review:P(input.return_review_raw),checks:86,findings:14},point:{packet:PR.packet,source:P(pointSource),review:P(input.point_review_raw),checks:128,findings:20}},
 public_full_type:type,public_arguments:args,public_argument_names:names,public_proof:proof,full_expanded_audit:audit,full_expanded_type_example:auditExample,
 exact_header_specialization:{original:oldHead,current:head},actual_point_application:pointCall,copied_helpers:copyRecords,new_private_statements:[eLemma.slice(0,eLemma.indexOf(" := by\n")),boundary.slice(0,boundary.indexOf(" := by\n")),complete.slice(0,complete.indexOf(" := by\n"))],new_private_proofs:[eLemma,boundary,complete],
 e_case_definition:edef,incoming_definition:adef,e_cases:eFields,incoming_cases:aFields,retained_fields:fields,file_pins:filePins,
 check_count:checks.length,checks,all_checks_pass:true,finding_count:findings.length,findings,source_corrections_requested:[],
 execution:{independent_javascript_executed:true,author_programs_executed:false,host_probes:0,lean_invocations:0,checker_invocations:0,old_native_invocations:0,new_native_invocations:0,provider_original_acquisitions:0,carry_assignment_searches:0,ref_mutations:0},
 limitations:["Source/API approval is not native compilation or canonical object acceptance.","Both predecessor E modes and all non-U9 outcomes remain necessary local alternatives.","No selected-exit occurrence, unbounded descent, recurrence or actual196 orbit is inferred."]};
}
