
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


function buildEightSixParent(input){
  const checks=[],check=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name);};
  const pin=content=>({content,bytes:utf8(content).length,sha256:sha256(utf8(content)),git_blob:gitBlob(utf8(content))});
  function split(text,marker){const start=text.indexOf(marker);if(start<0)throw Error("Missing "+marker);const begin=start+marker.length;let depth=0,colon=-1;for(let i=begin;i<text.length;i++){if("([{".includes(text[i]))depth++;else if(")]}".includes(text[i]))depth--;if(depth<0)throw Error("Delimiter prefix");if(depth===0&&text[i]===":"&&text[i+1]!=="="&&colon<0)colon=i;if(depth===0&&colon>=0&&text.startsWith(":= by",i))return{binders:text.slice(begin,colon),result:text.slice(colon+1,i).trim()};}throw Error("Missing proof boundary");}
  const parentModule="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroSeventeenNineFollowing";
  const parentName="same_rows_five_four_five_repeat_zero_seventeen_nine_following";
  const physicalModule="P196.Direct196Nongrowth.ElevenFiveFourEightSixIncoming";
  const physicalName="physical_eight_six_incoming_following";
  const moduleName=parentModule+"EightSix",name=parentName+"_eight_six",endpoint=moduleName+"."+name;
  const p=split(input.parent_source,"theorem "+parentName),pa=split(input.parent_example,"example");
  const actual=split(input.physical_source,"theorem "+physicalName),full=split(input.physical_example,"example");
  const shift=s=>s.replace(/^let k := m\+1\s*/,"").replace(/\bk\b/g,"v").replace(/\bm\b/g,"d");
  const condition="    let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 →\n    let p := k+1\n    let r := p+1\n    u r=9 →\n    let b := r+1\n    e b=17 →\n    let c := b+1\n    u c=9 →\n    let d := c+1\n    let v := d+1\n";
  const added=condition+shift(actual.result).replace(/\bFollowingRows\b/g,"ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows");
  const addedFull=condition+shift(full.result);
  const begin=input.parent_source.indexOf("open DecimalDigits "),end=input.parent_source.indexOf("theorem "+parentName);
  check("Original open and option region is complete",begin>=0&&end>begin);
  const opens=input.parent_source.slice(begin,end);
  check("Original open and option region has no helper",!opens.includes("theorem "));
  const helper="private theorem room_five_after_center (i A : Nat)\n    (h : i+5<A/2) : i+10<A := by\n  omega\n\n";
  const source="import "+parentModule+"\nimport "+physicalModule+"\n\n/-! Preserve the complete SAME E17-descendant parent and attach the A6 continuation.\nThe existing center bound supplies every new room condition internally. -/\nnamespace "+moduleName+"\n"+opens+helper+"theorem "+name+p.binders+":\n    (\n"+p.result+"\n    ) ∧\n    (\n"+added+"\n    ) := by\n"+input.proof+"\nend "+moduleName+"\n\n#print axioms "+endpoint+"\n";
  const args="a e u A E L i ha he hu hAE hEL hag heg hae heu\n    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
  const example="example"+pa.binders+":\n    (\n"+pa.result+"\n    ) ∧\n    (\n"+addedFull+"\n    ) := by\n  exact "+endpoint+" "+args+"\n";
  const auditHeader=input.parent_audit_header.replace(parentModule,moduleName),audit=auditHeader+example+"\n#print axioms "+endpoint+"\n";
  const result=split(source,"theorem "+name),auditResult=split(example,"example");
  for(const [key,expected]of [
    ["parent_source","e0f7a47e7bf5ae794c56ee7d6d8bd16236367e2b2eb609e84f9c15a3aebf3b92"],
    ["parent_audit","8c01e5409fe020e72fef1bcafb1383b5ea09a2a2384f9b41d039876d71c57daf"],
    ["physical_source","5dafe36ab745a33e236b48a2279ae9a85263322876e3e77dcb40fb5dbae11b54"],
    ["physical_audit","2b8c6b29108b52ff03ec2ebdcee9a1a3c4c5f16fa11063125fe5f45f2ed029a7"]])
    check("Exact immutable "+key,sha256(utf8(input[key]))===expected);
  check("All original public binders retained",result.binders===p.binders);
  check("All original full audit binders retained",auditResult.binders===pa.binders);
  check("Entire original conclusion retained",result.result.startsWith("(\n"+p.result+"\n    ) ∧"));
  check("Entire expanded original conclusion retained",auditResult.result.startsWith("(\n"+pa.result+"\n    ) ∧"));
  check("Complete physical result retained with qualified accepted predicate",added.endsWith(shift(actual.result).replace(/\bFollowingRows\b/g,"ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows")));
  check("Complete expanded physical result retained",addedFull.endsWith(shift(full.result)));
  check("No added public room or selected-branch premise",!result.binders.includes("hRoom")&&!result.binders.includes("hUCNine")&&!result.binders.includes("hESeventeen"));
  check("All original conditional guards plus actual next branch retained",added.startsWith(condition)&&condition.includes("Q j=4 → Q m=5 → Q k=5 →")&&condition.includes("u r=9 →")&&condition.includes("e b=17 →")&&condition.includes("u c=9 →"));
  check("Correct extra first-component projection",input.proof.includes("hParent.1.1.1.1.1.2 hQFour hQFive hQRepeat"));
  check("Original center is used at p",input.proof.includes("change p<A/2 at hCenter"));
  check("Exactly isolated arithmetic room helper",helper.includes("(h : i+5<A/2) : i+10<A")&&(source.match(/\bomega\b/g)||[]).length===1&&!input.proof.includes("omega"));
  check("Room shifts normalized only by exact successor definitions",input.proof.includes("simpa only [p,k,m,j,Nat.add_assoc] using hCenter")&&input.proof.includes("simpa only [d,c,b,r,p,k,m,j,Nat.add_assoc] using"));
  check("Same original following branch projection",input.proof.includes("hParent.2 hQFour hQFive hQRepeat hURNine hESeventeen"));
  check("Parent is retained before proof-context clearing",input.proof.indexOf("refine ⟨hParent,?_⟩")<input.proof.indexOf("clear hParent"));
  check("All16 actual E1/A11 descendant fields are destructured",input.proof.includes("⟨_hUD,_hTD,_hRD,_hQD,hUBV,hTBV,hRBV,\n      hULV,hTLV,hRLV,hE,hEBackD,hELowV,hA,hALowV,_hABound⟩ := hD"));
  check("Actual physical endpoint is called exactly once",input.proof.split("ElevenFiveFourEightSixIncoming."+physicalName).length===2);
  check("Same A E U rows and exact index passed",input.proof.includes("a e u A E L d ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hRoom"));
  check("All eleven actual incoming profile fields passed in order",input.proof.includes("hE hEBackD hELowV hA hALowV hULV hUBV hTLV hTBV hRLV hRBV"));
  check("Only contradictory U14 branch is discarded",input.proof.includes("False.elim ((by decide : (9:Nat)≠14) (hUCNine.symm.trans hC))"));
  check("No witness reselection",!/(Classical.choose|Nat.find|choose |obtain .*∃)/.test(input.proof));
  check("All five E cases remain",["e v=10","e v=6","e v=15","u v=17 ∧ e v=9","u v=18 ∧ e v=9"].every(x=>added.includes(x)));
  check("Both A9 boundary implications remain",added.includes("a v=9 → carry a (A-d)=1 ∧ carry a (A-(v+1))=1")&&added.includes("a v=9 → carry a (A-d)=0 ∧ carry a (A-(v+1))=0"));
  check("Correct five-to-ten index arithmetic",(()=>{for(let i=0;i<20;i++){let j=i+2,m=j+1,k=m+1,p=k+1,r=p+1,b=r+1,c=b+1,d=c+1;if(p!==i+5||d+1!==i+10)return false;}return true;})());
  check("Two direct imports",(source.match(/^import /gm)||[]).length===2);
  check("One public endpoint",(source.match(/^theorem /gm)||[]).length===1);
  check("One explicit full imported example",(audit.match(/^example\b/gm)||[]).length===1);
  check("Audit expands all profile abbreviations",!/(FiveFollowingProfile|FiveNineReturnProfile|FiveFourNextProfile|NineRows|FollowingRows)/.test(example));
  check("No holes custom axioms or escapes",!/(\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac)\b|#eval)/.test(source));
  check("No unavailable tactics",!/\b(by_contra|norm_num|interval_cases|aesop)\b/.test(source));
  for(const [label,body]of [["source",source],["audit",audit]]){
    for(const [a,b]of [["(",")"],["[","]"],["⟨","⟩"]]){let depth=0;for(const c of body){if(c===a)depth++;if(c===b)depth--;if(depth<0)throw Error(label+" negative delimiter");}check(label+" balanced "+a+b,depth===0);}
    check(label+" fixed heartbeat",body.includes("set_option maxHeartbeats 4000000")&&!body.includes("maxHeartbeats 0"));
    check(label+" one final newline",body.endsWith("\n")&&!body.endsWith("\n\n"));
  }
  return {module:moduleName,endpoints:[endpoint],source:pin(source),audit:pin(audit),audit_header:auditHeader,type_examples:[example],
    endpoint_data:{module:moduleName,endpoints:[endpoint],audit_header:auditHeader,type_examples:[example],audit_layout:"batched",audit_print_names:[endpoint]},
    added_result:added,added_full_result:addedFull,proof:input.proof,helper,
    author_report:{status:"PASS_STATIC_SOURCE_ONLY_NOT_LEAN",check_count:checks.length,checks,native_executions:0}};
}
