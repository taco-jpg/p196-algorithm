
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

function buildOffsetSevenParent(input) {
  const checks=[],check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,passed:true});};
  const pin=content=>({content,bytes:utf8(content).length,sha256:sha256(utf8(content)),git_blob:gitBlob(utf8(content))});
  function split(text,marker){
    const start=text.indexOf(marker);if(start<0)throw Error("Missing "+marker);
    const begin=start+marker.length;let d=0,c=-1;
    for(let i=begin;i<text.length;i++){
      if("([{".includes(text[i]))d++;else if(")]}".includes(text[i]))d--;
      if(d<0)throw Error("Delimiter prefix");
      if(d===0&&text[i]===":"&&text[i+1]!=="="&&c<0)c=i;
      if(d===0&&c>=0&&text.startsWith(":= by",i))return {binders:text.slice(begin,c),result:text.slice(c+1,i).trim()};
    }throw Error("Missing proof boundary");
  }
  const pm="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered";
  const gm="P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming";
  const moduleName="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven";
  const name="same_rows_five_four_five_repeat_zero_ten_seven",endpoint=moduleName+"."+name;
  const p=split(input.parent_source,"theorem same_rows_five_four_five_repeat_zero_filtered");
  const pa=split(input.parent_example,"example");
  const core=split(input.physical_source,"theorem physical_ten_seven_incoming");
  const coreFull=split(input.physical_example,"example");
  const narrow=split(input.accepted_small_source,"theorem actual_reflected_one_zero_following");
  const stripCore=s=>s.replace(/^let k := m\+1\s*/,"").replace(/\bk\b/g,"b").replace(/\bm\b/g,"r");
  const stripNarrow=s=>s.replace(/^let T := nextColumns u L\s*let R := nextColumns T L\s*let Q := nextColumns R L\s*/,"").replace(/\bi\b/g,"b");
  const condition="    let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 →\n    let p := k+1\n    let r := p+1\n    u r=9 →\n    let b := r+1\n    let T := nextColumns u L\n    let R := nextColumns T L\n    let Q := nextColumns R L\n";
  const added=condition+"    (\n"+stripNarrow(narrow.result)+"\n    ) ∧\n    (\n"+stripCore(core.result)+"\n    )";
  const addedFull=condition+"    (\n"+stripNarrow(narrow.result)+"\n    ) ∧\n    (\n"+stripCore(coreFull.result)+"\n    )";
  const start=input.following_source.indexOf("  change u p=9"),end=input.following_source.indexOf(" at hRepeated\n",start)+" at hRepeated\n".length;
  check("Exact original repeated20 projection block",start>=0&&end>start);
  const proof=input.proof.replace("@@REPEATED_CHANGE@@",input.following_source.slice(start,end).trimEnd());
  const hs=input.incoming_source.indexOf("private theorem growth_identity ");
  const he=input.incoming_source.indexOf("\nprivate theorem ",hs+1);
  check("Locate unchanged actual growth helper",hs>=0&&he>hs);
  const growth=input.incoming_source.slice(hs,he).trimEnd()+"\n\n";
  const auditHeader=input.parent_audit_header.replace(pm,moduleName);
  const sourceOpenStart=input.parent_source.indexOf("open DecimalDigits ");
  const sourceOpenEnd=input.parent_source.indexOf("private theorem ",sourceOpenStart);
  check("Exact parent source scope located",sourceOpenStart>=0&&sourceOpenEnd>sourceOpenStart);
  const opens=input.parent_source.slice(sourceOpenStart,sourceOpenEnd);
  check("All four original parent profile scopes retained",["ElevenSixFourteenSwappedRFiveFourFollowing","ElevenSixFourteenSwappedRFiveNineReturn","ElevenSixFourteenSwappedRNineRun","Q1127161716OrdinaryNinePrefix"].every(name=>opens.includes("open P196.Direct196Nongrowth."+name+"\n")));
  const source="import "+pm+"\nimport "+gm+"\n\n/-! Preserve the whole SAME repeated-zero filtered parent and attach its U=9\nsuccessor using the accepted narrow point and both offset-seven A/E alternatives. -/\nnamespace "+moduleName+"\n"+opens+growth+input.extra_helpers+"theorem "+name+p.binders+":\n    (\n"+p.result+"\n    ) ∧\n    (\n"+added+"\n    ) := by\n"+proof+"\nend "+moduleName+"\n\n#print axioms "+endpoint+"\n";
  const args="a e u A E L i ha he hu hAE hEL hag heg hae heu\n    hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
  const example="example"+pa.binders+":\n    (\n"+pa.result+"\n    ) ∧\n    (\n"+addedFull+"\n    ) := by\n  exact "+endpoint+" "+args+"\n";
  const audit=auditHeader+example+"\n#print axioms "+endpoint+"\n",n=split(source,"theorem "+name),na=split(example,"example");
  for(const [key,expected]of [
    ["parent_source","269589193646b97bcf4f3fab4513bcedfb6d61a2f9cdf38a62896b7130822a5f"],
    ["parent_audit","ff56ffd8ebbd2ebbcea693b4f5f8ff278140812f771605a9734512585b1b5765"],
    ["physical_source","fbc74aaf2ea8f4df821ac4f2725f1844302d6cc5e65a949d41eb70e077e111b8"],
    ["physical_audit","64a0706f7eda5ad699b2ed3b7e3d269c3b8d4535fcd54e6c8edb58636d8abb05"],
    ["accepted_small_source","a70374f4cdeb3b224a1569ebf39c87d82b6271201f4790b6537e1235cddb38db"],
    ["incoming_source","40a78086405f3f0d80e7c087516952581d2e48245968023e38bbe524c7efab86"]
  ])check("Exact input "+key,sha256(utf8(input[key]))===expected);
  check("All public parent source binders unchanged",n.binders===p.binders);
  check("All public parent audit binders unchanged",na.binders===pa.binders);
  check("Entire prior source conclusion retained",n.result.startsWith("(\n"+p.result+"\n    ) ∧"));
  check("Entire prior expanded conclusion retained",na.result.startsWith("(\n"+pa.result+"\n    ) ∧"));
  check("No added room premise",!n.binders.includes("hRoom"));
  check("Internal room from actual same center",proof.includes("hParent.1.1.2 hQFour hQFive hQRepeat")&&proof.includes("have hRoom : r+1<A"));
  check("Repeated20 exact deeper parent projection",proof.includes("hParent.1.1.1.1.2 hQFour hQFive hQRepeat"));
  check("Incoming same-parent projection",proof.includes("hParent.1.2 hQFour hQFive hQRepeat"));
  check("Use accepted narrow point directly",proof.includes("ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following"));
  check("Use actual new physical offset7 directly",proof.includes("ElevenFiveFourTenSevenIncoming.physical_ten_seven_incoming"));
  check("Actual U-next bound uses E10/back1 growth",proof.includes("rw [hPrevious,hEAt,hER,hEBackR] at hGrowth")&&proof.includes("have hUpper : u b≤10"));
  check("No circular U9 premise on successor",proof.includes("exact hNarrow.1")&&!n.binders.includes("hNextNine"));
  check("Both physical branches preserved",added.includes("e b=8")&&added.includes("e b=17")&&added.includes("a b=9"));
  check("Retain exact narrow ten fields",added.includes(stripNarrow(narrow.result)));
  check("Retain complete physical full result",addedFull.includes(stripCore(coreFull.result)));
  check("No named profiles hidden in full audit",!/\b(FiveFollowingProfile|NineRows|FollowingRows)\b/.test(example));
  check("No witness reselection",!/(Classical.choose|Nat.find|choose |obtain .*∃)/.test(proof));
  check("Two direct project imports",(source.match(/^import /gm)||[]).length===2);
  check("One public theorem",(source.match(/^theorem /gm)||[]).length===1);
  check("One full imported audit",(audit.match(/^example\b/gm)||[]).length===1);
  check("No proof escapes",!/\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac)\b|#eval/.test(source));
  check("No unavailable tactics",!/\b(by_contra|norm_num|interval_cases|aesop)\b/.test(source));
  check("No unresolved source placeholder",!source.includes("@@"));
  for(const [label,text]of [["source",source],["audit",audit]]){
    for(const [a,b]of [["(",")"],["[","]"],["⟨","⟩"]]){
      let d=0;for(const c of text){if(c===a)d++;if(c===b)d--;if(d<0)throw Error(label+" unmatched delimiters");}
      check(label+" balanced "+a+b,d===0);
    }
    check(label+" fixed heartbeat bound",text.includes("set_option maxHeartbeats 4000000")&&!text.includes("maxHeartbeats 0"));
    check(label+" single final newline",text.endsWith("\n")&&!text.endsWith("\n\n"));
  }
  return {module:moduleName,endpoints:[endpoint],source:pin(source),audit:pin(audit),audit_header:auditHeader,type_examples:[example],endpoint_data:{module:moduleName,endpoints:[endpoint],audit_header:auditHeader,type_examples:[example],audit_layout:"batched",audit_print_names:[endpoint]},proof,added_result:added,added_full_result:addedFull,author_report:{status:"PASS_STATIC_ONLY_NOT_LEAN",check_count:checks.length,checks,native_executions:0}};
}
if(typeof module!=="undefined")module.exports={buildOffsetSevenParent};
