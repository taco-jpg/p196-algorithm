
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

function buildRepeatZeroFollowing(input) {
  const checks=[];
  const check=(name,ok)=>{if(!ok)throw new Error(name);checks.push({name,passed:true});};
  const pin=content=>({content,bytes:utf8(content).length,sha256:sha256(utf8(content)),git_blob:gitBlob(utf8(content))});
  function split(text,marker){
    const start=text.indexOf(marker);if(start<0)throw new Error("Missing "+marker);
    const begin=start+marker.length;let d=0,c=-1;
    for(let i=begin;i<text.length;i++){
      if("([{".includes(text[i]))d++;else if(")]}".includes(text[i]))d--;
      if(d<0)throw new Error("Delimiter prefix");
      if(d===0&&text[i]===":"&&text[i+1]!=="="&&c<0)c=i;
      if(d===0&&c>=0&&text.startsWith(":= by",i))return{binders:text.slice(begin,c),result:text.slice(c+1,i).trim()};
    }throw new Error("Missing balanced proof boundary");
  }
  const pm="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap";
  const gm="P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming";
  const moduleName="P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing";
  const name="same_rows_five_four_five_repeat_zero_following",endpoint=moduleName+"."+name;
  const p=split(input.parent_source,"theorem same_rows_five_four_five_repeat_zero_center_gap");
  const pa=split(input.parent_example,"example"),g=split(input.physical_source,"theorem physical_eight_incoming_following"),ga=split(input.physical_example,"example");
  const shift=s=>s.replace(/\bk\b/g,"r").replace(/\bm\b/g,"p");
  const condition="    let Q := nextColumns (nextColumns (nextColumns u L) L) L\n    let j := (i+1)+1\n    let m := j+1\n    let k := m+1\n    Q j=4 → Q m=5 → Q k=5 →\n    let p := k+1\n";
  const added=condition+shift(g.result).replace(/\bFollowingRows\b/g,"ElevenFiveFourFiveRepeatZeroIncoming.FollowingRows");
  const addedFull=condition+shift(ga.result);
  const args="a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile";
  const repeatStart=input.parent_source.indexOf("  change u p=9");
  const repeatEnd=input.parent_source.indexOf(" at hRepeated\n",repeatStart)+" at hRepeated\n".length;
  check("Exact20-field parent projection block located",repeatStart>=0&&repeatEnd>repeatStart);
  const repeatedChange=input.parent_source.slice(repeatStart,repeatEnd);

  const proof="  have hParent :=\n    ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap.same_rows_five_four_five_repeat_zero_center_gap\n      a e u A E L i ha he hu hAE hEL hag heg hae heu\n      hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile\n  refine ⟨hParent,?_⟩\n  let T := nextColumns u L\n  let R := nextColumns T L\n  let Q := nextColumns R L\n  let j := (i+1)+1\n  let m := j+1\n  let k := m+1\n  let p := k+1\n  change Q j=4 → Q m=5 → Q k=5 → _\n  intro hQFour hQFive hQRepeat\n  have hCenter := hParent.2 hQFour hQFive hQRepeat\n  change p<A/2 at hCenter\n  have hRoom : p+1<A := by omega\n  have hRepeated := hParent.1.1.2 hQFour hQFive hQRepeat\n@@REPEATED_CHANGE@@  obtain ⟨_hUP,_hTP,_hRP,_hQP,hUBackR,hTBackR,hRBackR,\n    hULowR,hTLowR,hRLowR,hEP,_hELowP,hEBackP,hELowR,\n    hAP,hALowR,_hABit,_hALowP,_hAK,_hAKBit⟩ := hRepeated\n  exact ElevenFiveFourFiveRepeatZeroIncoming.physical_eight_incoming_following\n    a e u A E L p ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0\n    hRoom hEP hEBackP hELowR hAP hALowR\n    hULowR hUBackR hTLowR hTBackR hRLowR hRBackR\n".replace("@@REPEATED_CHANGE@@",repeatedChange);
  const header="import "+pm+"\nimport "+gm+"\n\n/-! Preserve the complete repeated-zero parent and append its correlated incoming successor. -/\nnamespace "+moduleName+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nopen P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing\nopen P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn\nopen P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun\nopen P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const source=header+"theorem "+name+p.binders+":\n    (\n"+p.result+"\n    ) ∧\n    (\n"+added+"\n    ) := by\n"+proof+"\nend "+moduleName+"\n\n#print axioms "+endpoint+"\n";
  const example="example"+pa.binders+":\n    (\n"+pa.result+"\n    ) ∧\n    (\n"+addedFull+"\n    ) := by\n  exact "+endpoint+" "+args+"\n";
  const auditHeader=input.parent_audit_header.replace(pm,moduleName);
  const audit=auditHeader+example+"\n#print axioms "+endpoint+"\n";
  const n=split(source,"theorem "+name),na=split(example,"example");

  for(const [key,expected]of [
    ["parent_source","9f79168c8fe119115223b1a3ac27d25cf4c346313798110539a0fe83ec962eb7"],
    ["parent_audit","aacf2a22be613ea59b2b38b4ddc804766ae18b1d1f0f742237b868d8b36ea6f9"],
    ["physical_source","40a78086405f3f0d80e7c087516952581d2e48245968023e38bbe524c7efab86"],
    ["physical_audit","c6b7530d7f57e9b02233f9c18b96b95d3534cd8e385b5acdaa34a2c8bc995423"]])check("Exact input "+key,sha256(utf8(input[key]))===expected);
  check("Unchanged source public binders",n.binders===p.binders);
  check("Unchanged full audit public binders",na.binders===pa.binders);
  check("Whole prior source conclusion retained",n.result.startsWith("(\n"+p.result+"\n    ) ∧"));
  check("Whole prior expanded conclusion retained",na.result.startsWith("(\n"+pa.result+"\n    ) ∧"));
  check("Exact new source clause",n.result.endsWith("(\n"+added+"\n    )"));
  check("Exact new expanded clause",na.result.endsWith("(\n"+addedFull+"\n    )"));
  check("No named profile in full audit",!/\b(FollowingRows|FiveFollowingProfile|NineRows)\b/.test(example));
  check("All five row alternatives retained",[9,14,17,18].every(v=>addedFull.includes("((u r)="+v))&&(addedFull.match(/\(\(u r\)=17/g)||[]).length===2);
  check("Two intended imports",(source.match(/^import /gm)||[]).length===2);
  check("One public endpoint",(source.match(/^theorem /gm)||[]).length===1);
  check("One full imported audit",(audit.match(/^example\b/gm)||[]).length===1);
  check("No added room or carry premise",!n.binders.includes("hRoom")&&!n.binders.includes("hUBackR"));
  check("Internal room from same center",proof.includes("hParent.2 hQFour hQFive hQRepeat")&&proof.includes("have hRoom : p+1<A := by omega"));
  check("Repeated row from exact same parent",proof.includes("hParent.1.1.2 hQFour hQFive hQRepeat"));
  check("Physical input uses actual previous p",proof.includes("a e u A E L p ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0"));
  check("Six actual cuts preserve order",proof.includes("hULowR hUBackR hTLowR hTBackR hRLowR hRBackR"));
  check("No witness selection",!/(Classical.choose|Nat.find|choose |obtain .*∃)/.test(proof));
  check("No proof escape",!/\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac)\b|#eval/.test(source));
  check("No unavailable tactics",!/\b(by_contra|norm_num|interval_cases|aesop)\b/.test(source));
  for(const clause of ["2≤e r","e r≤13","carry a (r+1)=carry a (A-r)","u r=9 ∧ e r=10","u r=14 ∧ e r=6","u r=17 ∧ e r=9","u r=18 ∧ e r=9","carry e (E-(r+1))=0","carry e (E-(r+1))=1"])check("Retain "+clause,added.includes(clause));
  for(const [label,text]of [["source",source],["audit",audit]]){
    for(const [a,b]of [["(",")"],["[","]"],["⟨","⟩"]]){let d=0;for(const c of text){if(c===a)d++;if(c===b)d--;if(d<0)throw new Error("Invalid delimiter "+label);}check(label+" balanced "+a+b,d===0);}
    check(label+" fixed heartbeat bound",text.includes("set_option maxHeartbeats 4000000")&&!text.includes("maxHeartbeats 0"));
    check(label+" terminal LF",text.endsWith("\n")&&!text.endsWith("\n\n"));
  }
  const report={schema:"p196-repeat-zero-following-author-v1",status:"PASS_STATIC_ONLY_NOT_LEAN",check_count:checks.length,checks,native_executions:0,assignment_searches:0};
  return{module:moduleName,endpoints:[endpoint],source:pin(source),audit:pin(audit),audit_header:auditHeader,type_examples:[example],endpoint_data:{module:moduleName,endpoints:[endpoint],audit_header:auditHeader,type_examples:[example],audit_layout:"batched",audit_print_names:[endpoint]},added_result:added+"\n",added_full_result:addedFull+"\n",proof,author_report:report};
}
if(typeof module!=="undefined")module.exports={buildRepeatZeroFollowing};
