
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

function buildOffset7(input) {
  const checks=[];
  const check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,passed:true});};
  const pin=content=>({content,bytes:utf8(content).length,sha256:sha256(utf8(content)),git_blob:gitBlob(utf8(content))});
  function helper(name) {
    const start=input.incoming_source.indexOf("private theorem "+name+" ");
    const next=input.incoming_source.indexOf("\nprivate theorem ",start+1);
    check("Locate original helper "+name,start>=0&&next>start);
    return input.incoming_source.slice(start,next).trimEnd()+"\n\n";
  }
  const moduleName="P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming";
  const endpoint=moduleName+".physical_ten_seven_incoming";
  const options="open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
  const helpers=helper("back_equation")+helper("growth_identity")+helper("incoming_a_affine");
  const source="import P196.Foundations.LychrelDigitSums\n\n/-! The actual E=10 and A-offset-seven boundary. Both E=8/A-offset-one\nand the E=17/A=9 carry-wrap alternative are retained. No orbit occurrence,\nprevious U=14 history, or recurrence assumption is introduced. -/\nnamespace "+moduleName+"\n"+options+helpers+input.new_helpers+input.declaration+input.proof+"\nend "+moduleName+"\n\n#print axioms "+endpoint+"\n";
  const auditHeader="import "+moduleName+"\n"+options;
  const args="a e A E m ha he hAE hag heg hae hRoom hEPrevious hEPreviousBack hELow hAPrevious hALow hUNine";
  const example=input.declaration.replace("theorem physical_ten_seven_incoming","example")+" := by\n  exact "+endpoint+" "+args+"\n";
  const audit=auditHeader+example+"\n#print axioms "+endpoint+"\n";
  check("Exact incoming helper authority",sha256(utf8(input.incoming_source))==="40a78086405f3f0d80e7c087516952581d2e48245968023e38bbe524c7efab86");
  check("Foundation only import",(source.match(/^import /gm)||[]).length===1&&source.startsWith("import P196.Foundations.LychrelDigitSums\n"));
  check("One public endpoint",(source.match(/^theorem /gm)||[]).length===1);
  check("One complete explicit audit",(audit.match(/^example\b/gm)||[]).length===1);
  check("Audit uses exact whole public declaration",example.startsWith(input.declaration.replace("theorem physical_ten_seven_incoming","example")));
  check("No proof escapes",!/\b(sorry|admit|axiom|unsafe|implemented_by|native_decide|run_tac)\b|#eval/.test(source));
  check("No unavailable tactics",!/\b(by_contra|norm_num|interval_cases|aesop)\b/.test(source));
  check("No selected-cover or previous U history premise",!/\b(u|U|Q|T|R|selected|hCover|hPrefix)\b/.test(input.declaration));
  check("Actual current next-U-nine premise",input.declaration.includes("(hUNine : nextColumns e E (m+1)=9)"));
  check("Actual room premise",input.declaration.includes("(hRoom : m+1<A)"));
  check("No abstract profile definition",!/^(def|abbrev|opaque)\b/m.test(source));
  check("All three reused helpers unchanged",["back_equation","growth_identity","incoming_a_affine"].every(name=>source.includes(helper(name))));
  for(const clause of [
    "6≤e k ∧ e k≤17","e k=8 ∧ carry e (E-k)=0 ∧ carry e (k+1)=0",
    "a k=1+9*carry a (A-k)","carry a (k+1)=carry a (A-k) ∧ carry a (A-k)≤1",
    "e k=17 ∧ carry e (E-k)=1 ∧ carry e (k+1)=1","a k=9 ∧ carry a (A-k)=1",
    "carry a (A-(k+1))=1","carry a (k+1)=0 ∧ carry a (A-m)=0 ∧ carry a k=0 ∧ a m=7"
  ]) check("Preserve actual alternative "+clause,input.declaration.includes(clause)&&example.includes(clause));
  check("E-growth uses exact previous index",input.proof.includes("rw [hPrevious,hEAt,hEPrevious,hEPreviousBack] at hEGrowth"));
  check("A-growth retains offset7",input.proof.includes("e k+carry a (A-m)=output a k+7+carry a (A-k)"));
  check("A-column balance uses same low carry",input.proof.includes("rw [hALowAt] at hAColumn"));
  check("Ten-wrap retains all five correlated outcomes",input.new_helpers.includes("a=9 ∧ back=1 ∧ alpha=1 ∧ lowNext=0 ∧ delta=0"));
  const eRows=[];
  for(let e=0;e<=17;e++)for(let eps=0;eps<=1;eps++){
    const back=Math.floor((e+eps)/10),lowNext=Math.floor((e+1)/10);
    if((e+1)%10+back===9)eRows.push({e,eps,back,lowNext});
  }
  check("Finite E arithmetic has exactly four survivors",eRows.length===4);
  check("Every E survivor retains expected branch",eRows.every(r=>(r.e===8&&r.back===0&&r.lowNext===0)||(r.e===17&&r.back===1&&r.lowNext===1)));
  const aWrap=[];
  for(let a=0;a<=18;a++)for(let delta=0;delta<=1;delta++)for(let alpha=0;alpha<=1;alpha++){
    const back=Math.floor((a+alpha)/10),lowNext=Math.floor((a+delta)/10);
    if(a+back===10+10*lowNext)aWrap.push({a,delta,alpha,back,lowNext});
  }
  check("Finite A-wrap exactly one survivor",JSON.stringify(aWrap)===JSON.stringify([{a:9,delta:0,alpha:1,back:1,lowNext:0}]));
  const combined=[];
  for(const er of eRows)for(let a=0;a<=18;a++)for(let delta=0;delta<=1;delta++)for(let alpha=0;alpha<=1;alpha++){
    const back=Math.floor((a+alpha)/10),lowNext=Math.floor((a+delta)/10);
    if(er.e+10*lowNext===a+7+back)combined.push({...er,a,delta,alpha,aBack:back,aLowNext:lowNext});
  }
  check("Both E branches survive actual scalar balance",[8,17].every(e=>combined.some(r=>r.e===e)));
  check("Combined arithmetic retains affine or wrap correlation",combined.every(r=>r.e===8?(r.a===1+9*r.aBack&&r.aLowNext===r.aBack):(r.a===9&&r.aBack===1&&r.alpha===1&&r.aLowNext===0&&r.delta===0)));
  for(const [label,text]of [["source",source],["audit",audit]]){
    for(const [a,b]of [["(",")"],["[","]"],["⟨","⟩"]]){
      let d=0;for(const c of text){if(c===a)d++;if(c===b)d--;if(d<0)throw Error(label+" unmatched "+a+b);}
      check(label+" balanced "+a+b,d===0);
    }
    check(label+" fixed nonzero heartbeat bound",text.includes("set_option maxHeartbeats 4000000")&&!text.includes("maxHeartbeats 0"));
    check(label+" terminal LF",text.endsWith("\n")&&!text.endsWith("\n\n"));
  }
  return {module:moduleName,endpoints:[endpoint],source:pin(source),audit:pin(audit),audit_header:auditHeader,type_examples:[example],endpoint_data:{module:moduleName,endpoints:[endpoint],audit_header:auditHeader,type_examples:[example],audit_layout:"batched",audit_print_names:[endpoint]},scalar_evidence:{status:"FINITE_SCALAR_CHECK_ONLY_NOT_GLOBAL_OCCURRENCE_OR_LEAN",eRows,aWrap,combined},author_report:{status:"PASS_STATIC_ONLY_NOT_LEAN",check_count:checks.length,checks,native_executions:0}};
}
if(typeof module!=="undefined")module.exports={buildOffset7};
