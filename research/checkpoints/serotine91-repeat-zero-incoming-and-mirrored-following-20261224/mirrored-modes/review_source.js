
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


function reviewIncomingModes(packetRaw){
 const checks=[],check=(name,value)=>{checks.push({name,pass:!!value});if(!value)throw Error(name);};
 const pin=s=>({bytes:utf8(s).length,sha256:sha256(utf8(s)),git_blob:gitBlob(utf8(s))});
 const p=JSON.parse(packetRaw),f=p.files,get=path=>{check("Present "+path,!!f[path]);return f[path].content;};
 check("Exact packet",pin(packetRaw).sha256==="802033d167bd7618a16a8441465a167b5206a54fc46d707940964cbd19f2db2b");
 for(const [path,x]of Object.entries(f)){const q=pin(x.content);for(const k of ["bytes","sha256","git_blob"])check(path+" "+k,q[k]===x[k]);}
 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineIncomingModes",name="physical_mirrored_four_nine_incoming_modes",endpoint=module+"."+name;
 const source=get("ElevenFiveFourMirroredFourNineIncomingModes.lean.txt"),audit=get("ImportedAudit.lean.txt"),head=get("public/"+name+".lean.txt"),proof=get("proofs/"+name+".lean.txt");
 const c=JSON.parse(get("CONSTRUCTION.json")),ep=JSON.parse(get("ENDPOINTS.json")),pr=JSON.parse(get("PROVENANCE.json"));
 check("Exact module",p.module===module&&c.module===module&&ep.module===module);
 check("Exact source",pin(source).sha256==="ae0ca8452035af5a028ab209bc5f4c3215ece37f3b6b5792f7fe9f928627d73d");
 check("Exact audit",pin(audit).sha256==="ecdd337aca03842aeabcff8344f1498204cb5539e8224848ea9165f40d597e69");
 for(const k of ["bytes","sha256","git_blob"]){check("Source metadata "+k,p.source[k]===pin(source)[k]);check("Audit metadata "+k,p.audit[k]===pin(audit)[k]);}
 check("Foundation-only import",JSON.stringify(source.match(/^import .+$/gm))===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]));
 check("All source parts reproduce exactly",source===c.header+c.private_parts.map(x=>x.trimEnd()).join("\n\n")+"\n\ntheorem "+c.name+"\n"+c.original_public_arguments+" :\n"+c.complete_public_goal+" := by\n"+c.public_proof+"\n#print axioms "+c.name+"\nend "+c.module+"\n");
 check("Complete public head",head==="theorem "+name+"\n"+c.original_public_arguments+" :\n"+c.complete_public_goal+" := by\n");
 check("Complete public proof",source.includes(head+proof)&&proof===c.public_proof);
 check("Canonical full audit",audit===ep.audit_header+ep.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+ep.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n");
 check("Full1 endpoint",ep.type_examples.length===1&&ep.endpoints.length===1&&ep.endpoints[0]===endpoint);
 function statement(s,marker){const x=s.indexOf(marker);if(x<0)throw Error(marker);const y=s.indexOf(" := by",x+marker.length);if(y<0)throw Error("proof boundary");return s.slice(x+marker.length,y).trim();}
 check("Literal full imported type",statement(source,"theorem "+name)===statement(audit,"example"));
 check("All13 original explicit arguments",audit.includes("exact "+endpoint+" a e A E y ha hEA hag hae hRoom hEB hEC hEV"));
 check("No free public carry bits",!/\balpha\b|\bbeta\b|\bgamma\b|\bdelta\b|\bkappa\b/.test(c.original_public_arguments));
 for(const x of ["(ha : Admissible A a)","(hEA : E=A+1)","(hag : carry a A=1)","(hae : ∀ j, j<E → nextColumns a A j=e j)","(hRoom : y+3<A)","(hEB : e (y+1)=3 ∨ e (y+1)=12)","(hEC : e ((y+1)+1)=1 ∨ e ((y+1)+1)=10)","(hEV : e (((y+1)+1)+1)=8 ∨ e (((y+1)+1)+1)=17)"])check("Original public premise "+x,head.includes(x));
 check("One public theorem and one example",(source.match(/^theorem /gm)||[]).length===1&&(audit.match(/^example\b/gm)||[]).length===1);
 check("No holes or kernel escapes",!/\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|run_tac)\b|#eval/.test(source));
 check("No unavailable tactics",!/\b(aesop|norm_num|interval_cases|by_contra)\b/.test(source));
 for(const [label,s]of [["source",source],["audit",audit]]){
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"])check(label+" option "+option,s.includes("set_option "+option));
  for(const [a,b]of [["(",")"],["[","]"],["⟨","⟩"]]){let d=0;for(const x of s){if(x===a)d++;if(x===b)d--;if(d<0)throw Error(label+" delimiters");}check(label+" balanced "+a+b,d===0);}
 }
 const names=[...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]);
 check("26 unique private declarations",names.length===26&&new Set(names).size===26);
 function decl(s,n){const x=s.indexOf("private theorem "+n+" ");if(x<0)throw Error("Missing "+n);const t=s.slice(x),y=t.slice(1).search(/\n(?:private theorem|theorem|#print|end)\b/);return(y<0?t:t.slice(0,y+1)).trim();}
 const accepted=get("context/ACCEPTED_FOURTEEN_ADVANCE.lean.txt");
 check("Exact accepted context",pin(accepted).sha256==="2f6b748ed942f15f3b685702280cc3f6456c0bf3a51a0656f4bfdc888287a3bc"&&pin(accepted).git_blob==="d1675dc3e4ebb25c33a0801a6cc9fb9573f465e7");
 for(const n of ["back_equation","growth_identity","incoming_a_base"]){const x=get("copied/"+n+".lean.txt").trim();check("Original accepted helper "+n,decl(accepted,n)===x);check("Exact reused helper "+n,decl(source,n)===x);}
 const newNames=["zero_base_cases","nine_base_cases","ten_base_low_zero","large_base_impossible","mode_m_first","mode_eight_first","mode_three_first","mode_m_second","mode_eight_second","mode_three_zero_second","mode_three_one_second","mode_three_zero_back_second","mode_three_eighteen_second","mode_m_last","terminal_bounded_offset","mode_three_mismatch_last","shifted_balance","m_first_balance","three_one_second_balance","three_zero_second_balance","three_mismatch_last_balance","incoming_column_balance","incoming_modes_room"];
 for(const n of newNames)check("New scoped helper "+n,names.includes(n));
 check("No broad-context omega",!/\bomega\b/.test(proof));
 for(const [alias,index]of [["alpha","A-y"],["beta","A-b"],["gamma","A-c"],["delta","A-v"],["kappa","A-(v+1)"]])check("Actual carry "+alias,head.includes("let "+alias+" := carry a ("+index+")")&&proof.includes("let "+alias+" := carry a ("+index+")"));
 check("All nine bit bounds retained",head.includes("alpha≤1 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧ kappa≤1 ∧")&&head.includes("carry a b≤1 ∧ carry a c≤1 ∧ carry a v≤1 ∧ carry a (v+1)≤1"));
 check("All nine bound proofs are returned",proof.includes("refine ⟨hAlpha,hBeta,hGamma,hDelta,hKappa,hLowB,hLowC,hLowV,hLowNext,"));
 for(const [i,next,back,inner]of [["b","c","beta","gamma"],["c","v","gamma","delta"],["v","(v+1)","delta","kappa"]]){
  check("Actual reflected recurrence "+i,proof.includes(back+"=(a "+i+"+"+inner+")/10 := back_equation a A "+i));
  check("Actual low recurrence "+i,proof.includes("carry a "+next+"=(a "+i+"+carry a "+i+")/10 := rfl"));
 }
 const balances=["a b+carry a b+a y+beta=e b+10*alpha+10*carry a c","a c+carry a c+a b+gamma=e c+10*beta+10*carry a v","a v+carry a v+a c+delta=e v+10*gamma+10*carry a (v+1)"];
 balances.forEach((s,i)=>check("Complete actual balance "+i,head.includes(s)&&proof.includes(s)));
 const ib=decl(source,"incoming_column_balance");
 check("Growth identity at same actual successor",ib.includes("growth_identity a A (j+1) ha hag hj0 hRoom")&&ib.includes("rw [hPrevious,hae (j+1) hjE] at hGrowth")&&ib.includes("column_equation a (j+1)"));
 for(const x of ["y ha hEA hag hae hBRoom","b ha hEA hag hae hCRoom","c ha hEA hag hae hVRoom"])check("Same-row balance application "+x,proof.includes("incoming_column_balance a e A E "+x));
 for(const k of ["mode_m_goal","mode_b8_goal","mode_b3_goal"])check("Full conditional "+k,head.includes(c[k]));
 for(const [label,s]of [
  ["M zero-cut A9","e v=17 ∧ a v=9 ∧ delta=0 ∧ carry a (v+1)=0 ∧ gamma=0 ∧ kappa=0"],
  ["M one-cut A9","e v=8 ∧ a v=9 ∧ delta=1 ∧ carry a (v+1)=1 ∧ gamma=1 ∧ kappa=1"],
  ["B8 A2/11","e v=8 ∧ a v=2+9*delta ∧ carry a (v+1)=delta"],
  ["B3 A7/16","e v=8 ∧ a v=7+9*delta ∧ carry a (v+1)=delta"],
  ["B3 mismatch A18","e c=10 ∧ a c=9 ∧ gamma=1 ∧ delta=1 ∧ carry a v=0 ∧\n        e v=8 ∧ a v=18 ∧ carry a (v+1)=1"]])check(label,head.includes(s));
 check("Exact two bounded terminal specializations",proof.includes("(carry a (v+1)) (e v) 6 2 hVBound hGamma hKappa hDelta")&&proof.includes("(carry a (v+1)) (e v) 1 7 hVBound hGamma hKappa hDelta"));
 check("Three actual conditional proof branches",(proof.match(/^  · intro hMode/gm)||[]).length===3);
 check("Mismatch keeps its actual zero low and one back",proof.includes("have hBackVOne : 1=(a v+kappa)/10")&&proof.includes("have hLowVZeroRec : carry a (v+1)=a v/10"));
 check("Original bounded note retained",pin(get("context/BOUNDED_ARGUMENT_PACKET.json")).sha256==="c2d0f25bce2d016ea8b63a4a88dd1f5c551b2663332b45203d1b614c9efa6dad");
 check("Original parent transfer retained",pin(get("context/ACTUAL_PARENT_MULTIPART.json")).git_blob==="2127e9ef1d3692587466c594d835a47e563d16da");
 check("Source-only author status",pr.status==="SOURCE_ONLY_INDEPENDENT_REVIEW_AND_NATIVE_PENDING"&&p.author_checks.native_runs===0);

 // Independent new-source local implication; this is not an orbit or realization search.
 const models=[],counts={M:0,B8:0,B3:0},candidates={M:0,B8:0,B3:0},families=new Set();
 for(const mode of ["M","B8","B3"])for(let alpha=0;alpha<=1;alpha++){
  if(mode==="M"&&alpha!==0)continue;
  const ay=mode==="M"?9:mode==="B8"?8+9*alpha:3+9*alpha,lb=mode==="M"?1:alpha;
  for(let ab=0;ab<=18;ab++)for(let ac=0;ac<=18;ac++)for(let av=0;av<=18;av++)for(let kappa=0;kappa<=1;kappa++){
   candidates[mode]++;
   const delta=Math.floor((av+kappa)/10),gamma=Math.floor((ac+delta)/10),beta=Math.floor((ab+gamma)/10);
   if(mode==="M"&&beta!==0)continue;
   const lc=Math.floor((ab+lb)/10),lv=Math.floor((ac+lc)/10),ln=Math.floor((av+lv)/10);
   const eb=ab+lb+ay+beta-10*alpha-10*lc,ec=ac+lc+ab+gamma-10*beta-10*lv,ev=av+lv+ac+delta-10*gamma-10*ln;
   if(![3,12].includes(eb)||![1,10].includes(ec)||![8,17].includes(ev))continue;
   let ok;
   if(mode==="M"){
    const last=(ev===8&&av===0&&delta===0&&ln===0)||(ev===8&&av===9&&delta===1&&ln===1&&gamma===1&&kappa===1)||(ev===17&&av===9&&delta===0&&ln===0&&gamma===0&&kappa===0)||(ev===17&&av===18&&delta===1&&ln===1);
    ok=eb===12&&ab===2&&beta===0&&lc===0&&ec===10&&ac===8+9*gamma&&lv===gamma&&last;
    families.add("M_E"+ev+"_A"+av);
   }else if(mode==="B8"){
    ok=eb===12&&ab===4+9*beta&&lc===beta&&ec===10&&ac===6+9*gamma&&lv===gamma&&ev===8&&av===2+9*delta&&ln===delta;
    families.add("B8_E"+ev+"_A"+av);
   }else{
    const b=(eb===3&&ab===0&&beta===0&&lc===0)||(eb===3&&ab===9&&beta===1&&lc===1&&alpha===1&&gamma===1)||(eb===12&&ab===9&&beta===0&&lc===0&&alpha===0&&gamma===0)||(eb===12&&ab===18&&beta===1&&lc===1);
    const regular=ac===1+9*gamma&&lv===gamma,mismatch=eb===3&&ab===0&&beta===0&&lc===0&&ec===10&&ac===9&&gamma===1&&delta===1&&lv===0;
    ok=b&&(regular||mismatch)&&((regular&&ev===8&&av===7+9*delta&&ln===delta)||(mismatch&&ev===8&&av===18&&ln===1));
    families.add("B3_"+(regular?"regular":"mismatch")+"_E"+ev+"_A"+av);
   }
   const row={mode,alpha,ay,ab,ac,av,kappa,beta,gamma,delta,lb,lc,lv,ln,eb,ec,ev};
   if(!ok)throw Error("Local counterexample "+JSON.stringify(row));counts[mode]++;models.push(row);
  }
 }
 for(const m of ["M","B8","B3"])check("Exhaustive relaxed local implication "+m,counts[m]>0);
 const required=["M_E8_A0","M_E8_A9","M_E17_A9","M_E17_A18","B8_E8_A2","B8_E8_A11","B3_regular_E8_A7","B3_regular_E8_A16","B3_mismatch_E8_A18"];
 check("All nine terminal families retained in relaxation",families.size===9&&required.every(s=>families.has(s)));
 const semantic=[
  "The public interface uses actual A admissibility, growth and E=A+1 nextColumns equations; no independent scalar carry bit is supplied.",
  "The same y,b,c,v index chain is used; y+3<A supplies all three coefficient bounds and the final v+1<=A carry bound.",
  "Five reflected and four low carry bounds are explicitly retained.",
  "Three actual growth identities and actual column equations give the exact retained balances.",
  "Three low recurrences and three reflected recurrences use matching adjacent positions.",
  "M fixes A_y9/alpha0/beta0/low_b1 and forces E_b12/A_b2/low_c0.",
  "M then forces E_c10/A_c8+9gamma/low_vgamma with both gamma values retained.",
  "M preserves all four terminal profiles and both distinct A9 carry configurations.",
  "M E17/A9 has delta0/gamma0/kappa0, incompatible with the separate E17/A9/back1 theorem.",
  "B8 propagates bases8->4->6 and terminates at E8/A2+9delta.",
  "B3 preserves all four first-column cases, including both A_b9 boundary configurations.",
  "The B3 zero branch permits E_c10/A_c9/gamma1/delta1/low_v0 mismatch.",
  "The other B3 second-column branches yield A_c1+9gamma/low_vgamma.",
  "Regular B3 yields E8/A7+9delta while the mismatch yields E8/A18/low_next1.",
  "Three accepted helper bodies are copied byte-exact; new private scalar lemmas preserve the explicit decimal boundary cases.",
  "No omega is invoked on the complete actual-row public context; specialized typed helpers carry the arithmetic.",
  "The full imported example repeats the whole public type and all13 original arguments.",
  "The independent finite model checks only the relaxed new-source local implication, not whole-row realization or any196 orbit.",
  "All nine necessary terminal families remain; no incoming recurrence, original196 entry or native acceptance is inferred."
 ];
 return{schema:"p196-independent-incoming-modes-source-review-v1",status:"PASS_SOURCE_API_NATIVE_PENDING",reviewer:"Root / Serotine129",source_author:"Direct196 frontier",packet:pin(packetRaw),module,endpoints:[endpoint],source:pin(source),audit:pin(audit),check_count:checks.length,checks,semantic_check_count:semantic.length,semantic_findings:semantic,local_model:{scope:"new-source local implication only",bounds:"mode M/B8/B3; alpha,kappa0..1; A_b,A_c,A_v0..18; M alpha0; exact decimal low/reflected recurrences; E_b3/12,E_c1/10,E_v8/17",candidate_counts:candidates,satisfying_counts:counts,models,terminal_families:[...families].sort(),counterexamples:0,global_realizability_claim:false},native_executions:0,proof_acceptance:false,corrections:[]};
}
