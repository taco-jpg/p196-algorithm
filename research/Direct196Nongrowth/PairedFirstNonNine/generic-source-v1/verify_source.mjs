
function utf8(s){let n=0;for(const c of s){const x=c.codePointAt(0);n+=x<128?1:x<2048?2:x<65536?3:4;}const a=new Uint8Array(n);let i=0;for(const c of s){const x=c.codePointAt(0);if(x<128)a[i++]=x;else if(x<2048){a[i++]=192|(x>>6);a[i++]=128|(x&63);}else if(x<65536){a[i++]=224|(x>>12);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}else{a[i++]=240|(x>>18);a[i++]=128|((x>>12)&63);a[i++]=128|((x>>6)&63);a[i++]=128|(x&63);}}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(s){const a=utf8(s);return{bytes:a.length,sha256:sha256(a),git_blob:gitBlob(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}

function build(c) {
  const declarations=c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof.trimEnd()+"\n").join("\n");
  const source=c.header+Object.values(c.definitions).map(x=>x.trimEnd()).join("\n\n")+"\n\n"+c.copied_back_equation.trimEnd()+"\n\n"+c.private_helpers.trimEnd()+"\n\n"+declarations+"\n"+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(e=>"#print axioms "+e).join("\n")+"\n";
  const auditTrimmed=c.audit_header+c.type_examples.map(e=>e.trimEnd()).join("\n\n")+"\n\n"+c.endpoints.map(e=>"#print axioms "+e).join("\n")+"\n";
  if(audit!==auditTrimmed) throw Error("audit envelope mismatch");
  return {source,audit};
}

export function verify(files) {
  const checks=[];
  const record=(name,value,details={})=>{checks.push({name,pass:!!value,...details});if(!value)throw Error("Author static check failed: "+name);};
  const c=JSON.parse(files["CONSTRUCTION.json"]),m=JSON.parse(files["ENDPOINTS.json"]);
  const source=files["ElevenFiveFourMirroredPairedFirstExit.lean.txt"],audit=files["ImportedAudit.lean.txt"];
  const pair=JSON.parse(files["context/SevenFiveReturn.CONSTRUCTION.json"]);
  const expander=eval(files["expand_predicates.mjs"].replace("export const makeExpander =","(").replace(/;\n$/,"")+")")(c.definitions);
  const rebuilt=build(c);
  record("complete_source_reproduction",rebuilt.source===source);
  record("complete_audit_reproduction",rebuilt.audit===audit);
  record("source_pin",canon(pin(source))===canon(c.source),{actual:pin(source)});
  record("audit_pin",canon(pin(audit))===canon(c.audit),{actual:pin(audit)});
  record("endpoint_source_pin",canon(m.source)===canon(c.source));
  record("endpoint_audit_pin",canon(m.audit)===canon(c.audit));
  record("full2_endpoint_list",m.endpoints.length===2&&canon(m.endpoints)===canon(c.endpoints));
  record("room_12_arguments",c.declarations[0].call_arguments.split(/\s+/).length===12);
  record("finite_20_arguments",c.declarations[1].call_arguments.split(/\s+/).length===20);
  record("literal_source_import",source.split("\n")[0]==="import P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn");
  record("no_other_source_imports",(source.match(/^import /gm)||[]).length===1);
  record("source_only_pair_supplier",JSON.parse(files["API_MAP.json"]).direct_supplier.status.startsWith("SOURCE_ONLY"));
  record("complete_pair_profile_literal",c.definitions.MirroredPairProfile===`def MirroredPairProfile (e u : Nat → Nat) (E L k : Nat) : Prop :=\n${pair.goals[0]}\n`);
  record("copied_back_helper_literal",c.copied_back_equation===files["copied/back_equation.lean.txt"]);
  record("copied_back_helper_is_in_source",source.includes(c.copied_back_equation.trimEnd()+"\n\n"));
  record("selected_certificate_11_fields",c.definitions.MirroredSelectedExit.includes("start≤selected ∧ selected<L")&&c.definitions.MirroredSelectedExit.includes("carry Z (L+1-selected)=0")&&c.definitions.MirroredSelectedExit.includes("∀ j, start≤j → j<selected → Q j=9"));
  record("selected_certificate_returned_unchanged",c.declarations[1].goal.startsWith("    MirroredSelectedExit u L start selected ∧"));
  record("selected_prefix_projection_10",c.declarations[1].proof.includes("hSelected"+".2".repeat(10)));
  record("pair_source_call_exact_23",c.declarations[1].proof.includes("e u E L b he hu hLE heg heu hRoom hEPrevious hELow\n            hU0 hT0 hR0 hUL hUB hTL hTB hRL hRB hUNine"));
  record("actual_T_low2_explicit",c.declarations[1].arguments.includes("(hTTwo : carry (nextColumns u L) 2=1)"));
  record("no_public_first_U9_guard",!c.declarations[1].arguments.includes("hUNine"));
  record("internal_U9_split",c.declarations[1].proof.includes("by_cases hUNine : u (b+1)=9"));
  record("exact_rank_decrease_two",source.includes("selected-((k+2)+1)<d")&&source.includes("hNext : k+3≤selected"));
  record("complete_ordered_pair_records",c.definitions.MirroredPairedStop.includes("∀ r, r<n → MirroredPairRecord e u E L selected (k+2*r)"));
  record("all_prior_nine_points",c.definitions.MirroredPairedStop.includes("∀ j, k<j → j<stop → MirroredNinePoint u L j"));
  record("same_selected_equality_arm",c.definitions.MirroredPairedStop.includes("stop=selected")&&c.definitions.MirroredPairedStop.includes("MirroredThirdRow u L stop=14"));
  record("strict_selected_Q9_arm",c.definitions.MirroredPairedStop.includes("stop<selected ∧ MirroredThirdRow u L stop=9"));
  record("room_penultimate_no_nat_subtraction",c.declarations[0].proof.includes("have hPenultimate : p+1≠E")&&!c.declarations[0].proof.includes("E-1"));
  record("room_forward_and_reflected_same_quotient",c.declarations[0].proof.includes("hBack.symm.trans hBackOne")&&c.declarations[0].proof.includes("hForward.symm.trans hForwardZero"));
  record("standard_forward_carry_definition",files["context/Foundation.lean.txt"].includes("  | i + 1 => (q i + carry q i) / 10"));
  record("expanded_finite_arguments_exact",c.expanded_finite.arguments===c.declarations[1].arguments.replace("MirroredPairFrame e u E L k",expander.frame("e","u","E","L","k")).replace("MirroredSelectedExit u L start selected",expander.selected("u","L","start","selected")));
  record("expanded_finite_goal_exact",c.expanded_finite.goal===`    ${expander.selected("u","L","start","selected")} ∧\n    ∃ n, ${expander.stop("e","u","E","L","k","selected","n")}`);
  record("no_unexpanded_own_predicates_in_full_type",!/\bMirrored[A-Za-z]+/.test(c.expanded_finite.arguments+"\n"+c.expanded_finite.goal));
  record("two_full_examples",(audit.match(/^example$/gm)||[]).length===2);
  record("two_audit_axiom_queries",(audit.match(/^#print axioms /gm)||[]).length===2);
  record("two_source_axiom_queries",(source.match(/^#print axioms /gm)||[]).length===2);
  record("example_terminal_LF",m.type_examples.every(x=>x.endsWith("\n")));
  record("both_audit_renderers",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(e=>"#print axioms "+e).join("\n")+"\n"===audit);
  record("no_holes_or_custom_axioms",!/\b(?:sorry|admit)\b|^\s*axiom\s/m.test(source));
  record("no_native_operations",JSON.parse(files["API_MAP.json"]).actions.native_runs===0);
  const expected={
    "context/Foundation.lean.txt":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",
    "context/MirroredNineTailStepR1.lean.txt":"152072307dd2ae7a9f0f7d0e016051362b1b6837d3e684be66c7dd3d48efd3f2",
    "context/MirroredNineTailStepR1.ImportedAudit.lean.txt":"37d96875dbab31d6b502a11f37382f64509e58ea921af156ad03c89597790b5a",
    "context/MirroredExitCenterR1.lean.txt":"3b8fabd5ed55fc19b5b8f6c9bf8714b7abed9230fc3623ef07298e703d4e62a6",
    "context/SevenFiveReturn.lean.txt":"b0cfc3c7589385d5ddefdd7d0be7fbe9b3f7045eb14f85562eddcf0e1bde648e",
    "context/FourNineInlet.lean.txt":"4ef81c75d26a2e8b31dc2387660dbb22f9f7280b398ba5006042e01e0e6ac614"
  };
  for(const [name,sha] of Object.entries(expected))record("exact_context:"+name,pin(files[name]).sha256===sha,{actual:pin(files[name])});
  return {schema:"p196-paired-first-non9-author-static-report-v1",status:"PASS_SOURCE_STATIC_ONLY",checks:checks.length,results:checks,source:pin(source),audit:pin(audit),native_executions:0,proof_acceptance:false};
}
