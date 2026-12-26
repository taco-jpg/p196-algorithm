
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
  const added=c.current_added_conclusion.replace(c.previous_consequence,"("+c.previous_consequence+") ∧\n            ("+c.new_consequence+")");
  const expandedAdded=c.current_expanded_added_conclusion.replace(c.previous_expanded_consequence,"("+c.previous_expanded_consequence+") ∧\n            ("+c.expanded_new_consequence+")");
  const goal="    (\n"+c.retained_parent_goal+"\n    ) ∧ (\n"+added+"\n    )";
  const expandedGoal="    (\n"+c.retained_expanded_parent_goal+"\n    ) ∧ (\n"+expandedAdded+"\n    )";
  const example="example\n"+c.original_public_arguments+" :\n"+expandedGoal+" := by\n  exact "+c.endpoint+" t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal\n";
  const source=c.header+c.copied_helpers+"theorem "+c.theorem+"\n"+c.original_public_arguments+" :\n"+goal+" := by\n"+c.proof+"\n#print axioms "+c.theorem+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+example+"\n#print axioms "+c.endpoint+"\n";
  return {source,audit,goal,expandedGoal,example,added,expandedAdded};
}

const makePairedExpander=function(definitions) {
  const body=name=>definitions[name].slice(definitions[name].indexOf(":=")+2).trim();
  const subst=(text,values)=>text.replace(/\b(e|u|E|L|k|j|start|selected)\b/g,x=>Object.hasOwn(values,x)?`(${values[x]})`:x);
  const frame=(e,u,E,L,k)=>"(\n"+subst(body("MirroredPairFrame"),{e,u,E,L,k})+"\n)";
  const point=(u,L,j)=>"(\n"+subst(body("MirroredNinePoint"),{u,L,j})+"\n)";
  const pair=(e,u,E,L,k)=>"(\n"+subst(body("MirroredPairProfile"),{e,u,E,L,k})+"\n)";
  const third=(u,L)=>`nextColumns (nextColumns (nextColumns (${u}) (${L})) (${L})) (${L})`;
  const selected=(u,L,start,t)=>{
    let x=subst(body("MirroredSelectedExit"),{u,L,start,selected:t});
    x=x.replace(`MirroredThirdRow (${u}) (${L})`,third(u,L));
    return "(\n"+x+"\n)";
  };
  const record=(e,u,E,L,t,k)=>`(\n${frame(e,u,E,L,k)} ∧ (${k})+2<(${E}) ∧ (${k})+2<(${t}) ∧\n${pair(e,u,E,L,k)}\n)`;
  const stop=(e,u,E,L,k,t,n)=>`(
  let previous := (${k})+2*(${n})
  let stop := previous+1
  ${frame(e,u,E,L,"previous")} ∧
  stop≤(${t}) ∧ stop+1<(${E}) ∧ (${u}) stop≠9 ∧
  (∀ r, r<(${n}) → ${record(e,u,E,L,t,`(${k})+2*r`)}) ∧
  (∀ j, (${k})<j → j<stop → ${point(u,L,"j")}) ∧
  ((stop<(${t}) ∧ (${third(u,L)}) stop=9) ∨
    (stop=(${t}) ∧
      ((${third(u,L)}) stop=10 ∨
       (${third(u,L)}) stop=11 ∨ (${third(u,L)}) stop=14)))
)`;
  return {frame,point,pair,third,selected,record,stop};
};
const makeTwelveExpander=function(definition){
 const body=definition.slice(definition.indexOf(":=")+2).trim();
 return function(e,E,p,selected){const map={e,E,p,selected};return "(\n"+body.replace(/\b(e|E|p|selected)\b/g,x=>"("+map[x]+")")+"\n)";};
};

export function verify(files){
 const c=JSON.parse(files["CONSTRUCTION.json"]),m=JSON.parse(files["ENDPOINTS.json"]),p=JSON.parse(files["PROVENANCE.json"]),checks=[];
 const add=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});if(!pass)throw Error(name);};
 const s=files["ElevenSixFourteenQSixteenFiveNineSwappedRFiveFourMirroredPairedTwelveExit.lean.txt"],a=files["ImportedAudit.lean.txt"],parent=files["context/CurrentActualParent.lean.txt"],parentAudit=files["context/CurrentActualParent.ImportedAudit.lean.txt"],b=build(c);
 add("source_reproduced",s===b.source);add("audit_reproduced",a===b.audit);
 add("source_pin",canon(pin(s))===canon(c.source));add("audit_pin",canon(pin(a))===canon(c.audit));
 add("exact_terminal_parent_source",pin(parent).git_blob==="996f4523bf60f39ea3eb2e36be2f74c57d5b3d27");
 add("exact_terminal_parent_audit",pin(parentAudit).git_blob==="74fd330e3b394a1f993592da3eb69ee67c43e88e");
 add("exact_generic_U12_source",pin(files["context/PairedTwelveExit.lean.txt"]).git_blob==="3671ef590a197ec91a4988b81296b898a36a8df1");
 add("exact_generic_U12_audit",pin(files["context/PairedTwelveExit.ImportedAudit.lean.txt"]).git_blob==="11fec2c67cd82b16248f36798e724e4f5a0ba118");
 add("exact_initial_low_two_owner",pin(files["context/InitialLowTwoSource.lean.txt"]).git_blob==="4d388a998b8647aaab89d31983aed9c012848c40");
 add("literal_three_helper_block",files["copied/InitialLowTwoHelpers.lean.txt"]===c.copied_helpers&&files["context/InitialLowTwoSource.lean.txt"].includes(c.copied_helpers)&&s.includes(c.copied_helpers));
 add("only_three_private_helpers",(s.match(/^private theorem /gm)||[]).length===3);
 add("original_13_public_arguments",c.original_public_arguments===files["context/CurrentActualParent.PUBLIC_ARGUMENTS.txt"]&&parent.includes("\n"+c.original_public_arguments+" :\n"));
 add("whole_parent_goal_literal",parent.includes("\n"+c.retained_parent_goal+" := by\n")&&s.includes("(\n"+c.retained_parent_goal+"\n    ) ∧ ("));
 add("whole_parent_expanded_type_literal",parentAudit.includes("\n"+c.retained_expanded_parent_goal+" := by\n")&&a.includes("(\n"+c.retained_expanded_parent_goal+"\n    ) ∧ ("));
 add("unique_prior_consequence",c.current_added_conclusion.split(c.previous_consequence).length===2);
 add("unique_prior_expanded_consequence",c.current_expanded_added_conclusion.split(c.previous_expanded_consequence).length===2);
 add("source_consequence_inverse",b.added.replace("("+c.previous_consequence+") ∧\n            ("+c.new_consequence+")",c.previous_consequence)===c.current_added_conclusion);
 add("audit_consequence_inverse",b.expandedAdded.replace("("+c.previous_expanded_consequence+") ∧\n            ("+c.expanded_new_consequence+")",c.previous_expanded_consequence)===c.current_expanded_added_conclusion);
 const delta=JSON.parse(files["PROOF_DELTAS.json"]);
 let inverse=c.proof;
 add("literal_initial_prefix_derivation",files["context/InitialLowTwoSource.lean.txt"].includes(delta.prefix)&&inverse.split(delta.prefix).length===2);
 inverse=inverse.replace(delta.prefix,"");
 for(const [from,to]of [...delta.edits].reverse()){if(inverse.split(to).length!==2)throw Error("Actual proof inverse delta");inverse=inverse.replace(to,from);}
 add("complete_actual_proof_delta_inverse",inverse===files["context/CurrentActualParent.PROOF.txt"]&&parent.includes(inverse));
 add("original_parent_call13",c.proof.includes("actual196_q_sixteen_five_nine_swapped_r_five_four_mirrored_paired_terminal\n      t d L hd hL hp hcU hcT hcR hcQ hcS hcZ hpal"));
 add("same_outer_witnesses",c.proof.split("hL30,x,r,hxr,hx13,hcenter,hr,hState,hFour,hBefore,hProfiles").length===3);
 add("same_inner_witnesses",c.proof.split("n,hn,hFrameN,hExit,hEarlier,hPoints,hTerminal,hFiveFollowing,hReturned,hReturnedWidth").length===3);
 add("all_prior_inlet_pair_terminal_fields",c.proof.includes("hFourFollowing,hMirrored,hInlet,hPaired,hPairedTerminal,?_⟩"));
 add("original_T_low_two_derived",c.proof.includes("initial_successor_low_two u L huAdm hL hcU hFirstPrefix.1 hSecondPrefix.1"));
 add("same_actual_E_admissibility",c.proof.includes("NormalizationBridge.canonical_admissible (orbit 196 (t-1)) e E he"));
 add("same_original_finite_result",c.proof.includes("hOriginal := hPaired hFive hQFour hQNine selected hSelectedExit"));
 add("exact_eighteen_arguments",c.proof.includes("(columnSum e E) u E L k k selected heAdm huAdm hLE heg heu\n    hcU hcT hcR hTTwo (Nat.le_succ k) hOriginal"));
 add("start_guard_discharged_internally",c.proof.includes("(Nat.le_succ k) hOriginal"));
 add("every_same_pair_U12_stop",c.proof.includes("intro pairs hStop hTwelve\n  exact (hBound.2 pairs hStop).2 hTwelve"));
 add("only_U12_strengthening",c.new_consequence.includes("u (k+2*pairs+1)=12 →"));
 add("no_new_public_premise",!c.original_public_arguments.includes("hTTwo")&&!c.original_public_arguments.includes("hStart")&&!c.original_public_arguments.includes("hRoom"));
 add("no_new_actual_arithmetic_search",! /omega|induction|by_cases|Classical\.choose/.test(c.proof));

 for(const match of c.proof.matchAll(/obtain ⟨([\s\S]*?)⟩ :=/g)){const binders=match[1].replace(/\s/g,"").split(",");add("distinct_tuple_binders_"+checks.length,new Set(binders).size===binders.length);}

 const ex=makePairedExpander(JSON.parse(files["context/PairedFirstExit.definitions.json"])),ue=makeTwelveExpander(files["context/TwelveExitProfile.lean.txt"]);
 const compactStop="ElevenFiveFourMirroredPairedFirstExit.MirroredPairedStop\n                (columnSum e E) u E L k selected pairs";
 const compactProfile="ElevenFiveFourMirroredPairedTwelveExit.MirroredPairedTwelveExitProfile\n                  (columnSum e E) E (k+2*pairs+1) selected";
 const expanded=c.new_consequence.replace(compactStop,ex.stop("columnSum e E","u","E","L","k","selected","pairs")).replace(compactProfile,ue("columnSum e E","E","k+2*pairs+1","selected"));
 add("full_new_type_expansion",expanded===c.expanded_new_consequence);
 add("no_unexpanded_new_predicates",! /\bMirrored[A-Za-z]+\b/.test(c.expanded_new_consequence));
 const inherited=["open DecimalPrefixObstruction SevenColumnProjection","open P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun","open P196.Direct196Nongrowth.ElevenSixFourteenUniformFirstFourTransition","open P196.Direct196Nongrowth.ElevenSixFourteenAfterFirstFour","open P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveNineAfterFirstFourContinuation"];
 for(const line of inherited)add("inherited_scope:"+line,parentAudit.includes(line+"\n")&&c.audit_header.includes(line+"\n")&&c.header.includes(line+"\n"));
 add("full1_example",(a.match(/^example$/gm)||[]).length===1);
 add("full1_axiom_query",(a.match(/^#print axioms /gm)||[]).length===1&&(s.match(/^#print axioms /gm)||[]).length===1);
 add("native_audit_renderer",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n"===a);
 add("trimmed_audit_renderer",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n"===a);
 add("literal_two_imports",canon((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))===canon(m.imports)&&m.imports.length===2);
 add("no_holes_custom_axioms",! /\b(?:sorry|admit)\b|^\s*axiom\s/m.test(s));
 add("source_only_status",m.status==="SOURCE_ONLY_UNCOMPILED"&&p.parent.status==="SOURCE_REVIEWED_UNCOMPILED");
 add("no_native_provider_ref_main",Object.values(p.execution).every(x=>x===0));
 return{schema:"p196-actual-paired-twelve-author-static-checks-v1",status:"PASS_SOURCE_STATIC_ONLY",checks:checks.length,results:checks,source:pin(s),audit:pin(a),full_endpoints:1,arguments:13,native_executions:0};
}
