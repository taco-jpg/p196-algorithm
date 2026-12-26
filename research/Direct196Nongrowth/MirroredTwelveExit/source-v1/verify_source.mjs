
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
  const definitions=Object.values(c.definitions).map(x=>x.trimEnd()).join("\n\n")+"\n\n";
  const copies=Object.values(c.copied_p_column).map(x=>x.trimEnd()).join("\n\n")+"\n\n"+c.copied_base.trimEnd()+"\n\n";
  const declarations=c.declarations.map(d=>"theorem "+d.name+"\n"+d.arguments+" :\n"+d.goal+" := by\n"+d.proof).join("\n");
  const source=c.header+definitions+copies+c.private_helpers+declarations+"\n"+c.declarations.map(d=>"#print axioms "+d.name).join("\n")+"\n\nend "+c.module+"\n";
  const audit=c.audit_header+c.type_examples.join("\n")+"\n"+c.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
  return {source,audit};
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
const makeTerminalExpander=function(rows){
  return function(u,L,p,selected){
    const map={x:`(${u}) (${p})`,t:`T (${p})`,r:`R (${p})`,q:`Q (${p})`,
      eta:`carry (${u}) ((${L})-((${p})+1))`,theta:`carry T ((${L})-((${p})+1))`,phi:`carry R ((${L})-((${p})+1))`,
      ul:`carry (${u}) ((${p})+1)`,tl:`carry T ((${p})+1)`,rl:`carry R ((${p})+1)`};
    const expand=xs=>"(\n"+xs.map(s=>s.replace(/\b(x|t|r|q|eta|theta|phi|ul|tl|rl)\b/g,v=>"("+map[v]+")")).join(" ∨\n")+"\n)";
    return `(
  let T := nextColumns (${u}) (${L})
  let R := nextColumns T (${L})
  let Q := nextColumns R (${L})
  12≤(${u}) (${p}) ∧ (${u}) (${p})≤14 ∧
  ${expand(rows.all)} ∧
  (((${p})<(${selected}) ∧ ${expand(rows.strict)}) ∨
    ((${p})=(${selected}) ∧ ${expand(rows.selected)}))
)`;
  };
};
const makeTwelveExpander=function(definition){
 const body=definition.slice(definition.indexOf(":=")+2).trim();
 return function(e,E,p,selected){const map={e,E,p,selected};return "(\n"+body.replace(/\b(e|E|p|selected)\b/g,x=>"("+map[x]+")")+"\n)";};
};

export function verify(files){
 const c=JSON.parse(files["CONSTRUCTION.json"]),m=JSON.parse(files["ENDPOINTS.json"]),p=JSON.parse(files["PROVENANCE.json"]),checks=[];
 const add=(name,pass,detail={})=>{checks.push({name,pass:!!pass,...detail});if(!pass)throw Error(name);};
 const s=files["ElevenFiveFourMirroredPairedTwelveExit.lean.txt"],a=files["ImportedAudit.lean.txt"],b=build(c),old=files["context/MirroredNext.lean.txt"],pair=files["context/SevenFiveReturn.lean.txt"];
 add("source_reproduced",s===b.source);add("audit_reproduced",a===b.audit);
 add("source_pin",canon(pin(s))===canon(c.source));add("audit_pin",canon(pin(a))===canon(c.audit));
 add("exact_accepted_p_column_source",pin(old).git_blob==="c3b01771ef0a47189a484f114bd6bc43ff78f507");
 add("exact_root_admission",pin(files["context/MirroredNext.ROOT_ADMISSION.json"]).git_blob==="7a7546a5cc439f909b9339d7135aebafef64ac1f");
 add("exact_historical_p_column",pin(files["context/MirroredNext.HISTORICAL_5ab.lean.txt"]).git_blob==="3dcc6c17e404ac621d828bcd7fef7d49d4383274");
 add("exact_terminal_source",pin(files["context/PairedTerminal.lean.txt"]).git_blob==="f432cb46eed8e5dff4bf1ede35763e75be386806");
 add("exact_pair_source",pin(pair).sha256==="b0cfc3c7589385d5ddefdd7d0be7fbe9b3f7045eb14f85562eddcf0e1bde648e");
 for(const [name,raw]of Object.entries(c.copied_p_column)){
  add("literal_accepted_helper:"+name,old.includes(raw)&&files["copied/"+name+".lean.txt"]===raw);
  add("source_old_helper:"+name,s.includes(raw.trimEnd()+"\n\n"));
 }
 add("literal_incoming_base",pair.includes(c.copied_base)&&files["copied/incoming_a_base.lean.txt"]===c.copied_base);
 add("source_incoming_base",s.includes(c.copied_base.trimEnd()+"\n\n"));
 const d=c.declarations[0],g=c.declarations[1];
 add("public_argument_counts",d.call_arguments.split(" ").length===22&&g.call_arguments.split(" ").length===18);
 add("no_A_history_argument",! /\b(?:A|ha|hag|hae|hAPrevious|a)\b/.test(d.arguments+"\n"+g.arguments));
 add("actual_T_low_two_explicit",d.arguments.includes("(hTTwo : carry (nextColumns u L) 2=1)")&&g.arguments.includes("(hTTwo : carry (nextColumns u L) 2=1)"));
 add("only_weaker_room_input",d.arguments.includes("(hRoom : p+1<E)")&&!d.arguments.includes("p+2<E"));
 add("matched_E8_E17_input",d.arguments.includes("e (p-1)=8+9*carry e (E-(p-1))")&&d.arguments.includes("carry e p=carry e (E-(p-1))"));
 add("strong_room_is_derived",d.proof.includes("twelve_next_room T E L p hEL hRoom hTTwo hTBq"));
 add("boundary_index_is_two",c.private_helpers.includes("have hIndex : L-(p+1)=2 := by omega")&&c.private_helpers.includes("rw [hIndex,hTTwo] at hInner"));
 const rows=JSON.parse(files["context/TERMINAL_ROWS.json"]),twelves=rows.all.filter(row=>/\bx=12\b/.test(row));
 add("unique_existing_U12_row",twelves.length===1);
 add("U12_actual_inner_T_zero",/\btheta=0\b/.test(twelves[0]));
 add("U12_following_cuts",["eta=0","theta=0","phi=1","ul=1","tl=0","rl=0"].every(x=>twelves[0].includes(x)));
 add("selected_equality_has_no_U12",rows.selected.every(row=>! /\bx=12\b/.test(row)));
 add("original_E8_supplier_not_misapplied",files["context/OriginalTwelveExitPublicHeader.txt"].includes("(hPrevious : e (p-1)=8)")&&!d.proof.includes("physical_mirrored_twelve_exit_bound"));
 add("no_new_local_table",!/^def .*Rows/m.test(s)&&s.includes(c.copied_p_column.after_twelve_point.trimEnd()));
 add("unchanged_scalar_exclusion",s.includes(c.copied_p_column.incoming_scalar_exclusion.trimEnd()));
 add("new_current_alias_balance",c.private_helpers.includes("x+back=4+10*low")&&c.private_helpers.includes("hRef hLowEquation hBalance"));
 add("both_current_E_aliases",c.private_helpers.includes("(e p=4 ∧ carry e (E-p)=0 ∧ carry e (p+1)=0) ∨")&&c.private_helpers.includes("(e p=13 ∧ carry e (E-p)=1 ∧ carry e (p+1)=1)"));
 for(const ep of [4,13])for(const beta of [0,1]){
  const back=ep===4?0:1,low=back,out=(ep+beta)%10,previous=8+9*beta;
  add("supplied_E_alias_"+ep+"_previous_back_"+beta,12+10*beta===out+previous+back&&Math.floor((ep+beta)/10)===low&&ep+back===4+10*low,{kind:"supplied substitution, no assignment search"});
 }
 add("following_points_reused",d.proof.includes("after_twelve_point u L q")&&d.proof.includes("after_three_point u L r"));
 add("original_scalar_called_from_actual_growth",c.private_helpers.includes("exact incoming_scalar_exclusion (e p)")&&c.private_helpers.includes("hAtBound hE1 hBack0 hBack1 hLow1 hRef hTwelve h1 h2"));
 add("E4_exact_next_exit",d.proof.includes("hAtFour : e p=4 → selected=p+1")&&d.proof.includes("hAtFour h4.1"));
 add("E13_both_exit_positions",c.definitions.MirroredPairedTwelveExitProfile.includes("(selected=p+1 ∨ selected=p+2)"));
 add("physical_terminal_retained",d.proof.startsWith("  refine ⟨hTerminal,?_⟩"));
 add("whole_paired_parent_retained",g.proof.includes("refine ⟨hOriginal,?_⟩")&&g.goal.includes("∃ n, MirroredPairedStop e u E L k selected n) ∧"));
 add("all_same_stop_witnesses",g.goal.includes("∀ n, MirroredPairedStop e u E L k selected n →"));
 add("complete_terminal_and_only_U12_strengthening",g.goal.includes("PairedTerminalProfile u L (k+2*n+1) selected ∧\n      (u (k+2*n+1)=12 →"));
 add("inherited_prefix_start_guard_explicit",g.arguments.includes("(hStart : start≤k+1)")&&g.proof.includes("paired_start_before_stop start k n hStart"));
 add("complete_same_selected_prefix_projection",g.proof.includes("hOriginal.1.2.2.2.2.2.2.2.2.2.2 r (Nat.le_trans hStartStop hr) hBefore"));
 add("public_proofs_no_omega",c.declarations.every(d=>!d.proof.includes("omega")));

 const delta=JSON.parse(files["history/PUBLIC_PROOF_SCOPING.json"]),inverse=JSON.parse(JSON.stringify(c));
 add("added_small_helpers_suffix",inverse.private_helpers.endsWith(delta.added_private_helpers));
 inverse.private_helpers=inverse.private_helpers.slice(0,-delta.added_private_helpers.length);
 for(const [from,to]of [...delta.physical].reverse()){if(inverse.declarations[0].proof.split(to).length!==2)throw Error("Inverse physical delta");inverse.declarations[0].proof=inverse.declarations[0].proof.replace(to,from);}
 for(const [from,to]of [...delta.paired].reverse()){if(inverse.declarations[1].proof.split(to).length!==2)throw Error("Inverse paired delta");inverse.declarations[1].proof=inverse.declarations[1].proof.replace(to,from);}
 add("pre_freeze_scope_delta_exact_inverse",build(inverse).source===files["history/PRE_FREEZE_DRAFT.lean.txt"]);
 add("public_types_and_audit_unchanged_by_scoping",build(inverse).audit===a);
 const ex=makePairedExpander(JSON.parse(files["context/PairedFirstExit.definitions.json"])),te=makeTerminalExpander(rows),ue=makeTwelveExpander(c.definitions.MirroredPairedTwelveExitProfile);
 const ea1=d.arguments.replace("PairedTerminalProfile u L p selected",te("u","L","p","selected")).replace("MirroredThirdRow u L r","("+ex.third("u","L")+") r");
 const eg1="    "+te("u","L","p","selected")+" ∧\n    "+ue("e","E","p","selected");
 const original=ex.selected("u","L","start","selected")+" ∧\n      ∃ n, "+ex.stop("e","u","E","L","k","selected","n");
 const ea2=g.arguments.replace("MirroredSelectedExit u L start selected ∧\n      ∃ n, MirroredPairedStop e u E L k selected n",original);
 const eg2="    ("+original+") ∧\n    ∀ n, "+ex.stop("e","u","E","L","k","selected","n")+" →\n      "+te("u","L","k+2*n+1","selected")+" ∧\n      (u (k+2*n+1)=12 →\n        "+ue("e","E","k+2*n+1","selected")+")";
 for(const [i,ea,eg]of [[0,ea1,eg1],[1,ea2,eg2]]){
  add("expanded_input_"+i,ea===c.declarations[i].expanded_arguments);
  add("expanded_output_"+i,eg===c.declarations[i].expanded_goal);
  add("complete_example_"+i,"example\n"+ea+" :\n"+eg+" := by\n  exact "+c.endpoints[i]+" "+c.declarations[i].call_arguments+"\n"===c.type_examples[i]);
 }
 add("no_unexpanded_full_types",c.declarations.every(d=>! /\b(?:Mirrored[A-Za-z]+|PairedTerminalProfile)\b/.test(d.expanded_arguments+d.expanded_goal)));
 add("full2_examples",(a.match(/^example$/gm)||[]).length===2);
 add("full2_axioms",(a.match(/^#print axioms /gm)||[]).length===2&&(s.match(/^#print axioms /gm)||[]).length===2);
 add("native_audit_renderer",m.audit_header+m.type_examples.join("\n")+"\n"+m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n"===a);
 add("trimmed_audit_renderer",m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n"===a);
 add("literal_two_imports",canon((s.match(/^import .+$/gm)||[]).map(x=>x.slice(7)))===canon(m.imports)&&m.imports.length===2);
 add("no_holes_custom_axioms",! /\b(?:sorry|admit)\b|^\s*axiom\s/m.test(s));
 add("source_only_status",m.status==="SOURCE_ONLY_UNCOMPILED");
 add("no_native_provider_ref_main",Object.values(p.execution).every(x=>x===0));
 return{schema:"p196-paired-twelve-author-static-checks-v1",status:"PASS_SOURCE_STATIC_ONLY",checks:checks.length,results:checks,source:pin(s),audit:pin(a),full_endpoints:2,argument_counts:[22,18],new_scalar_enumeration:false,native_executions:0};
}
