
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


function reviewZeroPreviousQFilter(packetText,foundationText) {
 const p=JSON.parse(packetText),checks=[],read=x=>typeof x==="string"?x:x.content;
 const pin=t=>{const b=utf8(t);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),exact=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const check=(name,ok)=>{if(!ok)throw Error(name);checks.push({name,status:"PASS"});};
 const file=n=>read(p.files[n]),s=file("ElevenFiveFourZeroPreviousQColumnFilter.lean.txt"),a=file("ImportedAudit.lean.txt");
 const m=JSON.parse(file("ENDPOINTS.json")),c=JSON.parse(file("SOURCE_CONSTRUCTION.json"));
 const ppText=file("provenance/PHYSICAL_SOURCE_PACKET.json"),prText=file("provenance/PHYSICAL_SOURCE_REVIEW.json"),pp=JSON.parse(ppText),pr=JSON.parse(prText);
 const ps=read(pp.files["ElevenFiveFourFiveNextPhysical.lean.txt"]),endpoint=c.module+"."+c.endpoint_short;
 check("exact immutable filter packet",same(pin(packetText),{bytes:111157,sha256:"b33f52b4551a4c16dbcffd31e5abf24283e74b0f0c856bea53cc67d2c1b726b0",git_blob:"766d9b7bbbed4254ea7523bc344395d032c3a2b0"}));
 check("complete nine-file source package",Object.keys(p.files).length===9);
 for(const[n,f]of Object.entries(p.files))check("raw identity "+n,exact(pin(read(f)),f));
 check("complete file inventory agrees",p.file_inventory.length===9&&p.file_inventory.every(f=>p.files[f.path]&&exact(pin(read(p.files[f.path])),f)));
 check("exact helper-source packet",same(pin(ppText),{bytes:38313,sha256:"62d8fe87edd2caedc63427c2fff5058503a7f86da458785462f199a93846a674",git_blob:"ba42a1e53420e14f51397cd327c46dfe5ec82965"}));
 check("exact helper-source independent review",same(pin(prText),{bytes:20278,sha256:"4c198f77838aba0c55fc723aef214f8ff48e1d094ec91f9d94a8a74cbff0e3e0",git_blob:"9302912a15cdcfbe3b43f45f7a138abdf7c64815"})&&exact(pr.source,pin(ps)));
 check("prior helper source remains unaccepted semantic dependency",p.copied_helpers.source_module_is_not_imported===true&&p.copied_helpers.source_module_is_not_claimed_accepted===true);
 const helpers=ps.slice(ps.indexOf("private theorem back_equation"),ps.indexOf("theorem physical_five_tail_nine_rows"));
 check("all three helper declarations copied byte-exact including separators",helpers===c.helpers&&exact(pin(helpers),p.copied_helpers.helper_block));
 check("exact accepted Foundation source",same(pin(foundationText),{bytes:218799,sha256:"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57",git_blob:"8a865176625283648a8a20dd2411ed77670eb0a2"}));
 const decl=(text,name)=>{const x=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(text);if(!x)throw Error("Missing declaration "+name);const rest=text.slice(x.index),k=rest.slice(1).search(/\n(?:(?:private )?(?:theorem|def) |end |#print)/);return(k<0?rest:rest.slice(0,k+1)).trimEnd();};
 const api={
 folded_carry_transition:["(hi : i < L)","carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
 next_column_overflow_interior:["(hi0 : 0 < i) (hi : i < L)","(hc : carry q L = 1)","q i + q (i - 1) + carry q i + carry q (L - i)"],
 next_column_no_overflow:["(hc : carry q L = 0)","nextColumns q L i"],
 column_equation:["output q i + 10 * carry q (i + 1) = q i + carry q i"],
 carry_bounded:["∀ i, i ≤ L → carry q i ≤ 1"],
 admissible_next:["Admissible (nextWidth q L) (nextColumns q L)"],
 nextWidth:["if carry q L = 0 then L else L + 1"],
 output:["(q i + carry q i) % 10"]};
 for(const[n,terms]of Object.entries(api))check("Foundation API "+n,terms.every(t=>decl(foundationText,n).includes(t)));
 const rebuilt=c.header+c.helpers+c.arithmetic_helpers+"theorem "+c.endpoint_short+"\n"+c.public_type+c.proof+"\nend "+c.module+"\n\n#print axioms "+endpoint+"\n";
 check("complete source from literal construction",rebuilt===s);
 check("source and audit descriptor authority",exact(pin(s),p.source)&&exact(pin(s),m.source)&&exact(pin(a),p.audit)&&exact(pin(a),m.audit));
 check("one Foundation import and exact public endpoint",same(s.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"])&&same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[c.endpoint_short]));
 check("six private declarations exact",same([...s.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["back_equation","growth_identity","nongrowth_equation","zero_previous_growth_bad_image","s_three_or_eight_forces_large_w","ten_values_of_bound_and_exclusions"]));
 const publicDecl=decl(s,c.endpoint_short),h=publicDecl.slice(0,publicDecl.indexOf(" := by\n"));
 check("entire public header bound to metadata",h===m.public_declaration_header&&h==="theorem "+c.endpoint_short+"\n"+m.full_public_type&&m.full_public_type===c.public_type);
 const args="q L r hq hr0 hrL hQg hS0 hZ0 hPrevious hQL hPreviousBack hSL hZL hQBound hSmall";
 const example="example\n"+c.public_type+" :=\n  "+endpoint+"\n    "+args+"\n";
 check("full imported example independently reconstructed",m.type_examples.length===1&&m.type_examples[0]===example);
 const auditHeader="import "+c.module+"\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\n";
 check("exact audit header and endpoint labels",m.audit_header===auditHeader&&same(m.endpoints,[endpoint])&&same(p.endpoints,[endpoint])&&p.module===c.module);
 check("batched full audit renderer",a===auditHeader+example+"\n#print axioms "+endpoint+"\n");
 check("canonical separated audit renderer",a===auditHeader+example.trimEnd()+"\n\n#print axioms "+endpoint+"\n");
 check("source and audit print same complete endpoint",same(s.match(/^#print axioms .+$/gm),["#print axioms "+endpoint])&&same(a.match(/^#print axioms .+$/gm),["#print axioms "+endpoint]));
 check("source guard and unchanged fixed options",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra|elab|macro|run_tac)\b|#eval|set_option linter\./.test(s)&&s.includes("set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000"));


 const premises=[
 "(q : Nat → Nat) (L r : Nat)","(hq : Admissible L q) (hr0 : 0<r) (hrL : r<L)",
 "(hQg : carry q L=1)","(hS0 : carry (nextColumns q L) (L+1)=0)",
 "(hZ0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)",
 "(hPrevious : q (r-1)=0) (hQL : carry q r=0)","(hPreviousBack : carry q (L-(r-1))=0)",
 "(hSL : carry (nextColumns q L) r=0)","(hZL : carry (nextColumns (nextColumns q L) (L+1)) r=1)",
 "(hQBound : q r≤12)","(hSmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) r≤9)"
 ];
 for(const t of premises)check("literal actual public premise "+t,c.public_type.includes(t));
 check("no public inner bits or selected replacement",!/\b(?:xi|beta|zeta|ds|bs|dz|bz)\b/.test(c.public_type)&&!c.public_type.includes("∃"));
 check("no added successor room or center premise",!c.public_type.includes("r+1<L")&&!c.public_type.includes("/2"));
 const cover=[0,1,2,4,5,6,7,9,10,11],conclusion=c.public_type.slice(c.public_type.lastIndexOf(" :\n")+3);
 check("literal ten-value conclusion",same([...conclusion.matchAll(/q r=(\d+)/g)].map(x=>Number(x[1])),cover)&&same(m.necessary_cover,cover)&&same(m.excluded_values,[3,8,12]));
 const proofChecks=[
 ["three actual rows at correct widths",["let S := nextColumns q L","let Z := nextColumns S (L+1)","let W := nextColumns Z (L+1)"]],
 ["all actual inner carry locations",["let xi := carry q (L-(r+1))","let beta := carry S (L+1-(r+1))","let zeta := carry Z (L+1-(r+1))"]],
 ["typed aliases before width use",["change carry S (L+1)=0 at hS0","change carry Z (L+1)=0 at hZ0","change carry S r=0 at hSL","change carry Z r=1 at hZL","change W r≤9 at hSmall"]],
 ["successor admissibility at L+1",["simpa [nextWidth,hQg] using NormalizationBridge.admissible_next q L hq","simpa [nextWidth,hS0] using NormalizationBridge.admissible_next S (L+1) hSAdm"]],
 ["actual bit bounds",["carry_bounded q L hq.2.2.1","carry_bounded S (L+1) hSAdm.2.2.1","carry_bounded Z (L+1) hZAdm.2.2.1"]],
 ["Q growth image with previous actual zero",["growth_identity q L r hq hQg hr0 hrL","S r=q r%10+(q r+xi)/10","[hPreviousBack,hPrevious,Nat.mul_zero,Nat.add_zero,hQOutputEq,hQBack]"]],
 ["S low and reflected recurrences",["carry S (r+1)=S r/10","carry S (L+1-r)=(S r+beta)/10"]],
 ["first exact nongrowth balance",["Z r+10*(carry S (r+1)+carry S (L+1-r))=2*S r+beta","nongrowth_equation S (L+1) r hSAdm hrS hS0"]],
 ["Z low and reflected recurrences",["carry Z (r+1)=(Z r+1)/10","carry Z (L+1-r)=(Z r+zeta)/10"]],
 ["second exact nongrowth balance",["W r+10*(carry Z (r+1)+carry Z (L+1-r))=2*Z r+1+zeta","nongrowth_equation Z (L+1) r hZAdm hrS hZ0"]],
 ["large W contradiction uses actual field",["(by decide : ¬((13 : Nat)≤9)) (Nat.le_trans hWLarge hSmall)","exact ten_values_of_bound_and_exclusions (q r) hQBound hNot"]]
 ];
 for(const[name,terms]of proofChecks)check(name,terms.every(x=>c.proof.includes(x)));
 check("S image helper splits exactly3,8,12",decl(s,"zero_previous_growth_bad_image").includes("(hx : x=3 ∨ x=8 ∨ x=12)")&&decl(s,"zero_previous_growth_bad_image").includes("rcases hx with rfl | rfl | rfl"));
 check("large W helper keeps both S images and all scalar carry equations",["(hs : s=3 ∨ s=8)","(hds : ds=s/10) (hbs : bs=(s+beta)/10)","(hdz : dz=(z+1)/10) (hbz : bz=(z+zeta)/10)","13≤w := by"].every(x=>decl(s,"s_three_or_eight_forces_large_w").includes(x)));
 check("both Z ranges retained",s.includes("have hzRange : 6≤z ∧ z≤7")&&s.includes("have hzRange : 16≤z ∧ z≤17"));
 for(const[x,image]of [[3,3],[8,8],[12,3]])check("constant Q-to-S quotient interval "+x,Math.floor(x/10)===Math.floor((x+1)/10)&&x%10+Math.floor(x/10)===image);
 for(const[zlo,zhi,d]of [[6,7,0],[16,17,1]])check("fixed Z interval gives equal quotients and W lower13 "+zlo,Math.floor((zlo+1)/10)===d&&Math.floor((zhi+1)/10)===d&&Math.floor(zlo/10)===d&&Math.floor((zhi+1)/10)===d&&2*zlo+1-20*d===13);
 for(const[label,text]of [["source",s],["audit",a]]){const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};let ok=true;for(const ch of text){if("([{⟨".includes(ch))stack.push(ch);else if(")]}⟩".includes(ch)&&stack.pop()!==pairs[ch])ok=false;}check(label+" balanced delimiters",ok&&!stack.length);check(label+" single terminal LF",text.endsWith("\n")&&!text.endsWith("\n\n"));}
 const authorCode=file("AUTHOR_STATIC_CHECKS.js"),author=new Function(authorCode+"\nreturn verifyZeroPreviousQFilter;")()(p);
 const authorRecorded=JSON.parse(file("AUTHOR_STATIC_CHECKS.json")),authorExecution=authorRecorded.executed_program; delete authorRecorded.executed_program;
 check("inspected portable author78 checks reproduce record and separate execution descriptor",same(author,authorRecorded)&&author.check_count===78&&exact(pin(authorCode),authorExecution)&&authorExecution.created===true&&authorExecution.full_readback_exact===true);
 check("execution declarations keep all old/new native and provider/ref zero",Object.values(p.execution).every(x=>x===0)&&p.semantic_imports.length===1&&p.semantic_imports[0]==="P196.Foundations.LychrelDigitSums");


 const findings=[
 {id:"M01",finding:"The only semantic import is accepted Foundation. The three copied physical helpers are included literally; their source wrapper is neither imported nor relabeled accepted."},
 {id:"M02",finding:"The public statement keeps one actual admissible q and the same interior r, with0<r<L. There is no new r+1<L, center, free-bit or existential-row premise."},
 {id:"M03",finding:"Q grows at widthL. S and Z are the actual successive rows at widthL+1 with terminal carry0; W is their next row at that same width. All clocks and low-carry hypotheses are explicitly normalized to local aliases."},
 {id:"M04",finding:"The actual inner carries xi, beta and zeta are at L-(r+1), L+1-(r+1), L+1-(r+1), respectively. Their <=1 bounds follow from the correct admissible row and actual width."},
 {id:"M05",finding:"The growth identity uses r>0 and r<L. Previous Q0, previous reflected carry0 and current Q-low0 yield S_r=Q_r%10+(Q_r+xi)/10, preserving the delayed previous-column term correctly."},
 {id:"M06",finding:"For Q3 and Q8 the reflected quotient is0 for both bounded xi values; for Q12 it is1. Their S images are exactly3,8,3. No other Q value is excluded by this helper."},
 {id:"M07",finding:"S-low0 gives dS=S/10. The actual reflected S recurrence gives bS=(S+beta)/10. Its nongrowth equation is Z+10(dS+bS)=2S+beta at the same r."},
 {id:"M08",finding:"If S3 then both S carries vanish and6<=Z<=7. If S8 they also vanish and16<=Z<=17. Both wrap regimes are retained."},
 {id:"M09",finding:"Z-low1 gives dZ=(Z+1)/10; its reflected carry is bZ=(Z+zeta)/10. The actual second nongrowth balance is W+10(dZ+bZ)=2Z+1+zeta."},
 {id:"M10",finding:"On Z6..7 both Z quotients vanish, so W>=13. On Z16..17 both are1, so W+20>=33 and again W>=13. The high-Z branch does not lose its two carry contributions."},
 {id:"M11",finding:"The contradiction uses the supplied SAME actual W_r<=9. It does not replace W with a coefficient witness or assume a new terminal width."},
 {id:"M12",finding:"Removing only3,8,12 from the explicit q_r<=12 premise gives the ten literal values0,1,2,4,5,6,7,9,10,11. This is a necessary cover; existence or sufficiency of any row is not asserted."},
 {id:"M13",finding:"At the boundary r=L-1, all forward and reflected carry locations remain within their actual row widths. The proof does not need the stronger r+1<L premise."},
 {id:"M14",finding:"The exact Foundation APIs support all helper uses: nongrowth at L+1, growth at L with positive interior index, and the reflected L-1-r to L-(r+1) normalization."},
 {id:"M15",finding:"The small scalar proofs retain explicit quotient normalization for the forbidden Q values and both Z ranges. The final finite Nat cover uses only its bound and the three excluded equalities."},
 {id:"M16",finding:"The full imported type is independently rebuilt from the entire public declaration. Both audit renderers and the exact same-argument call reproduce all1200 bytes without an opaque predicate."},
 {id:"M17",finding:"The author78 pure-JavaScript record reproduces exactly. The independent checks use only fixed interval endpoints, not an assignment or orbit search; no Lean/compiler/checker or original provider call occurs."},
 {id:"M18",finding:"No source correction is requested. This verdict covers source/API/math and exact packaging; native elaboration, replay, full audit execution and Root acceptance remain separate."}
 ];
 return {
 schema:"p196-support-zero-previous-q-filter-independent-review-v1",status:"PASS_SOURCE_API_FULL1_NATIVE_PENDING",
 reviewer:"/root/support_witness_lean",source_author:"/root/verification_route",
 packet:pin(packetText),module:c.module,endpoints:[endpoint],source:pin(s),audit:pin(a),
 full_public_header:h,full_imported_type:example,cover,excluded_values:[3,8,12],
 helper_provenance:{packet:pin(ppText),independent_review:pin(prText),source:pin(ps),block:pin(helpers),semantic_import:false,accepted_dependency_claim:false},
 foundation_source:pin(foundationText),check_count:checks.length,checks,mathematical_finding_count:findings.length,mathematical_findings:findings,
 author_checks_reproduced:author.check_count,source_changed:false,changes_requested:[],
 execution:{pure_javascript_review:1,inspected_author_javascript:1,host:0,lean:0,checker:0,old_native:0,provider_original_acquisitions:0,ref_mutations:0,new_assignment_searches:0},
 limitations:["Conditional source/API/math review, not canonical native acceptance or a full-word occurrence result.","Original providers and accepted objects were not reacquired or executed.","The source helper wrapper is exact provenance only; Foundation remains the sole semantic import."]
 };
}
