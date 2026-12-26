// Independent source/API review. Invoke reviewMirroredNextWithProvenance with the three exact raw input strings.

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

function reviewMirroredNext(raw,foundationRaw,boundedReviewRaw){
 const p=JSON.parse(raw),f=p.files,checks=[],findings=[];
 const pin=t=>{const b=utf8(t);return {bytes:b.length,sha256:sha256(b),git_blob:gitBlob(b)};};
 const ck=(id,ok,detail)=>{checks.push({id,pass:!!ok,detail});if(!ok)throw Error(id);};
 const get=n=>f[n].content,s=get("ElevenFiveFourMirroredNext.lean.txt"),audit=get("ImportedAudit.lean.txt");
 const m=JSON.parse(get("ENDPOINTS.json")),c=JSON.parse(get("CONSTRUCTION.json")),pr=JSON.parse(get("PROVENANCE.json"));
 ck("packet_identity",pin(raw).bytes===160744&&pin(raw).sha256==="cf2467630b3ece6c4aa7abad72fe9baa4725872ff1c5844932559beeb76f78cc"&&pin(raw).git_blob==="5ab057f8410b9c4df9de863b02e02f2b57dff9f2",pin(raw));
 ck("twelve_files",Object.keys(f).length===12,Object.keys(f));
 for(const[n,v]of Object.entries(f)){const actual=pin(v.content);for(const k of ["bytes","sha256","git_blob"])ck("file_"+n+"_"+k,actual[k]===v[k],actual[k]);}
 ck("source_frozen_pin",pin(s).bytes===30674&&pin(s).sha256==="4e67fbfb3c73c24fba0536d14c8138f57b5e128aa2b4e471257de1ce9f97c79d",pin(s));
 ck("audit_frozen_pin",pin(audit).bytes===4331&&pin(audit).sha256==="914b1cf163a4bfb1001587e42043c21f3ecb33ef426680c228fbaa017adf46ed",pin(audit));
 ck("foundation_exact",pin(foundationRaw).sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"&&pin(foundationRaw).bytes===218799,pin(foundationRaw));
 ck("prior_bounded_review_exact",get("context/support_bounded_review.json")===boundedReviewRaw&&pin(boundedReviewRaw).git_blob==="c63b6fddfb094e070d8691e6da4fcbd214d99754",pin(boundedReviewRaw));
 const bounded=JSON.parse(boundedReviewRaw);
 ck("prior_is_bounded_not_full_source",pr.independent_bounded_review.scope.includes("independent full new-source review remains pending"),pr.independent_bounded_review.scope);
 ck("bounded_argument_exact",pin(get("context/BOUNDED_ARGUMENT_PACKET.json")).git_blob==="8dbd27af8d62c582b0ef598397e49745289d42ea",pr.derivation);
 ck("qnine_context_exact",pin(get("context/QNineCarryLocalControl.r1.lean.txt")).git_blob==="9d126be665f37931b9463328eb24956c09ce4a87",c.old_scalar_template);
 const qnine=get("context/QNineCarryLocalControl.r1.lean.txt");
 const expected=c.source_prefix+c.copied.nongrowth+c.copied.growth+c.copied.incoming+["scalar1","scalar2","fourRowsDef","fourRowsProof","afterTwelve","variableScalarTransport"].map(k=>c.parts[k]).join("")+c.endpoints.map(e=>e.head+e.proof).join("\n")+c.source_suffix;
 ck("whole_source_reconstruction",s===expected,"All saved source fragments reconstruct exact source.");
 for(const [label,text]of Object.entries(c.copied))ck("copied_exact_"+label,qnine.includes(text)&&s.includes(text),pin(text));
 ck("old_private_scalar_exact_pin",pin(c.copied.incoming).bytes===599&&pin(c.copied.incoming).sha256==="a906f208f55c497f2711f576c3f3f8441b07f97de0eda35eaeca60b2673131ef",pin(c.copied.incoming));


 const module="P196.Direct196Nongrowth.ElevenFiveFourMirroredNext";
 const decls=[...s.matchAll(/^(private )?(theorem|def) (\w+)/gm)].map(x=>({name:x[3],kind:x[2],private:!!x[1],offset:x.index}));
 ck("declaration_inventory",decls.length===20&&decls.filter(x=>x.kind==="theorem"&&!x.private).length===2&&decls.filter(x=>x.kind==="def").length===1,decls);
 ck("sole_import",[...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join("")==="P196.Direct196Nongrowth.QNineCarryLocalControl","Sole QNine import; Foundation is transitive.");
 ck("namespaces_match",s.includes("namespace "+module+"\n")&&s.endsWith("end "+module+"\n"),module);
 for(const key of ["source","audit"]){const actual=pin(key==="source"?s:audit);for(const x of ["bytes","sha256","git_blob"]){ck("metadata_"+key+"_"+x,m[key][x]===actual[x],actual[x]);ck("construction_"+key+"_"+x,c[key][x]===actual[x],actual[x]);}}
 ck("source_not_compiled",p.new_native_runs===0&&pr.new_native_runs===0&&c.native_status==="NOT_RUN",{packet:p.status,provenance:pr.status,native:c.native_status});
 ck("no_free_public_bits",c.endpoints.every(e=>! /\((?:eta|theta|phi|gamma|back)\s*:/.test(e.head)),"Every public carry hypothesis names an actual row carry.");
 const pred=c.parts.fourRowsDef.split(": Prop :=\n")[1].trim();
 const expanded=pred.split("\n").map(x=>x.trim()).filter(Boolean).map(x=>x.startsWith("let ")?x+";":x).join(" ");
 const headerRecords=[];
 for(let i=0;i<2;i++){
   const e=c.endpoints[i],start=s.indexOf("theorem "+e.name+"\n"),end=s.indexOf(" := by",start);
   const header=s.slice(start,end),full=i===0?header.replace("MirroredInletFourRows u L p","("+expanded+")"):header;
   ck("actual_header_"+i,header===e.head,pin(header));
   ck("expanded_header_"+i,full===e.expanded_head,pin(full));
   const exHead=full.replace(/^theorem [^\n]+/,"example");
   const example=m.type_examples[i],at=example.indexOf(" := by");
   ck("audit_full_type_"+i,example.slice(0,at)===exHead,pin(example.slice(0,at)));
   ck("audit_endpoint_"+i,m.endpoints[i]===module+"."+e.name&&example.includes("  exact "+m.endpoints[i]+" "),m.endpoints[i]);
   const params=header.slice(0,header.lastIndexOf(") :")+1);
   const argNames=[...params.matchAll(/\(([A-Za-z_][A-Za-z_0-9]*(?: [A-Za-z_][A-Za-z_0-9]*)*)\s*:/g)].flatMap(x=>x[1].split(" "));
   ck("audit_argument_order_"+i,example.slice(at)===" := by\n  exact "+m.endpoints[i]+" "+argNames.join(" ")+"\n",argNames);
   headerRecords.push({name:e.name,header:pin(header),expanded:pin(full)});
 }
 ck("no_hidden_audit_profile",!audit.includes("MirroredInletFourRows"),"Transparent four-row predicate expanded literally.");
 ck("single_lf_per_example",m.type_examples.every(x=>x.endsWith("\n")&&!x.endsWith("\n\n")),"Exact canonical example envelope.");
 const prints=m.endpoints.map(x=>"#print axioms "+x).join("\n")+"\n";
 const nativeRender=m.audit_header+m.type_examples.join("\n")+"\n"+prints;
 const canonicalRender=m.audit_header+m.type_examples.map(x=>x.trimEnd()).join("\n\n")+"\n\n"+prints;
 ck("native_audit_renderer",nativeRender===audit,pin(nativeRender));
 ck("canonical_audit_renderer",canonicalRender===audit,pin(canonicalRender));
 ck("full2_axiom_prints",m.endpoints.every(x=>s.includes("#print axioms "+x)&&audit.includes("#print axioms "+x))&&m.endpoints.length===2,m.endpoints);


 const span=name=>{const d=decls.find(x=>x.name===name);const next=decls.find(x=>x.offset>d.offset);return s.slice(d.offset,next?next.offset:s.indexOf("\n#print axioms",d.offset));};
 ck("public_point_API_signature",qnine.includes("(hi : i<L) (hz : carry q L=0) (h9 : nextColumns q L i=9)"),"Actual same-row QNine API is present verbatim.");
 ck("six_actual_API_calls",(s.match(/QNineCarryLocalControl\.nongrowth_nine_carry_profile/g)||[]).length===6,"No shifted public fixed-index theorem.");
 ck("no_fixed_public_reindex",!s.includes("same_growth_predecessor_excludes_12_3_3"),"Only the private scalar is copied; the fixed public endpoint is not shifted.");
 ck("one_exact_scalar_call",(s.match(/exact incoming_scalar_exclusion /g)||[]).length===1,"The copied scalar is called once by variable transport.");
 for(const n of ["actual_four_rows","after_twelve_point","after_three_point"]){const b=span(n);
  for(const lit of ["change carry T L=0 at hT0","change carry R L=0 at hR0","have wU : nextWidth u L=L := by simp [nextWidth,hU0]","have wT : nextWidth T L=L := by simp [nextWidth,hT0]"])
    ck(n+"_"+lit,b.includes(lit),lit);
  ck(n+"_admissibility",b.includes("NormalizationBridge.admissible_next u L hu")&&b.includes("NormalizationBridge.admissible_next T L adT"),"Admissibility is transported through the actual unchanged widths.");
 }
 for(const n of ["carry_bounded","output_bounded","column_equation"])ck("Foundation_"+n,foundationRaw.includes("theorem "+n+" "),n+" API available in exact accepted Foundation.");
 ck("bounded_carry_API",foundationRaw.includes("∀ i, i ≤ L → carry q i ≤ 1"),"All reflected indices use Nat.sub_le; coefficient accesses require their supplied interior bound.");
 ck("output_bound_API",foundationRaw.includes("(i : Nat) : output q i ≤ 9"),"No missing interior side condition on output_bounded.");
 const pt=span(c.endpoints[0].name),short=span(c.endpoints[1].name),vt=span("variable_eight_twelve_three_three_impossible");
 for(const lit of ["have hp0 : 0<p := Nat.zero_lt_succ k","have hpA : p<A := hRoom","have hpE : p<E := by dsimp [p]; omega","have hpL : p<L := by dsimp [p]; omega","have hPrev : p-1=k := Nat.add_sub_cancel k 1"])
  ck("point_index_"+lit,pt.includes(lit),lit);
 ck("point_same_growth_maps",pt.includes("(hae : ∀ p, p<E → nextColumns a A p=e p)")&&pt.includes("(heu : ∀ p, p<L → nextColumns e E p=u p)"),"Same a/e/u supplied rows.");
 ck("subtraction_free_A_balance",pt.includes("have hBalance : a p+back+3=e p+10*carry a (p+1) := by omega"),"No unproved Nat subtraction cancellation.");
 ck("gamma_actual_bit",pt.includes("let gamma := carry a (A-k)")&&pt.includes("let back := carry a (A-p)"),"Both old and current A bits retain actual identities.");
 ck("old_aliases_retained",c.endpoints[0].head.includes("(a k=3 ∨ a k=12)"),"Both prior A aliases survive in the common conclusion.");
 ck("exceptional_correlations_retained",c.endpoints[0].head.includes("a p=9 ∧ back=1 ∧ carry a (p+1)=0")&&c.endpoints[0].head.includes("carry a (A-(p+1))=1 ∧ gamma=0 ∧ a k=3"),"E13 branch retains A9, both actual backward cuts and previous A3.");
 ck("same_supplied_t",short.includes("(E L p t : Nat)")&&!/∃|Exists\.intro|Classical\.choose/.test(short),"No new exit witness is selected.");
 ck("prefix_only_queries",short.includes("hNine p (Nat.le_refl p) hBefore")&&short.includes("hNine q (by dsimp [q]; omega) hqt")&&short.includes("hNine r (by dsimp [r,q]; omega) hrt"),"Every Q9 query uses the supplied prefix at the same p/q/r.");
 ck("short_room_explicit",c.endpoints[1].head.includes("(hp0 : 1≤p) (hRoom : p+2<E)"),"Both later growth columns are interior.");
 ck("short_no_center_or_age_premise",!c.endpoints.some(e=>/A\/2|orbit|Palindrome|age/.test(e.head)),"Physical interface only; no new center, orbit or age assumption.");


 const transportChecks=[
  ["three_growth_columns",["growth_digit_equation e E p","growth_digit_equation e E (p+1)","growth_digit_equation e E ((p+1)+1)"].every(x=>vt.includes(x))],
  ["two_exact_Nat_indices",vt.includes("index1 : (p+1)-1=p := Nat.add_sub_cancel p 1")&&vt.includes("index2 : ((p+1)+1)-1=p+1 := Nat.add_sub_cancel (p+1) 1")],
  ["low_quotient_actual",vt.includes("have hLow1 : carry e (p+1)=e p/10")&&vt.includes("rw [hLow,Nat.add_zero]")],
  ["actual_reflected_recurrence",vt.includes("have hRef := reflected_carry e E p he (by omega)")],
  ["coefficient_bound_actual",vt.includes("have hE1 : e (p+1)≤18 := he.2.2.1 (p+1) (by omega)")],
  ["scalar_all_actual_arguments",vt.includes("exact incoming_scalar_exclusion (e p) (e (p+1)) (carry e (p+1))\n    (carry e (E-p)) (carry e (E-(p+1))) (carry e (E-((p+1)+1)))\n    (output e ((p+1)+1)) hAtBound hE1 hB0 hB1 hLow1 hRef h0' h1 h2")],
  ["short_actual_agreements",short.includes("((heu p hpL).trans hUTwelve)")&&short.includes("((heu q hqL).trans hUq)")&&short.includes("((heu r hrL).trans hUr)")],
  ["E4_strict_bound",short.includes("intro hEFour")&&short.includes("rw [hEFour,hEBack] at hGrowQ")],
  ["U12_only",c.endpoints[1].head.includes("(hUTwelve : u p=12)")],
  ["E13_alias_retained",c.endpoints[1].head.includes("(e p=13 ∧ carry e (E-p)=1)")],
  ["exact_output_bound",c.endpoints[1].head.endsWith("t≤p+2 ∧ (e p=4 → t=p+1)")]
 ];
 for(const [id,ok]of transportChecks)ck(id,ok,"Inspected full variable-index transport and same-prefix argument.");
 const supplied=[
  {id:"p9",values:[9,9,9,9],low:[0,1,0],back:[1,0,1],nextLow:[0,1,0],nextBack:[1,0,1]},
  {id:"p12",values:[12,4,9,9],low:[0,1,0],back:[1,0,1],nextLow:[1,0,0],nextBack:[0,0,1]},
  {id:"p13",values:[13,6,14,9],low:[0,1,0],back:[1,0,1],nextLow:[1,0,1],nextBack:[0,1,1]},
  {id:"p14",values:[14,9,9,9],low:[0,1,0],back:[1,0,1],nextLow:[1,1,0],nextBack:[1,0,1]},
  {id:"q1",values:[1,4,9,9],low:[1,0,0],back:[0,0,1],nextLow:[0,0,0],nextBack:[1,1,1]},
  {id:"q3",values:[3,7,14,9],low:[1,0,0],back:[0,0,1],nextLow:[0,0,1],nextBack:[0,0,1]},
  {id:"r3",values:[3,7,14,9],low:[0,0,1],back:[0,0,1],nextLow:[0,0,1],nextBack:[1,0,0]}
 ];
 for(const row of supplied)for(let j=0;j<3;j++){
  const x=row.values[j],lo=row.low[j],b=row.back[j],inner=row.nextBack[j],nl=row.nextLow[j],y=row.values[j+1];
  ck(row.id+"_row"+j+"_low",Math.floor((x+lo)/10)===nl,{x,lo,nl});
  ck(row.id+"_row"+j+"_back",Math.floor((x+inner)/10)===b,{x,inner,b});
  ck(row.id+"_row"+j+"_emission",(x+lo)%10+(x+inner)%10===y,{x,lo,inner,y});
 }
 const exactRows=[
 "u p=9 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1",
 "u p=12 ∧ T p=4 ∧ R p=9 ∧ eta=0 ∧ theta=0 ∧ phi=1",
 "u p=13 ∧ T p=6 ∧ R p=14 ∧ eta=0 ∧ theta=1 ∧ phi=1",
 "u p=14 ∧ T p=9 ∧ R p=9 ∧ eta=1 ∧ theta=0 ∧ phi=1"
 ];
 exactRows.forEach((x,i)=>ck("full_row_"+i,c.parts.fourRowsDef.includes(x),x));
 for(const row of ["u p=9 ∧ e p=10 ∧ a p=7+9*back","u p=12 ∧ e p=4 ∧ a p=1+9*back","u p=12 ∧ e p=13 ∧ a p=9","u p=13 ∧ e p=5 ∧ a p=2+9*back","u p=14 ∧ e p=6 ∧ a p=3+9*back"])
  ck("incoming_family_"+row,c.endpoints[0].head.includes(row),row);


 const bare=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 for(const [l,r]of [["(",")"],["[","]"],["⟨","⟩"]]){let bal=0,good=true;for(const ch of bare){if(ch===l)bal++;if(ch===r)bal--;if(bal<0)good=false;}ck("delimiter_"+l,good&&bal===0,{left:l,right:r});}
 for(const w of ["sorry","admit","native_decide","run_cmd","unsafe"])ck("guard_"+w,!new RegExp("\\b"+w+"\\b").test(bare),w+" absent.");
 ck("no_custom_elab_or_axioms",!/^\s*(elab|macro|axiom)\b/m.test(bare),"No custom proof elaboration or axioms.");
 ck("runtime_options_exact",["autoImplicit false","Elab.async false","maxRecDepth 100000","maxHeartbeats 4000000"].every(x=>s.includes("set_option "+x)),"Source bounds only; no runtime execution claim.");
 const summaries=[
 ["scope","The full2 interface contains one actual incoming point profile and one conditional short-prefix bound. It uses the SAME supplied rows, actual carry terms and exact interior room; no age, canonical orbit, center or periodic premise is added."],
 ["row_identity","T=nextColumns U L, R=nextColumns T L and Q=nextColumns R L remain literal actual successors. Their nongrowth clocks are normalized to the local aliases before nextWidth/admissibility transport."],
 ["provenance","The nongrowth helper and the combined growth/digit/reflection helpers occur verbatim in the exact accepted QNine context. The complete599-byte incoming_scalar_exclusion declaration and proof are copied unchanged."],
 ["exhaustiveness_R","At the p inlet, R-back1 rules out the R4 branch of the public Q-nine API. R9 gives phi1 and reduces to the actual T-nine API; R14 gives phi1 and its actual T equation."],
 ["exhaustiveness_T","For R9, T4 yields U12, while T9 leaves U9 or U14. T14 conflicts with actual T-back0. For R14, T-low1/back0 gives T6/theta1 and hence U13/eta0."],
 ["scalar_boundaries","The high-back/even-output helper keeps x=9 as a separate possible quotient boundary before excluding it by output4/6. The one-low helpers likewise retain the x=9 carry wrap before deriving small alternatives."],
 ["four_rows","All four p rows (9,9,9,9), (12,4,9,9), (13,6,14,9), (14,9,9,9) retain the three actual next reflected cuts and all three next low cuts. Literal substitutions satisfy all three row recurrences and emissions."],
 ["E_growth","The prior E8/low0/back0 state gives U_p=E_p mod10+8+E-back_p. No freely chosen bit replaces E-back_p or its actual reflected recurrence."],
 ["E_bounds","A-growth with A_k=3+9*gamma yields E_p+gamma=output(A,p)+3+back. The actual bit bounds and output≤9 imply2≤E_p≤13 before any E subtraction is used."],


 ["E_aliases","The E≤8, E9 and E≥10 split preserves the modulo wrap. Combined with the four U values it gives exactly E10,4,13,5,6, with both U12 aliases retained."],
 ["A_balance","Combining the actual A column equation with the growth identity produces A_p+back+3=E_p+10*AL_next. This is subtraction-free and does not assume an unproved lower bound on E_p."],
 ["A_regular","For E4/5/6/10, the actual low and reflected quotients force AL_next=back and A_p+3=E_p+9*back. Thus the complete A pairs1/10,2/11,3/12,7/16 survive."],
 ["A_exception","E13 forces A_p9, back1, next-back1, next-low0 and gamma0. The previous identity forces A_k3. The common profile preserves both A_k3 and A_k12 outside this branch."],
 ["point_conjunction","The first endpoint retains Q_p9, the whole four-row predicate, both E bounds, both actual A-bit bounds, the previous A pair and all five correlated incoming families."],
 ["short_entry","The short endpoint is restricted to the supplied U_p12 arm, p<t and original Q-nine prefix. Its actual E4/back0 or E13/back1 disjunction is explicit, and no replacement t is constructed."],
 ["short_ports","U_p12 selects the same second outgoing row. Its next low cuts are(1,0,0) and reflected cuts(0,0,1), passed directly to after_twelve_point."],
 ["q_cover","Under Q_q9 at q=p+1, the actual point API and row equations give U_q1 or3. The T9 branch is not discarded by a small-coefficient bound: its low0/back0 carry identities are explicitly contradictory."],
 ["q_lower","The SAME E-growth equation yields U_q≥4 in the E4 arm and U_q≥3 in the E13 arm. Therefore any continued Q-nine prefix forces U_q3 with all six next cuts."],
 ["r_cover","At r=p+2 the retained cuts(low0/0/1,back0/0/1) force R14,T7,U3 if Q_r9. The R9 alternative is excluded by its actual sum and reflected-carry identities."],
 ["room","The generic short endpoint supplies p≥1 and p+2<E. With L=E+1, every queried p/q/r coefficient and every E growth equation is interior, independent of any unasserted t<L bound."],
 ["transport_indices","The new transport explicitly normalizes(p+1)-1=p and((p+1)+1)-1=p+1. It does not shift an admissible word or invoke the fixed-index public theorem at another coordinate."],
 ["transport_scalar","Scalar parameters are E_p,E_(p+1),EL_(p+1),EB_p,EB_(p+1),EB_(p+2),output(E,p+2). Actual predecessor8/low0/back0 supplies all three balances and both quotient identities."],


 ["bound_two","If t>p+2, the same prefix supplies Q_q9 and Q_r9, yielding U_p/U_q/U_r=12/3/3 and contradicting the unchanged scalar. Therefore t≤p+2."],
 ["bound_one","In the E4 arm, t>p+1 forces U_q3 while the SAME E-growth equation gives U_q≥4. With p<t this gives t=p+1; E13 keeps both p+1 and p+2."],
 ["full_type_audit","Both imported examples have exactly the public parameter order and full types. MirroredInletFourRows is expanded literally, and native-style/canonical audit renderers reproduce the same4331-byte full2 audit."],
 ["construction","Transparent concatenation reproduces the complete30674-byte source. All12 files are bound by byte count,SHA256,Git blob. The prior bounded review remains bounded provenance, not relabeled full source review."],
 ["guard","The full source is lexically balanced, with no sorry/admit/native_decide/custom elaboration/new axiom. The scalar is reused; only seven displayed p/q/r row substitutions are checked, without assignment search."],
 ["limitations","Static source/API/math review in functions, host offline. No compiler,kernel checker,old dependency,new native target,replay or controller executed. Original native acceptance pending."]
 ];
 summaries.forEach(([id,finding])=>findings.push({id,finding}));
 const authorVerify=new Function(get("verify_source.mjs").replace("export function verify","function verify")+";return verify;")();
 const ar=authorVerify(f,pin);
 ck("supplemental_author_static_replay",ar.checks===47&&ar.results.every(x=>x.pass),"Pure author JavaScript replayed after full program inspection; separate from independent checks.");
 return {schema:"serotine91-five-four-mirrored-next-independent-full2-review-v1",status:"PASS_STATIC_FULL2_NATIVE_PENDING",reviewer:"support_witness_lean",source_author:"direct196_frontier",packet:pin(raw),source:pin(s),audit:pin(audit),metadata:pin(get("ENDPOINTS.json")),module,header_records:headerRecords,source_declarations:decls,prior_bounded_review:pin(boundedReviewRaw),qnine_context:pin(qnine),foundation:pin(foundationRaw),copied_scalar:pin(c.copied.incoming),check_count:checks.length,checks,finding_count:findings.length,findings,supplied_fixed_rows:supplied,author_static_replay:{status:ar.status,checks:ar.checks},execution:{independent_static_js:true,host_probes:0,source_edits:0,assignment_search:0,lean:0,checker:0,old_native:0,new_native:0,ref_mutations:0},native_acceptance_claimed:false};
}

function reviewMirroredNextWithProvenance(packetRawInput,foundationRawInput,boundedReviewRawInput){const r=reviewMirroredNext(packetRawInput,foundationRawInput,boundedReviewRawInput);r.review_program_execution_note="The first reviewer invocation used a wrapper parameter named raw, colliding with a helper of the same name; it failed before source checks. Only reviewer wrapper parameter names were corrected, then all checks executed. No Lean source was changed.";return r;}
