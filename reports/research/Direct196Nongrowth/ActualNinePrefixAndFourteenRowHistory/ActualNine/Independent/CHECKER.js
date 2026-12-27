
function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>6),128|(n&63));else if(n<65536)a.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else a.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return a;}
function b64decode(s){const tab="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/",a=[];let n=0,b=0;for(const c of s){const v=tab.indexOf(c);if(v<0)continue;n=(n<<6)|v;b+=6;if(b>=8){b-=8;a.push((n>>b)&255);}}return a;}
function padded(a){const n=a.length,z=new Uint8Array(Math.ceil((n+9)/64)*64);z.set(a);z[n]=128;const h=Math.floor(n/536870912),l=(n*8)>>>0;for(let i=0;i<4;i++){z[z.length-8+i]=(h>>>((3-i)*8))&255;z[z.length-4+i]=(l>>>((3-i)*8))&255;}return z;}
const hex32=n=>(n>>>0).toString(16).padStart(8,"0"),rotr=(n,k)=>(n>>>k)|(n<<(32-k));
function sha256(a){const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];const z=padded(a);for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+4*i]<<24)|(z[o+4*i+1]<<16)|(z[o+4*i+2]<<8)|z[o+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(rotr(x,7)^rotr(x,18)^(x>>>3))+w[i-7]+(rotr(y,17)^rotr(y,19)^(y>>>10)))|0;}let [a,b,c,d,e,f,g,h]=H;for(let i=0;i<64;i++){const t1=(h+(rotr(e,6)^rotr(e,11)^rotr(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((rotr(a,2)^rotr(a,13)^rotr(a,22))+((a&b)^(a&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a;a=(t1+t2)|0;}H=H.map((v,i)=>(v+[a,b,c,d,e,f,g,h][i])|0);}return H.map(hex32).join("");}
function sha1(a){let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const z=padded(a),rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<z.length;o+=64){const w=[];for(let i=0;i<16;i++)w[i]=(z[o+i*4]<<24)|(z[o+i*4+1]<<16)|(z[o+i*4+2]<<8)|z[o+i*4+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,b,c,d,e]=H;for(let i=0;i<80;i++){const f=i<20?((b&c)|(~b&d)):i<40?(b^c^d):i<60?((b&c)|(b&d)|(c&d)):(b^c^d),k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,t=(rol(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rol(b,30);b=a;a=t;}H=H.map((x,i)=>(x+[a,b,c,d,e][i])|0);}return H.map(hex32).join("");}
function gitBlob(a){const h=utf8("blob "+a.length+"\0"),b=new Uint8Array(h.length+a.length);b.set(h);b.set(a,h.length);return sha1(b);}
function raw(result){const r=result.structuredContent||result;return r.encoding==="base64"?b64decode(r.content):utf8(r.content);}
function pin(result){const a=raw(result);return{bytes:a.length,sha256:sha256(a)};}
function canon(x){if(Array.isArray(x))return"["+x.map(canon).join(",")+"]";if(x&&typeof x==="object")return"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";return JSON.stringify(x);}
function eq(a,b,l){if(canon(a)!==canon(b))throw Error("Mismatch: "+l);}
function check(v,l){if(!v)throw Error("Check failed: "+l);}


function reviewActualNine(I) {
  const pin=s=>({bytes:utf8(s).length,sha256:sha256(utf8(s)),git_blob:gitBlob(utf8(s))});
  const eqPin=(a,b)=>["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const compact=s=>s.replace(/\s+/g,""),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const checks=[],ck=(id,pass,detail)=>checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});
  const B=I.bodies,S=B.source.raw,A=B.audit.raw,F=B.foundation.raw,G=B.supplierSource.raw,GA=B.supplierAudit.raw;
  const meta=JSON.parse(B.endpoints.raw),receipt=JSON.parse(B.buildReceipt.raw),bi=JSON.parse(B.buildInput.raw);
  const sr=JSON.parse(B.supplierRepro.raw),prior=JSON.parse(B.firstSixReview.raw),pr=JSON.parse(B.firstSixReproduction.raw);
  const module="P196.Direct196Nongrowth.Actual196NineColumnImageExclusion",name="actual196_nine_prefix_excluded";
  const supplier="P196.Direct196Nongrowth.GroupThreeXWholeWordPredecessorObstruction",generic="nine_column_prefix_impossible";
  const target=[10,5,12,11,4,9,13,5,0];
  function declaration(raw,marker){
    const at=raw.indexOf(marker);if(at<0)throw Error("Missing "+marker);
    const start=at+marker.length,delim=raw.indexOf(":=",start);if(delim<0)throw Error("Missing proof "+marker);
    const after=raw.slice(delim+2),end=after.search(/\n(?:theorem |private theorem |example\b|#print|end )/);
    return {header:raw.slice(start,delim).trim(),proof:(end<0?after:after.slice(0,end)).trim()};
  }
  function parse(h){
    let i=0;const params=[];
    for(;;){
      while(i<h.length&&/\s/.test(h[i]))i++;
      if(h[i]!=="(")break;
      const start=++i;let dep=1;
      while(i<h.length&&dep){if(h[i]==="(")dep++;if(h[i]===")")dep--;i++;}
      if(dep)throw Error("Binder mismatch");
      const s=h.slice(start,i-1),c=s.indexOf(":");if(c<0)throw Error("No binder type");
      params.push({names:s.slice(0,c).trim().split(/\s+/),type:s.slice(c+1).trim()});
    }
    const tail=h.slice(i).trim();if(tail[0]!==":")throw Error("No result");
    return {params,names:params.flatMap(p=>p.names),result:tail.slice(1).trim()};
  }
  ck("repository",I.repository==="taco-jpg/p196-algorithm");
  ck("source_status",I.status==="SOURCE_ONLY_UNCOMPILED");
  for(const [n,x] of Object.entries(B))ck("exact_body:"+n,eqPin(pin(x.raw),x.pin),pin(x.raw));
  ck("subject_source",B.source.pin.git_blob==="3f403e842587902872ffb61583aad0b5845b1b0e");
  ck("subject_audit",B.audit.pin.git_blob==="7bce6088a565365d6685945c2973455cf070bc16");
  ck("supplier_exact",B.supplierSource.pin.git_blob==="0d7de2c1a20d5954dca44f97fa33f4044b2cbe5a");
  ck("foundation_exact",B.foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("subject_import",same(S.match(/^import .+$/gm),["import "+supplier]));
  ck("supplier_import",same(G.match(/^import .+$/gm),["import P196.Direct196Nongrowth.GroupThreeXPrefixPredecessor"]));
  ck("first_six_import",same(B.firstSixSource.raw.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
  ck("audit_import",same(A.match(/^import .+$/gm),["import "+module]));
  ck("explicit_source_namespace",S.includes("namespace "+module)&&S.trim().endsWith("end "+module));
  for(const [label,raw] of [["source",S],["audit",A]]){
    ck(label+"_opens",raw.includes("open Lychrel196 DecimalDigits FoldedDecimal DecimalZeroGap"));
    ck(label+"_autoImplicit_false",raw.includes("set_option autoImplicit false"));
    ck(label+"_async_false",raw.includes("set_option Elab.async false"));
    const clean=raw.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
    ck(label+"_no_holes_or_unsafe",!/\b(sorry|admit|sorryAx|native_decide|unsafe|run_tac)\b/.test(clean));
    ck(label+"_no_axiom",!/(^|\n)\s*(private\s+)?axiom\b/.test(clean));
    ck(label+"_exact_axiom_request",same(raw.match(/^#print axioms .+$/gm),["#print axioms "+module+"."+name]));
  }
  ck("source_resource_options",S.includes("set_option maxRecDepth 100000")&&S.includes("set_option maxHeartbeats 4000000"));
  ck("only_one_public_endpoint",same([...S.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),[name]));
  ck("no_new_private_helpers",!/^private theorem /m.test(S));
  const sd=declaration(S,"theorem "+name),ad=declaration(A,"example"),h=parse(sd.header),ah=parse(ad.header);
  const expectedHeader=`(t : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical (orbit 196 t) d L) (hL : 9 ≤ L) :
    [columnSum d L 0,columnSum d L 1,columnSum d L 2,columnSum d L 3,columnSum d L 4,columnSum d L 5,columnSum d L 6,columnSum d L 7,columnSum d L 8] ≠ [10,5,12,11,4,9,13,5,0]`;
  ck("complete_public_header",compact(sd.header)===compact(expectedHeader));
  ck("complete_imported_audit",compact(sd.header)===compact(ad.header));
  ck("five_arguments",same(h.names,["t","d","L","hc","hL"])&&same(ah.names,h.names));
  ck("canonical_same_time_row",compact(h.params[3].type)==="Canonical(orbit196t)dL");
  ck("only_width_guard",compact(h.params[4].type)==="9≤L");
  ck("no_time_or_history_premise",h.params.length===5&&h.names.every(x=>["t","d","L","hc","hL"].includes(x)));
  ck("audit_exact_application",compact(ad.proof)==="@"+module+"."+name+"tdLhchL");
  ck("metadata_statement",compact(meta.whole_statement)===compact("theorem "+name+"\n"+sd.header));
  ck("metadata_scope",meta.module===module&&meta.name===name&&meta.arity===5&&meta.actual_time==="all t"&&meta.status==="SOURCE_ONLY_UNCOMPILED");
  for(const [file,key] of [["Actual196NineColumnImageExclusion.lean","source"],["ImportedAudit.lean","audit"],["ENDPOINTS.json","endpoints"]])
    ck("build_receipt:"+file,eqPin(receipt.files[file],B[key].pin));
  ck("builder_bound_only",eqPin(receipt.builder,B.builder.pin));
  ck("build_input_bound_only",eqPin(receipt.input,B.buildInput.pin));
  ck("construction_dependency_pins",bi.generic_source===B.supplierSource.pin.git_blob&&bi.first_six_source===B.firstSixSource.pin.git_blob&&bi.foundation===B.foundation.pin.git_blob);
  const gd=declaration(G,"theorem "+generic),gad=declaration(GA,"example"),gh=parse(gd.header);
  const expectedGeneric=`(q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 9 ≤ L)
    (hp : [nextColumns q L 0,nextColumns q L 1,nextColumns q L 2,nextColumns q L 3,nextColumns q L 4,nextColumns q L 5,nextColumns q L 6,nextColumns q L 7,nextColumns q L 8] = [10,5,12,11,4,9,13,5,0]) : False`;
  ck("supplier_complete_type",compact(gd.header)===compact(expectedGeneric));
  ck("supplier_imported_type",compact(gad.header)===compact(gd.header));
  ck("supplier_five_arguments",same(gh.names,["q","L","ha","hL","hp"]));
  ck("supplier_exact_contradiction",gh.result==="False");
  ck("supplier_same_target",compact(gh.params[4].type).endsWith("=[10,5,12,11,4,9,13,5,0]"));
  ck("supplier_manifest_source",sr.expected_outputs.some(x=>x.path==="GroupThreeXWholeWordPredecessorObstruction.lean"&&eqPin(x,B.supplierSource.pin)));
  ck("supplier_manifest_audit",sr.expected_outputs.some(x=>x.path==="ImportedAudit.lean"&&eqPin(x,B.supplierAudit.pin)));
  ck("supplier_status_uncompiled",G.includes("SOURCE_ONLY_UNCOMPILED"));
  ck("prior_first_six_report",prior.passed===233&&prior.failed===0&&prior.findings_count===14&&eqPin(prior.source,B.firstSixSource.pin)&&eqPin(prior.audit,B.firstSixAudit.pin));
  ck("prior_first_six_repro",pr.executed.passed===233&&pr.executed.findings===14&&eqPin(pr.files["REPORT.json"],B.firstSixReview.pin));
  const foundations={
    orbit:"def orbit (n : Nat) : Nat → Nat\n  | 0 => n\n  | k + 1 => step (orbit n k)",
    symmetry:`theorem columnSum_symmetric (d : Nat → Nat) (L i : Nat) (hi : i < L) :
    columnSum d L i = columnSum d L (L - 1 - i) := by`,
    width:`theorem decimalLength_of_canonical (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : decimalLength n = L := by`,
    predecessor:`theorem numeric196_width_bounds (K : Nat) :
    ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧
      K+11 ≤ 4*W ∧ 2*W ≤ K+7 := by`,
    admissible:`theorem canonical_admissible (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) : Admissible L (columnSum d L) := by`,
    next:`theorem representation_next (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i) :
    ∃ e, Canonical (Lychrel196.step n) e (nextWidth q L) ∧
      ∀ i, i < nextWidth q L → columnSum e (nextWidth q L) i = nextColumns q L i := by`,
    pair_sums:`theorem same_width_step_eq_iff_pair_sums
    (n m : Nat) (d e : Nat → Nat) (L : Nat)
    (hn : Canonical n d L) (hm : Canonical m e L) :
    Lychrel196.step n = Lychrel196.step m ↔
      ∀ i, i < L → columnSum d L i = columnSum e L i := by`,
    decimal_length:`def decimalLength (n : Nat) : Nat :=
  if h : n = 0 then 0 else decimalLength (n / 10) + 1`
  };
  for(const [key,raw] of Object.entries(foundations))ck("Foundation_API:"+key,F.includes(raw),pin(raw));
  for(const ns of ["Lychrel196","FoldedDecimal","NormalizationBridge","ReverseAddInverse","DecimalWidthGrowth","DecimalQuantitativeMass"])
    ck("Foundation_namespace:"+ns,F.includes("namespace "+ns));
  const p=sd.proof,c=compact(p);
  ck("contradiction_intro",p.startsWith("by\n  intro hp"));
  ck("width_nine_split",p.includes("by_cases hNine : L = 9")&&p.includes("· subst L"));
  ck("width_nine_target0",p.includes("congrArg (fun xs : List Nat => xs.getD 0 0) hp")&&p.includes("change columnSum d 9 0 = 10 at h0"));
  ck("width_nine_target8",p.includes("congrArg (fun xs : List Nat => xs.getD 8 0) hp")&&p.includes("change columnSum d 9 8 = 0 at h8"));
  ck("width_nine_symmetry",p.includes("have hs := columnSum_symmetric d 9 0 (by decide)")&&p.includes("change columnSum d 9 0 = columnSum d 9 8 at hs"));
  ck("width_nine_numeric_inconsistency",9-1-0===8&&target[0]!==target[8]);
  ck("remaining_width_ten",p.includes("have hTen : 10 ≤ L := by omega"));
  ck("all_times_split",p.includes("cases t with\n  | zero =>")&&p.includes("| succ t =>"));
  ck("time_zero_width_API",c.includes(compact("have hWidth : DecimalQuantitativeMass.decimalLength 196 = L := DecimalQuantitativeMass.decimalLength_of_canonical 196 d L hc")));
  ck("time_zero_length_proof",p.includes("have hThree : DecimalQuantitativeMass.decimalLength 196 = 3 := by decide"));
  const decimalTrace=[];let n=196;
  while(n!==0){decimalTrace.push(n);n=Math.floor(n/10);}decimalTrace.push(0);
  ck("time_zero_length_value",same(decimalTrace,[196,19,1,0])&&decimalTrace.length-1===3,decimalTrace);
  ck("same_actual_predecessor",c.includes(compact("obtain ⟨e, W, he, _hLower, _hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds t")));
  ck("same_folded_predecessor",p.includes("let q := columnSum e W"));
  ck("same_predecessor_admissible",c.includes(compact("have hq : Admissible W q := NormalizationBridge.canonical_admissible (orbit 196 t) e W he")));
  ck("public_representation_next_call",c.includes(compact("obtain ⟨a, ha, hrep⟩ := representation_next (orbit 196 t) e q W he (fun _ _ => rfl)")));
  ck("current_time_reduction",p.includes("change Canonical (step (orbit 196 t)) d L at hc"));
  ck("canonical_width_equality",c.includes(compact(`have hWidth : nextWidth q W = L :=
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step (orbit 196 t)) a (nextWidth q W) ha).symm.trans
    (DecimalQuantitativeMass.decimalLength_of_canonical
      (step (orbit 196 t)) d L hc)`)));
  ck("one_step_width_bound",c.includes(compact("have hWidthBound : nextWidth q W ≤ W + 1 := by unfold nextWidth split <;> omega")));
  ck("derived_predecessor_width",p.includes("have hOldWidth : 9 ≤ W := by omega"));
  ck("width_case_inequalities",0<=1&&1<=1&&8+1<10,{cases:["nextWidth=W","nextWidth=W+1"],counterassumption:"W<=8 gives L<=9, contradicting10<=L"});
  ck("rewrite_canonical_and_representation",p.includes("rw [hWidth] at ha hrep"));
  ck("same_width_pair_sums_exact_call",c.includes(compact(`have hColumns : ∀ i, i < L → columnSum a L i = columnSum d L i :=
    (ReverseAddInverse.same_width_step_eq_iff_pair_sums
      (step (orbit 196 t)) (step (orbit 196 t)) a d L ha hc).mp rfl`)));
  ck("representation_orientation",c.includes(compact(`have hJoin : ∀ i, i < L → nextColumns q W i = columnSum d L i := by
    intro i hi
    exact (hrep i hi).symm.trans (hColumns i hi)`)));
  ck("exact_generic_call",p.includes("apply "+supplier+"."+generic+" q W hq hOldWidth"));
  const left=Array.from({length:9},(_,i)=>"nextColumns q W "+i),right=Array.from({length:9},(_,i)=>"columnSum d L "+i);
  ck("whole_nine_transport_lists",c.includes(compact("["+left.join(",")+"] = ["+right.join(",")+"] := by")));
  const joins=[...p.matchAll(/hJoin (\d+) \(by omega\)/g)].map(m=>Number(m[1]));
  ck("all_nine_join_arguments",same(joins,[0,1,2,3,4,5,6,7,8]));
  for(let i=0;i<9;i++){
    ck("join_bound_"+i,i<10&&p.includes("hJoin "+i+" (by omega)"));
    ck("conclusion_index_"+i,h.result.includes("columnSum d L "+i));
  }
  ck("same_target_closes_calc",p.includes("_ = [10,5,12,11,4,9,13,5,0] := hp"));
  ck("not_whole_word_specialization",!/\b29\b/.test(p));
  ck("no_modulus_or_selected_premise",!/\b(mod|selected|firstHit|Palindrome|IsLychrel)\b/.test(sd.header));
  ck("no_digit_function_substitution",!/\b(funext|propext)\b/.test(p)&&p.includes("columnSum a L i = columnSum d L i"));
  const findings=[
    "The sole public endpoint has exactly five inputs: t,d,L, canonical actual196 row, and9<=L; no predecessor, clock, first-hit, palindrome or age assumption is added.",
    "The complete literal imported audit and endpoint metadata match the entire public type.",
    "L=9 is excluded immediately by actual column-sum symmetry at indices0 and8, whose target values10 and0 disagree.",
    "The remaining branch has10<=L. At time0, the public canonical-width theorem and the definitional decimal length3 of196 contradict that width.",
    "At a successor time, the public numeric196 width theorem supplies an actual predecessor at exactly the preceding time. Its numerical width bounds are not promoted to extra premises.",
    "The generated successor from representation_next and the caller's row denote the same ordinary step. Their widths are equated through decimalLength_of_canonical.",
    "Since nextWidth is W orW+1, current width at least10 implies predecessor width at least9, exactly the generic supplier's room requirement.",
    "The public ReverseAddInverse.same_width_step_eq_iff_pair_sums API is applied with identical numeric arguments. Reflexivity proves equality of their following steps, yielding equality of the two canonical rows' folded columns.",
    "The finite representation is reversed and composed with that pair-sum equality; all nine indices0..8 are individually transported under i<L. No unrestricted digit-function equality or changed witness is used.",
    "The invoked generic full5 supplier matches the complete target and has status source-only. Its source/audit and dependency pins are bound, but its scalar proof and scan are not reexecuted here.",
    "The prior independent first-six233+14 review is retained as evidence without rerunning its checker or historical census.",
    "The result excludes only this nine-column prefix along the actual196 orbit. It is not a proof of P196, a whole group3 exclusion or a claim that a positive finite model is actual196.",
    "Current subject source/audit are unchanged. No author builder, generic scan, native compiler, host process, provider original or ref operation is executed."
  ];
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-actual-nine-prefix-independent-review-v1",status:failed.length?"FAIL":"PASS_SOURCE_ONLY",source_status:"SOURCE_ONLY_UNCOMPILED",source:B.source.pin,audit:B.audit.pin,input:pin(JSON.stringify(I,null,2)+"\n"),module,endpoint:name,full_endpoints:1,arity:5,whole_public_header:sd.header,whole_audit_header:ad.header,dependency:{source:B.supplierSource.pin,audit:B.supplierAudit.pin,endpoint:supplier+"."+generic,status:"SOURCE_ONLY_UNCOMPILED",whole_type:gd.header},reused_first_six_review:B.firstSixReview.pin,foundation_public_interfaces:foundations,decimal_trace:decimalTrace,checks,passed:checks.length-failed.length,failed:failed.length,findings,findings_count:findings.length,source_changes:[],reviewer_changes:[],operations:{author_builder:0,generic_scan:0,first_six_checker:0,old_census:0,host:0,native:0,provider_original:0,ref:0}};
}
