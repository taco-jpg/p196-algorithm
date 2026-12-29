
function utf8(s){const o=[];for(const ch of s){let c=ch.codePointAt(0);if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function sha256(s){const b=utf8(s),len=b.length,K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];let H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(len/0x20000000),lo=(len*8)>>>0;for(let i=3;i>=0;i--)b.push((hi>>>(i*8))&255);for(let i=3;i>=0;i--)b.push((lo>>>(i*8))&255);const rr=(x,n)=>(x>>>n)|(x<<(32-n));for(let off=0;off<b.length;off+=64){const w=new Array(64);for(let i=0;i<16;i++)w[i]=(b[off+i*4]<<24)|(b[off+i*4+1]<<16)|(b[off+i*4+2]<<8)|b[off+i*4+3];for(let i=16;i<64;i++){const s0=rr(w[i-15],7)^rr(w[i-15],18)^(w[i-15]>>>3),s1=rr(w[i-2],17)^rr(w[i-2],19)^(w[i-2]>>>10);w[i]=(w[i-16]+s0+w[i-7]+s1)|0;}let[a,c,d,e,f,g,h,j]=H;for(let i=0;i<64;i++){const S1=rr(f,6)^rr(f,11)^rr(f,25),ch=(f&g)^(~f&h),t1=(j+S1+ch+K[i]+w[i])|0,S0=rr(a,2)^rr(a,13)^rr(a,22),maj=(a&c)^(a&d)^(c&d),t2=(S0+maj)|0;j=h;h=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}H=H.map((x,i)=>(x+[a,c,d,e,f,g,h,j][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function pin(s){return {bytes:utf8(s).length,sha256:sha256(s)};}



function review44(input) {
  const records=[],delta=[];
  const check=(id,ok,detail)=>records.push({id,passed:!!ok,detail});
  const dcheck=(id,ok,detail)=>delta.push({id,passed:!!ok,detail});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b), norm=s=>s.replace(/\s+/g,"");
  const s=input.candidate.source,a=input.candidate.audit,b=input.candidate.builder;
  const inverse=JSON.parse(input.candidate.inverse),parent=input.parent.source;
  for(const k of ["source","audit","inverse","builder"]){const got=pin(input.candidate[k]),p=input.candidate_pins[k];check("whole-original-"+k,got.bytes===p.bytes&&got.sha256===p.sha256,p);}
  for(const [name,source,p] of [["accepted44",parent,input.parent.pin],["1302",input.exclusion.source,input.exclusion.pin],["1302-audit",input.exclusion.audit,input.exclusion.audit_pin],["base-plan",input.parent.base_plan,input.parent.base_plan_pin]]){const got=pin(source);check("whole-reference-"+name,got.bytes===p.bytes&&got.sha256===p.sha256,p);}
  const old=parent.split("def FourFourEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\n\n/--")[0];
  const marker="∃ a b f l c : Nat,",idx=old.indexOf(marker);
  const fresh=old.slice(0,idx)+marker+"("+old.slice(idx+marker.length,-2)+") ∧ b=1 ∧ R≠5 ∧ (v=1 → 6≤R)))";
  check("old-body-literal",old===inverse.old_predicate_body,pin(old));
  check("new-body-literal",fresh===inverse.new_predicate_body,pin(fresh));
  check("exact-inverse",fresh.replace(marker+"(",marker).replace(") ∧ b=1 ∧ R≠5 ∧ (v=1 → 6≤R)))","))")===old,null);
  const selectedDef=s.split("def FourFourSelectedEarlierAt (t n v : Nat) (d : Nat → Nat) : Prop :=\n")[1].split("\n\n/--")[0];
  check("entire-old-conjunct-and-strengthened-body",selectedDef==="  BFourFourZeroTwoReturn.FourFourEarlierAt t n v d ∧\n"+fresh,null);
  check("nongrowing-literal-prefix",fresh.slice(0,fresh.indexOf(marker))===old.slice(0,idx),null);
  check("three-added-growing-conditions-only",same(inverse.added_growing_conditions,["b=1","R≠5","v=1 → 6≤R"]),inverse.added_growing_conditions);
  check("whole-literal-rfl-audit",a.includes("    (("+old+") ∧ ("+fresh+")) := rfl"),null);
  check("predicate-counts",inverse.public_theorems===2&&inverse.predicate_signatures===1&&inverse.predicate_body_audits===1,null);
  function splitAnd(x){let depth=0,start=0,out=[];for(let i=0;i<x.length;i++){if(x[i]==="(")depth++;if(x[i]===")")depth--;if(x[i]==="∧"&&depth===0){out.push(x.slice(start,i).trim());start=i+1;}}out.push(x.slice(start).trim());return out;}
  const fields=splitAnd(old.slice(idx+marker.length,-2));
  const binders=s.match(/rcases ports with ⟨([\s\S]*?)⟩/)[1].split(",").map(x=>x.trim());
  check("twenty-nine-growing-fields-and-bindings",fields.length===29&&binders.length===29,{fields:fields.length,binders});
  const expected=["abit","bbit","_fbit","_lbit","_cbit","source","_low1","_far1","_low2","_far2","_low3","_far3","_low4","_far4","_back1","_back2","fixed0","order1","_forward","_reverse","_emission","_cut1","_cut2","_cut3","_cut4","_tail","minimum","_corner4","corner5"];
  check("growing-binding-order",same(binders,expected),expected);
  check("saved-whole-growing-conjunct",s.includes("have saved := ports")&&s.includes("Or.inr ⟨one,width,a,b,f,l,c,saved,b1,notFive,six⟩"),null);
  check("same-outer-witness-tuple",s.includes("refine ⟨vbit,can,head,room,clock,r,R,canR,adR,roomR,clockR,next,mapR,?_⟩"),null);
  check("nongrowing-proof-identity",s.includes("· exact Or.inl nongrowing"),null);
  check("vzero-fixed-b",s.includes("· exact (fixed0 v0).2.1"),null);
  check("vone-order-to-azero",s.includes("have a0 : a=0 := by have order:=order1 v1; omega"),null);
  check("same-row-1302-call",s.includes("(t-1) R r roomR canR bad")&&(s.match(/BThirteenZeroTwoExclusion.actual_thirteen_zero_two_impossible/g)||[]).length===1,null);
  check("source-specialization",s.includes("simpa only [v1,a0,b0,Nat.mul_zero,Nat.mul_one,Nat.add_zero]\n            using source"),null);
  check("rfive-old-corner-use",s.includes("have forced := corner5 five"),null);
  check("vsix-old-minimum-use",s.includes("have lower := minimum v1"),null);
  check("vzero-rfour-corner-literal",fresh.includes("(R=4 → v=0 ∧ a=1 ∧ b=1 ∧ f=1 ∧ columnSum r R 3=13)"),null);
  check("rfive-conditional-retained",fresh.includes("(R=5 → v=1 ∧ a=0 ∧ b=0 ∧ f=0 ∧ columnSum r R 3=0)"),null);
  check("no-new-predecessor-selection",!/\b(?:previous_columns|Classical\.choose|Classical\.choose_spec)\b/.test(s),null);
  check("parent-called-once",(s.match(/BFourFourZeroTwoReturn.previous_four_four_zero_or_two/g)||[]).length===1,null);
  const theoremNames=["strengthen_same_four_four_return","previous_four_four_zero_or_two_selected"];
  check("public-theorem-set",same([...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]),theoremNames),theoremNames);
  check("public-definition-set",same([...s.matchAll(/^def\s+(\w+)/gm)].map(x=>x[1]),["FourFourSelectedEarlierAt"]),null);
  const type1="theorem strengthen_same_four_four_return (t n v : Nat) (d : Nat → Nat) (parent : BFourFourZeroTwoReturn.FourFourEarlierAt t n v d) : FourFourSelectedEarlierAt t n v d := by";
  const type2="theorem previous_four_four_zero_or_two_selected (t n v : Nat) (d : Nat → Nat) (vbit : v<2) (room : 5≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[4,4,2*v]) : FourFourSelectedEarlierAt t n v d := by";
  for(const [n,e] of [[theoremNames[0],type1],[theoremNames[1],type2]])check("full-source-type-"+n,norm(s.match(new RegExp("^theorem "+n+"[\\s\\S]*?:=\\s*by","m"))[0])===norm(e),e);
  const parentHeader=parent.match(/^theorem previous_four_four_zero_or_two[\s\S]*?:=\s*by/m)[0];
  check("old-entry-signature-literal",norm(parentHeader.replace("previous_four_four_zero_or_two","previous_four_four_zero_or_two_selected").replace("FourFourEarlierAt","FourFourSelectedEarlierAt"))===norm(type2),parentHeader);
  const fq="_root_.Direct196Overflow.BFourFourSelectedReturn.";
  const checks=[
"#check ("+fq+"strengthen_same_four_four_return : (t n v : Nat) → (d : Nat → Nat) → _root_.Direct196Overflow.BFourFourZeroTwoReturn.FourFourEarlierAt t n v d → "+fq+"FourFourSelectedEarlierAt t n v d)",
"#check ("+fq+"previous_four_four_zero_or_two_selected : (t n v : Nat) → (d : Nat → Nat) → v<2 → 5≤n → Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 3=[4,4,2*v] → "+fq+"FourFourSelectedEarlierAt t n v d)",
"#check ("+fq+"FourFourSelectedEarlierAt : Nat → Nat → Nat → (Nat → Nat) → Prop)"
];
  checks.forEach((x,i)=>check("full-audit-assertion-"+i,norm(a).includes(norm(x)),x));
  check("full-audit-exact-count",(a.match(/^#check/gm)||[]).length===3&&(a.match(/^example/gm)||[]).length===1,null);
  const endpoints=[...theoremNames,"FourFourSelectedEarlierAt"];
  check("source-three-axiom-prints",same([...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),endpoints),endpoints);
  check("audit-three-axiom-prints",same([...a.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1]),endpoints.map(n=>"Direct196Overflow.BFourFourSelectedReturn."+n)),endpoints);
  check("audit-openings",a.includes("SevenColumnProjection")&&a.includes("open Agent107.FoldedTransducer"),null);
  const imports=x=>[...x.matchAll(/^import\s+(\S+)/gm)].map(y=>y[1]);
  check("two-exact-imports",same(imports(s),["P196.Direct196Overflow.BFourFourZeroTwoReturn","P196.Direct196Overflow.BThirteenZeroTwoExclusion"]),imports(s));
  check("audit-target-import",same(imports(a),["P196.Direct196Overflow.BFourFourSelectedReturn"]),imports(a));
  const plan=JSON.parse(input.parent.base_plan),nodes={...plan.providers};
  nodes["P196.Direct196Overflow.BFourFourZeroTwoReturn"]={imports:imports(parent)};
  nodes["P196.Direct196Overflow.BThirteenZeroTwoExclusion"]={imports:imports(input.exclusion.source)};
  nodes["P196.Direct196Overflow.BFourFourSelectedReturn"]={imports:imports(s)};
  const seen=new Set(),missing=[];
  function visit(m){if(plan.standard_roots.includes(m)||seen.has(m))return;if(!nodes[m]){missing.push(m);return;}seen.add(m);for(const i of nodes[m].imports)visit(i);}
  visit("P196.Direct196Overflow.BFourFourSelectedReturn");
  check("prospective-source-graph",seen.size===130&&Object.keys(nodes).length===130&&missing.length===0,{nodes:seen.size,suppliers:seen.size-1,missing,qualification:"Source graph only; final native plan not reviewed."});
  check("1302-guard-exact",norm(input.exclusion.source).includes(norm("theorem actual_thirteen_zero_two_impossible (t n : Nat) (d : Nat → Nat) (room : 4≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[13,0,2]) : False := by")),null);
  check("dependency-freeze-status-explicit",inverse.pending_dependency_native_status==="UNCOMPILED_AT_SOURCE_FREEZE"&&inverse.pending_dependency===input.exclusion.pin.git_blob,null);
  function built(builder){
    const header=builder.split("header='''")[1].split("'''\nproof='''")[0];
    const proof=builder.split("proof='''")[1].split("'''\nsource=")[0];
    const ax=builder.split("audit='''")[1].split("'''\n(W/")[0];
    const left=ax.split("'''+old+'''"),right=left[1].split("'''+new+'''");
    return {source:header+fresh+proof,audit:left[0]+old+right[0]+fresh+right[1]};
  }
  const originalBuilt=built(b);
  check("original-builder-whole-source",originalBuilt.source===s,null);
  check("original-builder-whole-audit",originalBuilt.audit===a,null);
  check("no-admissions-or-lint-disable",!/\b(?:sorry|admit|sorryAx)\b/.test(s)&&!/^\s*(?:axiom|unsafe)\b/m.test(s)&&!s.includes("linter.unused"),null);
  check("TACTIC-1-original-unavailable-by-contra",!/\bby_contra\b/.test(s),{classification:"SOURCE_READINESS_FINDING",native_failure_claimed:false,line:91});
  const selected=input.selected,ss=selected.source,repair=JSON.parse(selected.repair),si=JSON.parse(selected.inverse);
  const oldText="        by_contra different\n",newText="        by_cases different : b=1\n        · exact different\n        apply False.elim\n";
  for(const [tag,k] of [["selected_source","source"],["selected_inverse","inverse"],["selected_builder","builder"],["repair","repair"],["patch","patch"]]){const got=pin(selected[k]),p=selected.pins[tag];dcheck("whole-selected-"+tag,got.bytes===p.bytes&&got.sha256===p.sha256,p);}
  dcheck("single-original-replacement",s.split(oldText).length===2,null);
  dcheck("whole-forward-delta",s.replace(oldText,newText)===ss,null);
  dcheck("whole-inverse-delta",ss.replace(newText,oldText)===s,null);
  dcheck("exact-plus57",pin(ss).bytes-pin(s).bytes===57,57);
  dcheck("TACTIC-1-resolved",!/\bby_contra\b/.test(ss)&&ss.includes(newText),null);
  dcheck("complete-predicate-literal",ss.slice(0,ss.indexOf("\n/-- Strengthen"))===s.slice(0,s.indexOf("\n/-- Strengthen")),null);
  for(const n of theoremNames)dcheck("complete-public-type-unchanged-"+n,ss.match(new RegExp("^theorem "+n+"[\\s\\S]*?:=\\s*by","m"))[0]===s.match(new RegExp("^theorem "+n+"[\\s\\S]*?:=\\s*by","m"))[0],null);
  dcheck("complete-public-entry-proof-unchanged",ss.slice(ss.indexOf("/-- Keep the accepted original"))===s.slice(s.indexOf("/-- Keep the accepted original")),null);
  dcheck("remaining-contradiction-body-literal",ss.slice(ss.indexOf("        have b0 :"))===s.slice(s.indexOf("        have b0 :")),null);
  dcheck("audit-identity-unchanged",same(repair.unchanged_audit,input.candidate_pins.audit)||repair.unchanged_audit.git_blob===input.candidate_pins.audit.git_blob&&repair.unchanged_audit.bytes===input.candidate_pins.audit.bytes&&repair.unchanged_audit.sha256===input.candidate_pins.audit.sha256,repair.unchanged_audit);
  const oldInverse={...inverse},newInverse={...si};delete oldInverse.source;delete newInverse.source;
  dcheck("inverse-record-only-source-pin-change",same(oldInverse,newInverse),null);
  dcheck("selected-builder-exact-delta",b.replace(oldText,newText)===selected.builder,null);
  const sb=built(selected.builder);
  dcheck("selected-builder-whole-source",sb.source===ss,null);
  dcheck("selected-builder-same-whole-audit",sb.audit===a,null);
  dcheck("repair-no-native-claim",repair.status==="SOURCE_ONLY_NO_NATIVE_ATTEMPT"&&repair.native_calls===0&&!repair.mathematical_statement_changed&&!repair.predicate_changed&&!repair.selected_predecessor_changed,null);
  return {
    schema:"p196.four-four-selected.independent-checks.v1",
    original:{passed:records.filter(x=>x.passed).length,failed:records.filter(x=>!x.passed).length,checks:records},
    selected_delta:{passed:delta.filter(x=>x.passed).length,failed:delta.filter(x=>!x.passed).length,checks:delta},
    resolved_findings:delta.every(x=>x.passed)?["TACTIC-1"]:[],
    native_actions:0,provider_replays:0,transition_queries:0,candidate_edits:0
  };
}
