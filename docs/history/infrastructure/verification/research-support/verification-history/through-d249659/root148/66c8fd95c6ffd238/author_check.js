  const H = (function () { function utf8(s) {
  const out=[];
  for (const ch of s) {
    const c=ch.codePointAt(0);
    if(c<0x80)out.push(c);
    else if(c<0x800)out.push(0xc0|(c>>6),0x80|(c&63));
    else if(c<0x10000)out.push(0xe0|(c>>12),0x80|((c>>6)&63),0x80|(c&63));
    else out.push(0xf0|(c>>18),0x80|((c>>12)&63),0x80|((c>>6)&63),0x80|(c&63));
  }
  return out;
}
function sha256(s) {
  const data=utf8(s),n=data.length,bit=n*8;
  data.push(128);while(data.length%64!==56)data.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let j=3;j>=0;j--)data.push((high>>>(8*j))&255);
  for(let j=3;j>=0;j--)data.push((low>>>(8*j))&255);
  const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
  const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
  const ro=(x,n)=>(x>>>n)|(x<<(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(64);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<64;i++){
      const s0=ro(w[i-15],7)^ro(w[i-15],18)^(w[i-15]>>>3);
      const s1=ro(w[i-2],17)^ro(w[i-2],19)^(w[i-2]>>>10);
      w[i]=(w[i-16]+s0+w[i-7]+s1)>>>0;
    }
    let[a,b,c,d,e,f,g,h]=H;
    for(let i=0;i<64;i++){
      const s1=ro(e,6)^ro(e,11)^ro(e,25),ch=(e&f)^((~e)&g);
      const t1=(h+s1+ch+K[i]+w[i])>>>0;
      const s0=ro(a,2)^ro(a,13)^ro(a,22),maj=(a&b)^(a&c)^(b&c),t2=(s0+maj)>>>0;
      h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
    }
    [a,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)>>>0);
  }
  return H.map(x=>x.toString(16).padStart(8,"0")).join("");
}
return {utf8,sha256}; })();
  function gitBlob(text) {
  const bytes=H.utf8(text),head=H.utf8("blob "+bytes.length+"\0"),data=[...head,...bytes];
  const bits=data.length*8;data.push(128);while(data.length%64!==56)data.push(0);
  const hi=Math.floor(bits/4294967296),lo=bits>>>0;
  for(const x of [hi,lo])for(let s=24;s>=0;s-=8)data.push((x>>>s)&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rot=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<data.length;off+=64){
    const w=new Array(80);
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])|0;
    for(let i=16;i<80;i++)w[i]=rot(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      let f,k;
      if(i<20){f=(b&c)|((~b)&d);k=0x5a827999;}
      else if(i<40){f=b^c^d;k=0x6ed9eba1;}
      else if(i<60){f=(b&c)|(b&d)|(c&d);k=0x8f1bbcdc;}
      else{f=b^c^d;k=0xca62c1d6;}
      const t=(rot(a,5)+f+e+k+w[i])|0;e=d;d=c;c=rot(b,30);b=a;a=t;
    }
    h0=(h0+a)|0;h1=(h1+b)|0;h2=(h2+c)|0;h3=(h3+d)|0;h4=(h4+e)|0;
  }
  return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function runCase100AuthorChecks(I){
 const checks=[];
 function test(id,ok,detail){checks.push({id,pass:!!ok,detail:detail===undefined?null:detail});}
 function eq(id,a,b){test(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});}
 function pin(s){return{bytes:H.utf8(s).length,sha256:H.sha256(s),git_blob:gitBlob(s)};}
 function pinned(id,s,p){eq(id+".identity",pin(s),{bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});}
 function imports(s){return [...s.matchAll(/^import (\S+)$/gm)].map(m=>m[1]);}
 function publicHeader(s,name){const at=s.indexOf("theorem "+name);if(at<0)return null;return s.slice(at,s.indexOf(" := by",at)).trim();}
 function definitionBody(s,name,next){const at=s.indexOf("def "+name);const start=s.indexOf(": Prop :=",at)+9;return s.slice(start,s.indexOf("theorem "+next,start)).trim();}
 pinned("selected.source",I.source,I.source_pin);pinned("selected.full_audit",I.audit,I.audit_pin);
 pinned("selected.imported_audit",I.imported_audit,I.imported_audit_pin);
 pinned("plan.selected",I.plan_text,I.plan_pin);pinned("plan.original",I.original_plan_text,I.original_plan_pin);
 pinned("plan.inherited_union",I.union_plan_text,I.union_plan_pin);
 for(const[k,v]of Object.entries(I.bound_bodies))pinned("api_body."+k,v.text,v.pin);
 pinned("root.discovery_code",I.root_code,I.root_code_pin);
 eq("root.discovery_code_known",I.root_code_pin.git_blob,"2f1960f2b52bfcfd3fb32532c2077a9044a074d5");
 eq("root.discovery_record_known",I.root_record_pin.git_blob,"284569b4c7bb5f1e0699be5744d0f33f005c7f0a");
 eq("selected.public_theorems",[...I.source.matchAll(/^theorem (\w+)/gm)].map(m=>m[1]),I.expected_theorem_names);
 eq("selected.full_theorem_count",(I.audit.match(/^example /gm)||[]).length,3);
 eq("selected.full_audit_prints",(I.audit.match(/^#print axioms /gm)||[]).length,2);
 eq("selected.imported_prints",(I.imported_audit.match(/^#print axioms /gm)||[]).length,2);
 for(const n of I.expected_theorem_names){
  test("audit.full_call."+n,I.audit.includes("_root_."+I.namespace+"."+n));
  test("audit.imported_query."+n,I.imported_audit.includes("#print axioms "+I.namespace+"."+n));
 }
 eq("type.four_layer_endpoint",publicHeader(I.source,I.expected_theorem_names[0]),I.expected_first_statement);
 eq("type.original_caller_endpoint",publicHeader(I.source,I.expected_theorem_names[1]),I.expected_caller_statement);
 const oldHeader=publicHeader(I.bound_bodies.original_source.text,"previous_thirteen_five_nine_fifteen");
 const renamed=oldHeader.replace("previous_thirteen_five_nine_fifteen","previous_thirteen_five_nine_fifteen_first_bit").replace("ThirteenFiveNineFifteenEarlierAt","ThirteenFiveNineFifteenFirstBitAt");
 eq("type.original_entry_literal",publicHeader(I.source,I.expected_theorem_names[1]),renamed);
 const oldBody=definitionBody(I.bound_bodies.original_source.text,"ThirteenFiveNineFifteenEarlierAt","previous_thirteen_five_nine_fifteen");
 const newBody=definitionBody(I.source,I.expected_predicate,I.expected_theorem_names[1]);
 eq("predicate.original_body_bound",oldBody,I.definition_inverse.original_body);
 eq("predicate.selected_body_bound",newBody,I.definition_inverse.selected_body);
 test("predicate.whole_inverse",newBody.endsWith(I.definition_inverse.removed_suffix)&&newBody.slice(0,-I.definition_inverse.removed_suffix.length)===oldBody);
 const marker="(W a k : Nat),";const oldFields=oldBody.slice(oldBody.indexOf(marker)+marker.length).trim().split(/\s+∧\s+/);
 const newFields=newBody.slice(newBody.indexOf(marker)+marker.length).trim().split(/\s+∧\s+/);
 eq("predicate.original_field_count",oldFields.length,86);eq("predicate.selected_field_count",newFields.length,87);
 for(let i=0;i<86;i++)eq("predicate.literal_field."+i,newFields[i],oldFields[i]);
 eq("predicate.only_added_field",newFields[86],"(u=1 → a=1)");
 const expanded=I.audit.match(/=\n  \(\n([\s\S]*?)\n  \) := rfl/);
 eq("audit.full_expanded_predicate",expanded?expanded[1]:null,newBody);
 const initialNames=["currentCan","currentHead","currentBit","currentRoom","currentClock","y","K","z","R","w","W","a","k"];
 const oldNames=Array.from({length:86},(_,i)=>"f"+String(i).padStart(2,"0"));
 const destruct=I.source.match(/rcases history with ⟨([^⟩]*)⟩/);
 eq("witness.original_destructuring",destruct?destruct[1].split(",").map(s=>s.trim()):null,[...initialNames,...oldNames]);
 const idx=I.source.lastIndexOf("\n  exact ⟨");const closing=I.source.indexOf("⟩",idx);
 const reconstructed=I.source.slice(idx+"\n  exact ⟨".length,closing).split(",").map(s=>s.trim());
 eq("witness.full_reconstruction",reconstructed,[...initialNames,...oldNames,"selectedBit"]);
 eq("witness.original_parent_calls",(I.source.match(/\.previous_thirteen_five_nine_fifteen\b/g)||[]).length,1);
 test("witness.no_reselection",!I.source.includes("previous_columns")&&!I.source.includes("actual_nongrowing"));
 test("witness.terminal_equations_all_retained",oldFields.slice(83).every(f=>newBody.includes(f)));
 test("witness.sixth_emissions_all_retained",oldFields.slice(80,83).every(f=>newBody.includes(f)));
 test("clock.numeric_same_own_age",I.source.includes("DecimalWidthGrowth.numeric196_width_bounds (t-3)"));
 test("clock.canonical_same_width",I.source.includes("w otherDigits W otherWidth f55 otherCan).1"));
 test("clock.original_width11",oldFields[2]==="11≤W");
 test("clock.public_ancestry_guard",I.source.includes("t 4 J e (by omega) can lowOneHeads member"));
 test("clock.no_new_caller_time_premise",!I.expected_caller_statement.includes("late")&&!I.expected_caller_statement.includes("17≤"));
 test("clock.stronger_implied_bound",2*11-7===15&&15>=14);
 const f=I.bound_bodies.foundation.text;
 test("api.numeric_width_public",f.includes("theorem numeric196_width_bounds (K : Nat) :")&&f.includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
 test("api.carry_bounded_public",f.includes("theorem carry_bounded (q : Nat → Nat) (L : Nat)")&&f.includes("∀ i, i ≤ L → carry q i ≤ 1"));
 const canonical=I.bound_bodies.canonical_supplier.text;
 test("api.canonical_unique_namespace",canonical.includes("namespace PaperSaturatedReturn"));
 test("api.canonical_unique_public",canonical.includes("theorem canonical_unique (n : Nat) (d e : Nat → Nat) (L J : Nat)")&&!canonical.includes("private theorem canonical_unique"));
 test("api.canonical_unique_full_contract",canonical.includes("(hd : Canonical n d L) (he : Canonical n e J) :\n    L = J ∧ ∀ i, i < L → d i = e i"));
 test("api.six_ancestry_public",I.bound_bodies.sixth_source.text.includes("theorem actual196_six_prefix_ancestry_closed (t k J : Nat) (e : Nat → Nat)"));
 test("api.six_ancestry_guard",I.bound_bodies.sixth_source.text.includes("(ht : k+10≤t) (he : Canonical (orbit 196 t) e J)"));
 test("api.no_imported_private_reuse",!I.source.includes("mkPrivateNameCore")&&!I.source.includes("inverseLayerClosed_sound")&&!I.source.includes("inverseLayersClosed_first"));
 test("api.prefix_definitional_bridge",I.bound_bodies.word_prefix.text.includes("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k")&&I.bound_bodies.accepted_prefix.text.includes("def cols (q : Nat → Nat) (i : Nat) : Nat → List Nat"));
 test("api.literal_append_bridge",I.source.includes("congrArg (fun xs : List Nat => xs ++ [columnSum w W 5]) oldHead"));
 const actual=new Function(I.diagnostic_code+";return checkLowOnePhysicalSubcase();")();
 eq("arithmetic.reproducible_output",actual,I.diagnostic_record);
 eq("arithmetic.original_root_records",actual.records,I.root_selected_records);
 eq("arithmetic.four_root_layers",actual.layers,I.root_selected_layers.layers);
 eq("arithmetic.values",actual.values,[6,7,8,9,15,16,17,18]);
 eq("arithmetic.weak_values_same",actual.weak_values,actual.values);
 eq("arithmetic.complete_profile_count",actual.record_count,56);
 eq("arithmetic.weak_profile_count",actual.weak_record_count,28);
 eq("arithmetic.exact_layer_counts",actual.counts,[8,5,3,3,0]);
 test("arithmetic.all_physical_equations",actual.records.every(r=>
  r.a===0&&r.u===1&&r.z===r.x%10+3+r.k&&r.y===(r.z+1)%10+(r.z+r.zc)%10&&
  r.d===r.y%10+(r.y+r.yc)%10&&Math.floor((r.x+r.wc)/10)===r.k&&
  Math.floor((r.z+r.zc)/10)===1&&Math.floor((r.y+r.yc)/10)===0&&
  [r.x,r.z,r.y,r.d].every(v=>v>=0&&v<=18)&&[r.k,r.wc,r.zc,r.yc].every(v=>v===0||v===1)));
 const parsedInitial=JSON.parse(I.source.match(/private def lowOneHeads : List \(List Nat\) := (\[[^\n]*\])/)[1]);
 eq("certificate.initial_literal",parsedInitial,actual.layers[0]);
 for(let depth=1;depth<=4;depth++){
  const re=new RegExp("private def lowOneLayer"+depth+" : List \\(List Nat\\) := (\\[[^\\n]*\\])");
  const m=I.source.match(re);eq("certificate.layer_literal."+depth,m?JSON.parse(m[1]):null,actual.layers[depth]);
  const previous=depth===1?"lowOneHeads":"lowOneLayer"+(depth-1);
  test("certificate.exact_relation."+depth,I.source.includes("inverseLayerClosed "+previous+"=lowOneLayer"+depth+" := by decide"));
 }
 eq("certificate.new_decide_count",(I.source.match(/:= by decide/g)||[]).length,4);
 test("certificate.new_four_layer_empty",actual.layers[4].length===0&&I.source.includes("inverseLayersClosed lowOneHeads 4=[]"));
 test("arithmetic.independent_coefficient_search",I.diagnostic_code.includes("for(let q=0;q<=18;q++)")&&I.diagnostic_code.includes("c(p+z)===b"));
 test("scope.no_forward_filter",!I.source.includes("FwdW3")&&!I.source.includes("ForwardPrefix"));
 test("scope.no_other_bit_pruning",newFields[86]==="(u=1 → a=1)"&&!I.source.includes("u=0 →")&&!I.source.includes("a=k"));
 test("scope.no_admissions",!/(?:^|\s)(?:sorry|admit|axiom)(?:\s|$)/m.test(I.source));
 test("scope.no_native_decide",!I.source.includes("native_decide"));
 const P=JSON.parse(I.plan_text),B=JSON.parse(I.union_plan_text),O=JSON.parse(I.original_plan_text);
 eq("plan.accepted_count",Object.keys(P.providers).length,145);eq("plan.pending_count",Object.keys(P.pending_providers).length,4);
 for(const[m,row]of Object.entries(B.providers))eq("plan.literal_accepted."+m,P.providers[m],row);
 for(const[m,row]of Object.entries(O.providers))eq("plan.literal_original124."+m,P.providers[m],row);
 const target=P.targets[I.new_module];eq("plan.target_source",target.source,I.source_pin);
 eq("plan.target_audit",target.audit,I.audit_pin);eq("plan.target_imported",target.imported_axiom_audit,I.imported_audit_pin);
 eq("plan.target_imports",target.imports,imports(I.source));
 const ownParent="P196.Direct196Overflow.BThirteenFiveNineFifteenReturn";
 eq("plan.original_parent_target_literal",P.pending_providers[ownParent].original_target_row,O.targets[ownParent]);
 const pendingTexts={[ownParent]:I.bound_bodies.original_source.text,
  "P196.DigitCarry.TerminalPrefixCylinderAncestry":I.bound_bodies.terminal_core.text,
  "P196.DigitCarry.TerminalNineGrowingCylinders":I.bound_bodies.t9_source.text,
  "P196.DigitCarry.TerminalGrowingSixthExclusion":I.bound_bodies.sixth_source.text};
 for(const[m,text]of Object.entries(pendingTexts)){
  eq("plan.actual_pending_source."+m,pin(text),{bytes:P.pending_providers[m].source.bytes,sha256:P.pending_providers[m].source.sha256,git_blob:P.pending_providers[m].source.git_blob});
  eq("plan.actual_pending_imports."+m,imports(text),P.pending_providers[m].imports);
  test("plan.pending_qualification."+m,/SOURCE_ONLY/.test(P.pending_providers[m].status));
 }
 const all={...P.providers,...P.pending_providers,...P.targets},seen=new Set(),active=new Set(),order=[],missing=[],cycles=[];
 function visit(m){if(P.standard_roots.includes(m))return;if(active.has(m)){cycles.push(m);return;}if(seen.has(m))return;if(!all[m]){missing.push(m);return;}active.add(m);for(const d of all[m].imports)visit(d);active.delete(m);seen.add(m);order.push(m);}
 visit(I.new_module);eq("graph.no_missing",missing,[]);eq("graph.acyclic",cycles,[]);eq("graph.minimal_count",seen.size,150);
 eq("graph.all_nodes_reachable",[...Object.keys(all)].filter(x=>!seen.has(x)),[]);eq("graph.topological",P.topological_order,order);
 eq("graph.standard_roots",P.standard_roots,["Lean","Std"]);
 const edges=order.flatMap(m=>all[m].imports.filter(x=>all[x]).map(to=>({from:m,to})));
 eq("graph.project_edges",edges,P.project_import_edges);eq("graph.edge_count",edges.length,224);
 for(const m of order)eq("graph.import_record."+m,P.graph[m],all[m].imports);
 eq("authority.original_qualifications",P.historical_authority_provenance,B.historical_authority_provenance);
 eq("authority.null_object_qualification",P.object_metadata_qualification,B.object_metadata_qualification);
 test("coordination.actual_readback",I.coordination_whole_readback&&I.coordination_comment_id===8216692936);
 eq("actions.native",I.native_actions,0);eq("actions.old_provider_replays",I.accepted_provider_replays,0);
 eq("actions.restorations",I.provider_restorations,0);eq("actions.ref_mutations",I.ref_mutations,0);
 return{schema:"p196.case100.first-bit.executed-author-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"STATIC_FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source:I.source_pin,audit:I.audit_pin,plan:I.plan_pin,qualification:"Author checks are not an independent peer or Lean/kernel acceptance. Original145 provider proofs and existing finite certificates were not executed.",native_actions:0,accepted_provider_replays:0,object_acquisitions:0};
}
