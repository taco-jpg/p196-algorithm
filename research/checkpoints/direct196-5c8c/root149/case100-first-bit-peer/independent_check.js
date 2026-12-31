function utf8(s){const o=[];for(let i=0;i<s.length;i++){let c=s.charCodeAt(i);if(c>=0xd800&&c<=0xdbff){const d=s.charCodeAt(i+1);if(d>=0xdc00&&d<=0xdfff){c=0x10000+((c-0xd800)<<10)+(d-0xdc00);i++;}else c=0xfffd;}else if(c>=0xdc00&&c<=0xdfff)c=0xfffd;if(c<128)o.push(c);else if(c<2048)o.push(192|(c>>6),128|(c&63));else if(c<65536)o.push(224|(c>>12),128|((c>>6)&63),128|(c&63));else o.push(240|(c>>18),128|((c>>12)&63),128|((c>>6)&63),128|(c&63));}return o;}
function padded(a){const n=a.length,b=a.slice();b.push(128);while(b.length%64!==56)b.push(0);const hi=Math.floor(n/0x20000000),lo=(n*8)>>>0;for(let s=24;s>=0;s-=8)b.push((hi>>>s)&255);for(let s=24;s>=0;s-=8)b.push((lo>>>s)&255);return b;}
function hex(a){return a.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
function rol(x,n){return (x<<n)|(x>>>(32-n));} function ror(x,n){return (x>>>n)|(x<<(32-n));}
function sha1(data){const b=padded(data);let h=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[a,c,d,e,f]=h;for(let i=0;i<80;i++){let q,k;if(i<20){q=(c&d)|(~c&e);k=0x5a827999;}else if(i<40){q=c^d^e;k=0x6ed9eba1;}else if(i<60){q=(c&d)|(c&e)|(d&e);k=0x8f1bbcdc;}else{q=c^d^e;k=0xca62c1d6;}const t=(rol(a,5)+q+f+k+w[i])|0;f=e;e=d;d=rol(c,30);c=a;a=t;}h=h.map((v,i)=>(v+[a,c,d,e,f][i])|0);}return hex(h);}
function sha256(data){const k=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];const b=padded(data);let h=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];for(let p=0;p<b.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=(b[p+4*i]<<24)|(b[p+4*i+1]<<16)|(b[p+4*i+2]<<8)|b[p+4*i+3];for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(ror(x,7)^ror(x,18)^(x>>>3))+w[i-7]+(ror(y,17)^ror(y,19)^(y>>>10)))|0;}let[a,c,d,e,f,g,j,l]=h;for(let i=0;i<64;i++){const t1=(l+(ror(f,6)^ror(f,11)^ror(f,25))+((f&g)^(~f&j))+k[i]+w[i])|0;const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&c)^(a&d)^(c&d)))|0;l=j;j=g;g=f;f=(e+t1)|0;e=d;d=c;c=a;a=(t1+t2)|0;}h=h.map((v,i)=>(v+[a,c,d,e,f,g,j,l][i])|0);}return hex(h);}
function pin(s){const b=typeof s==="string"?utf8(s):s;return {bytes:b.length,sha256:sha256(b),blob:sha1(utf8("blob "+b.length+"\0").concat(b))};}






function reviewCase100(I) {
  const checks=[];
  function check(id,ok,detail) { checks.push({id,pass:!!ok,...(!ok?{detail}: {})}); }
  const canon=x=>JSON.stringify(x,(_,v)=>v&&typeof v==="object"&&!Array.isArray(v)?Object.fromEntries(Object.keys(v).sort().map(k=>[k,v[k]])):v);
  const eq=(a,b)=>canon(a)===canon(b);
  function clean(s) {
    let out="",depth=0,line=false,quoted=false;
    for(let i=0;i<s.length;i++){
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;i++;}else if(c==="-"&&n==="/"){depth--;i++;}else if(c==="\n")out+="\n";continue;}
      if(!quoted&&c==="-"&&n==="-"){line=true;i++;continue;}
      if(!quoted&&c==="/"&&n==="-"){depth=1;i++;continue;}
      if(c==='"'&&s[i-1]!=="\\")quoted=!quoted;
      out+=c;
    }
    return out;
  }
  const norm=s=>clean(s).replace(/\s+/g,"").replaceAll("_root_.","");
  const imports=s=>[...clean(s).matchAll(/^import\s+([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const P=JSON.parse(I.plan_text),O=JSON.parse(I.original124_plan_text),U=JSON.parse(I.inherited145_union_text);
  const rows={...P.providers,...P.pending_providers,...P.targets};
  const S=I.source_bodies[I.selected_module],A=I.audit,IA=I.imported_audit;
  function matches(body,p) {const q=pin(body);return q.bytes===p.bytes&&q.sha256===p.sha256&&q.blob===(p.git_blob||p.blob);}
  for(const [k,b]of Object.entries({source:S,audit:A,imported_audit:IA,plan:I.plan_text}))check("selected_exact_"+k,matches(b,I.selected_pins[k]));
  check("source_dictionary_exact_project_nodes",eq(Object.keys(I.source_bodies).sort(),Object.keys(rows).sort()));
  check("count_145_inherited_4_pending_1_target",Object.keys(P.providers).length===145&&Object.keys(P.pending_providers).length===4&&Object.keys(P.targets).length===1);
  check("count_150_nodes",Object.keys(rows).length===150&&P.node_count===150);
  check("145_literal_inherited_union_rows",eq(Object.keys(P.providers).sort(),Object.keys(U.providers).sort()));
  for(const [m,r]of Object.entries(P.providers))check("inherited_row_literal:"+m,eq(r,U.providers[m]));
  check("original124_count",Object.keys(O.providers).length===124);
  for(const [m,r]of Object.entries(O.providers))check("original124_whole_row:"+m,eq(r,P.providers[m]));
  const present=Object.values(P.providers).filter(r=>r.object).length;
  check("authority_124_object_rows_21_historical_null",present===124&&Object.values(P.providers).filter(r=>r.object===null).length===21);
  for(const [m,r]of Object.entries(P.providers).filter(([m,r])=>!r.object))
    check("historical_null_status_preserved:"+m,r.verification_status==="HISTORICAL_ACCEPTANCE_REPORTED_RAW_OBJECT_METADATA_UNOBSERVED"&&r.object===null&&r.authority?.raw_object_pin===null);
  for(const [m,r]of Object.entries(P.pending_providers))check("pending_not_admitted:"+m,r.object===null&&/SOURCE_ONLY/.test(r.status));
  const topo=P.topological_order,ord=new Map(topo.map((m,i)=>[m,i]));
  check("topological_node_set",topo.length===150&&new Set(topo).size===150&&eq([...topo].sort(),Object.keys(rows).sort()));
  const edges=[],external=[];
  for(const [m,r]of Object.entries(rows)){
    const body=I.source_bodies[m];
    check("source_identity:"+m,matches(body,r.source));
    const im=imports(body);
    check("source_imports_equal_row:"+m,eq(im,r.imports));
    check("source_imports_equal_graph:"+m,eq(im,P.graph[m]));
    for(const d of im){
      if(rows[d]){edges.push({from:m,to:d});check("dependency_before_user:"+m+"->"+d,ord.get(d)<ord.get(m));}
      else{external.push({from:m,to:d});check("standard_external_only:"+m+"->"+d,["Lean","Std"].includes(d));}
    }
  }
  check("224_exact_project_edges",edges.length===224&&eq(edges.map(e=>e.from+"->"+e.to).sort(),P.project_import_edges.map(e=>e.from+"->"+e.to).sort()));
  const reached=new Set();function walk(m){if(reached.has(m)||!rows[m])return;reached.add(m);for(const d of P.graph[m])walk(d);}
  walk(I.selected_module);check("complete_minimal_closure",reached.size===150);
  check("external_roots_literal",eq(P.standard_roots,["Lean","Std"]));
  const api={};for(const [k,v]of Object.entries(I.api_bindings)){api[k]=I.source_bodies[v.module];check("api_pin:"+k,matches(api[k],v.pin));}
  const names=[...clean(S).matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]);
  const expectedNames=["actual196_no_low_one_sixth_late","previous_thirteen_five_nine_fifteen_first_bit"];
  check("exact_two_public_theorems",eq(names,expectedNames));
  const defs=[...clean(S).matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]);
  check("one_public_predicate",eq(defs,["ThirteenFiveNineFifteenFirstBitAt"]));
  check("no_proof_holes_custom_axioms_or_unsafe_tactics",!/\b(sorry|admit|native_decide|unsafe|by_contra)\b|^\s*axiom\s/m.test(clean(S)));
  check("no_private_provider_alias_bypass",!/_private\.|private_prefix/.test(clean(S)));
  function theoremHeader(s,name){
    const start=clean(s).indexOf("theorem "+name);
    if(start<0)throw Error("missing declaration "+name);
    const from=start+("theorem "+name).length,end=clean(s).indexOf(":=",from);
    if(end<0)throw Error("missing theorem body "+name);
    return clean(s).slice(from,end).trim();
  }
  const examples=clean(A).split(/\n(?=example )/).filter(s=>s.startsWith("example "));
  check("audit_three_examples",examples.length===3);
  for(let i=0;i<2;i++){
    const sh=theoremHeader(S,names[i]).replaceAll("ThirteenFiveNineFifteenFirstBitAt",I.selected_namespace+".ThirteenFiveNineFifteenFirstBitAt");
    const ah=examples[i].slice("example".length,examples[i].indexOf(":=")).trim();
    check("full_public_type_audit_"+names[i],norm(sh)===norm(ah));
    check("audit_applies_exact_endpoint_"+names[i],norm(examples[i].slice(examples[i].indexOf(":=")+2)).startsWith(I.selected_namespace+"."+names[i]));
  }
  const oldHeader=theoremHeader(api.original_source,"previous_thirteen_five_nine_fifteen");
  const selectedHeader=theoremHeader(S,names[1]).replaceAll("ThirteenFiveNineFifteenFirstBitAt","ThirteenFiveNineFifteenEarlierAt");
  check("caller_type_no_new_premise",norm(oldHeader)===norm(selectedHeader));
  function definitionBody(s,name,next){
    const text=clean(s),start=text.indexOf("def "+name),body=text.indexOf(": Prop :=",start)+": Prop :=".length;
    return text.slice(body,text.indexOf("\ntheorem "+next,body)).trim();
  }
  const oldBody=definitionBody(api.original_source,"ThirteenFiveNineFifteenEarlierAt","previous_thirteen_five_nine_fifteen");
  const newBody=definitionBody(S,"ThirteenFiveNineFifteenFirstBitAt",names[1]);
  const suffix=" ∧\n    (u=1 → a=1)";
  check("literal_predicate_one_suffix_only",newBody===oldBody+suffix);
  const beginInner=b=>b.slice(b.indexOf("    a<2")).split("∧").map(x=>x.trim());
  const oldFields=beginInner(oldBody),newFields=beginInner(newBody);
  check("inner_field_counts_86_87",oldFields.length===86&&newFields.length===87);
  for(let i=0;i<86;i++)check("retained_inner_field_"+i,oldFields[i]===newFields[i]);
  check("only_new_field_exact",newFields[86]==="(u=1 → a=1)");
  check("whole_original_outer_body_literal",oldBody.slice(0,oldBody.indexOf("    a<2"))===newBody.slice(0,newBody.indexOf("    a<2")));
  const third=examples[2],marker="\n  (\n",bs=third.indexOf(marker)+marker.length,be=third.lastIndexOf("\n  ) := rfl");
  check("expanded_predicate_rfl_audit",bs>=marker.length&&be>bs&&norm(third.slice(bs,be))===norm(newBody));
  const fullEnds=expectedNames.map(n=>I.selected_namespace+"."+n);
  for(const [tag,text]of Object.entries({source:S,audit:A,imported:IA})){
    const queries=[...clean(text).matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].includes(".")?x[1]:I.selected_namespace+"."+x[1]);
    check("exact_axiom_query_targets_"+tag,eq(queries,fullEnds));
  }
  const unpack=S.match(/rcases history with ⟨([\s\S]*?)⟩/)[1].replace(/\s/g,"").split(",");
  const constructs=[...S.matchAll(/exact ⟨(currentCan[\s\S]*?)⟩/g)];
  const pack=constructs.at(-1)[1].replace(/\s/g,"").split(",");
  check("same_all_constructor_arguments",eq(pack.slice(0,-1),unpack)&&pack.at(-1)==="selectedBit");
  check("exact_eight_same_witnesses",eq(unpack.slice(5,13),["y","K","z","R","w","W","a","k"]));
  check("original_fields_in_order",eq(unpack.slice(13),Array.from({length:86},(_,i)=>"f"+String(i).padStart(2,"0"))));
  check("one_parent_theorem_call",(S.match(/\.previous_thirteen_five_nine_fifteen\s/g)||[]).length===1);
  const fieldExpect={
    1:"k<2",2:"11≤W",30:"Canonical (orbit 196 (t-2)) z R",
    31:"Admissible R (columnSum z R)",55:"Canonical (orbit 196 (t-3)) w W",56:"Admissible W (columnSum w W)",
    62:"wordPrefix (columnSum w W) 5=[12,3+9*a,13,9,1+2*u]",
    80:"columnSum z R 5=(columnSum w W 5)%10+(1+2*u+k)",
    83:"SevenColumn.carry (columnSum w W 5) (carry (columnSum w W) (W-6))=k",
    84:"SevenColumn.carry (columnSum z R 5) (carry (columnSum z R) (R-6))=u"};
  for(const [i,e]of Object.entries(fieldExpect))check("called_physical_field_"+i,norm(oldFields[+i])===norm(e));
  check("canonical_unique_exact_full_type",norm(theoremHeader(api.canonical_supplier,"canonical_unique"))===norm("(n : Nat) (d e : Nat → Nat) (L J : Nat) (hd : Canonical n d L) (he : Canonical n e J) : L = J ∧ ∀ i, i < L → d i = e i"));
  check("numeric_bounds_exact_full_type",norm(theoremHeader(api.foundation,"numeric196_width_bounds"))===norm("(K : Nat) : ∃ e W, Canonical (Lychrel196.orbit 196 K) e W ∧ K+11 ≤ 4*W ∧ 2*W ≤ K+7"));
  check("carry_bounded_exact_full_type",norm(theoremHeader(api.foundation,"carry_bounded"))===norm("(q : Nat → Nat) (L : Nat) (hq : ∀ i, i < L → q i ≤ 18) : ∀ i, i ≤ L → carry q i ≤ 1"));
  check("six_ancestry_exact_full_type",norm(theoremHeader(api.sixth_source,"actual196_six_prefix_ancestry_closed"))===norm("(t k J : Nat) (e : Nat → Nat) (ht : k+10≤t) (he : Canonical (orbit 196 t) e J) (ps : List (List Nat)) (hp : cols (columnSum e J) 0 6∈ps) : ∃ d K, Canonical (orbit 196 (t-k)) d K ∧ cols (columnSum d K) 0 6∈inverseLayersClosed ps k"));
  check("canonical_join_same_time_and_row",S.includes("w otherDigits W otherWidth f55 otherCan").valueOf()&&S.includes("numeric196_width_bounds (t-3)"));
  check("old_width_implies_clock15_then14",2*11-7===15&&15>=4+10);
  check("own_clock_not_exposed_as_caller_input",!/late|14≤|15≤/.test(selectedHeader));
  check("physical_next_carries_not_free",S.includes("carry_bounded (columnSum w W) W f56.2.2.1 (W-6)")&&S.includes("carry_bounded (columnSum z R) R f31.2.2.1 (R-6)"));
  check("fixed_prefix_definitions_recursive",norm(api.word_prefix).includes(norm("def wordPrefix (q : Nat → Nat) (k : Nat) : List Nat := segment q 0 k"))&&norm(api.accepted_prefix).includes(norm("def cols (q : Nat → Nat) (i : Nat) : Nat → List Nat | 0 => [] | n+1 => q i :: cols q (i+1) n")));
  check("six_head_definitional_append",S.includes("congrArg (fun xs : List Nat => xs ++ [columnSum w W 5]) oldHead"));
  const namedLayers=["lowOneHeads","lowOneLayer1","lowOneLayer2","lowOneLayer3","lowOneLayer4"];
  const layers=namedLayers.map(n=>{
    const m=S.match(new RegExp("private def "+n+" : List \\(List Nat\\) := ([^\\n]+)"));
    if(!m)throw Error("missing literal layer "+n);return JSON.parse(m[1]);
  });
  const values=[6,7,8,9,15,16,17,18];
  check("exact_initial_eight_heads",eq(layers[0],values.map(v=>[12,3,13,9,3,v])));
  const weak=[],full=[];
  for(let x=0;x<=18;x++)for(let k=0;k<2;k++)for(let p=0;p<2;p++)for(let r=0;r<2;r++){
    const z=x%10+3+k;
    if(Math.floor((x+p)/10)!==k||Math.floor((z+r)/10)!==1)continue;
    weak.push({k,x,wc:p,zc:r,z});
    for(let yc=0;yc<2;yc++){
      const y=(z+1)%10+(z+r)%10,d=y%10+(y+yc)%10;
      if(Math.floor((y+yc)/10)!==0)continue;
      full.push({a:0,u:1,k,x,wc:p,zc:r,yc,z,y,d,head:[12,3,13,9,3,x]});
    }
  }
  const setRows=x=>x.map(canon).sort(),weakVals=[...new Set(weak.map(x=>x.x))].sort((a,b)=>a-b);
  check("weaker_scalar_all_152_inputs_28_survivors",weak.length===28&&eq(weakVals,values));
  check("complete_physical_56_profiles",full.length===56&&eq([...new Set(full.map(x=>x.x))].sort((a,b)=>a-b),values));
  check("author_weak_rows_exact",eq(setRows(weak),setRows(I.author_new_physical_record.weak_scalar_records)));
  check("author_full_rows_exact",eq(setRows(full),setRows(I.author_new_physical_record.records)));
  check("neutral_x9_retains_both_terminal_k",weak.some(r=>r.x===9&&r.k===0)&&weak.some(r=>r.x===9&&r.k===1));
  const bitTerminal=(q,b)=>[0,1].some(z=>Math.floor((q+z)/10)===b);
  function flat(a,b,rs){
    if(!rs.length)return [[]];const out=[];
    for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++){
      if(Math.floor((q+a)/10)!==ap||Math.floor((q+bp)/10)!==b||(q+a)%10+(q+bp)%10!==rs[0])continue;
      for(const tail of flat(ap,bp,rs.slice(1)))out.push([q,...tail]);
    }return out;
  }
  function grow(p,a,b,rs){
    if(!rs.length)return bitTerminal(p,b)?[[]]:[];const out=[];
    for(let ap=0;ap<2;ap++)for(let bp=0;bp<2;bp++)for(let q=0;q<=18;q++){
      if(Math.floor((q+a)/10)!==ap||Math.floor((p+bp)/10)!==b||(q+a)%10+(p+bp)%10!==rs[0])continue;
      for(const tail of grow(q,ap,bp,rs.slice(1)))out.push([q,...tail]);
    }return out;
  }
  function roots(p){
    if(!p.length)return [[]];const out=flat(0,0,p);
    for(let q=0;q<=18;q++)if(q%10+1===p[0])for(const tail of grow(q,Math.floor(q/10),1,p.slice(1)))out.push([q,...tail]);
    return out.filter(x=>x[0]>0);
  }
  function dedupLast(xs){const seen=new Set(),out=[];for(let i=xs.length-1;i>=0;i--){const k=JSON.stringify(xs[i]);if(!seen.has(k)){seen.add(k);out.push(xs[i]);}}return out.reverse();}
  check("original_dedup_is_last_occurrence",norm(api.accepted_prefix).includes(norm("| p::rest => if p∈rest then dedup rest else p::dedup rest")));
  check("growing_terminal_same_formula",norm(api.terminal_core).includes(norm("| [] => if terminalBit p b then [[]] else []")));
  check("head10_growing_low0_not_dropped",roots([10,9,0]).some(x=>eq(x,[9,9,10])));
  check("terminal9_retains_both_carries",bitTerminal(9,0)&&bitTerminal(9,1));
  const calculated=[layers[0]],transitions=[];
  for(let i=1;i<=4;i++){
    const raw=calculated[i-1].flatMap(roots),next=dedupLast(raw);
    calculated.push(next);transitions.push({depth:i,input_count:calculated[i-1].length,raw_count:raw.length,output_count:next.length});
    check("new_layer_"+i+"_exact_order",eq(next,layers[i]));
    check("new_layer_"+i+"_author_record",eq(next,I.author_new_physical_record.layers[i]));
    check("new_layer_"+i+"_source_decide_obligation",norm(S).includes(norm("private theorem lowOneLayer"+i+"_checked : inverseLayerClosed "+namedLayers[i-1]+"="+namedLayers[i]+" := by decide")));
  }
  check("new_layer_counts_8_5_3_3_0",eq(calculated.map(x=>x.length),[8,5,3,3,0]));
  check("four_layer_composition_references_only_new_edges",norm(S).includes(norm("simp only [inverseLayersClosed,lowOneLayer1_checked,lowOneLayer2_checked,lowOneLayer3_checked,lowOneLayer4_checked,lowOneLayer4]")));
  check("new_caller_subcase_only_a0_u1",S.includes("have aZero : a=0 := by omega")&&S.includes("intro uOne")&&newFields.at(-1)==="(u=1 → a=1)");
  return {
    schema:"p196-case100-first-bit-independent-review-actual-v1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"REVIEW_CHECK_FAILURE",
    checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,
    graph:{inherited_rows:145,object_pinned_rows:124,historical_null_rows:21,pending:4,targets:1,nodes:150,project_edges:edges.length,external_edges:external.length},
    contracts:{public_theorems:2,expanded_predicate_bodies:1,retained_inner_fields:oldFields.length,selected_inner_fields:newFields.length,same_constructor_arguments:unpack.length},
    arithmetic:{weak_profiles:weak,complete_profiles:full,values,transitions,new_layers:calculated},
    api_binding_pins:I.api_bindings,
    qualification:"Independent source/API/static and new local coefficient checks only. No Lean parsing or compilation, native four-gate acceptance, provider proof replay, inherited finite-layer evaluation, object acquisition, ref or workflow action.",
    native_actions:0,accepted_provider_replays:0,accepted_certificate_executions:0
  };
}
