
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function verifyIndependentComposition(I,D) {
 const F=I.files,S=F.source,U=F.audit,A=JSON.parse(F.API),T=JSON.parse(F.fullType),V=JSON.parse(F.inverse),checks=[];
 const need=(c,m)=>{if(!c)throw Error(m);},eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,p)=>s.split(p).length-1;
 const test=(name,fn)=>{try{checks.push({name,status:"PASS",evidence:fn()??null});}catch(e){checks.push({name,status:"FAIL",error:e.message});}};
 const binders=h=>{let s=h.replace(/^theorem \S+/,"").trimStart(),a=[];while(s.startsWith("(")){let n=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")n++;if(s[i]===")")n--;if(n===0){end=i;break;}}need(end>=0,"binder end");const b=s.slice(1,end),c=b.indexOf(":");need(c>0,"binder type");a.push(...b.slice(0,c).trim().split(/\s+/));s=s.slice(end+1).trimStart();}need(s.startsWith(":"),"result boundary");return a;};
 const header=T.endpoint.full_type,e=T.endpoint;
 test("All five supplied file identities",()=>{for(const[k,p]of Object.entries(I.pins))need(gitBlob(F[k])===p,k);return I.pins;});
 test("Exactly one predicate and one ordinary public theorem",()=>{need(count(S,"\ndef ")===1&&count(S,"\ntheorem ")===1,"declarations");need(S.includes("namespace "+A.module+"\n")&&S.endsWith("end "+A.module+"\n"),"namespace");need(!/\b(sorry|admit|axiom|unsafe|native_decide|run_tac|elab|macro|by_contra|congrArg2)\b/.test(S),"ordinary source");need(!S.includes("canonical_exists")&&!S.includes("∃")&&!S.includes("Exists"),"no extra representatives");return{module:A.module,theorems:1,predicates:1};});
 test("Exact public10 caller header and argument order",()=>{need(count(S,header+" := by")===1,"literal full header");need(eq(binders(header),["k","d","L","hk","hd","hL","h0","h1","h2","h3"]),"ten args");need(eq(A.endpoint,e),"API endpoint");return{arguments:binders(header),full_header_git_blob:gitBlob(header)};});
 test("Same canonical target with minimum k4 and width4",()=>{I.expected_input_lines.forEach(l=>need(header.includes(l),l));need(header.includes("(hd : Canonical (orbit 196 k) d L)"),"same canonical");need(header.includes("(hk : 4 ≤ k)")&&header.includes("(hL : 4 ≤ L)"),"boundaries");return{same:["k","d","L","hd"],minimum_k:4,minimum_L:4};});
 test("Predicate definition is exactly five necessary conjunctions",()=>{const def=T.predicate.definition;need(S.includes(def)&&eq(T.predicate,A.predicate),"exact predicate");const tuples=[...def.matchAll(/\(q 1 = (\d+) ∧ q 2 = (\d+) ∧ q 3 = (\d+)\)/g)].map(m=>m.slice(1).map(Number));need(eq(tuples,[[5,0,9],[5,9,9],[14,0,9],[14,0,18],[14,9,9]]),"five tuples");need(eq(tuples,T.predicate.ordered_triples),"recorded order");return tuples;});
 test("Unspecialized full10 imported example and both axiom print sites",()=>{need(count(U,header.replace("theorem "+e.name,"example")+" := by")===1,"full example");need(U.includes("#check @"+e.fully_qualified_name),"unspecialized");need(U.includes("exact "+e.fully_qualified_name+" "+e.argument_names.join(" ")),"ten explicitargs");need(count(U,"#print axioms "+e.fully_qualified_name+"\n")===1&&count(S,"#print axioms "+e.name+"\n")===1,"audit");return{arguments:10,selected_endpoints:1};});
 for(const f of V.files)test("Full creation/inverse "+f.key,()=>{let s=f.before;need(gitBlob(s)===f.before_git_blob,"before");for(const p of f.stages){need(s.slice(p.position,p.position+p.from.length)===p.from,"before span");s=s.slice(0,p.position)+p.to+s.slice(p.position+p.from.length);}need(s===f.after&&s===F[f.key]&&gitBlob(s)===f.after_git_blob,"whole forward");for(const p of [...f.stages].reverse()){need(s.slice(p.position,p.position+p.to.length)===p.to,"after span");s=s.slice(0,p.position)+p.from+s.slice(p.position+p.to.length);}need(s===f.before,"whole inverse");return{before:f.before_git_blob,after:f.after_git_blob,stages:f.stages.length};});
 const depDetails=[];
 for(const d of I.dependencies)test("Exact public imported endpoint "+d.endpoint.split(".").at(-1),()=>{need(gitBlob(d.source_text)===d.source,"dependency source");need(count(d.source_text,d.full_type+" := by")===1,"actual header");need(binders(d.full_type).length===d.explicit_arguments,"arity");const local=d.endpoint.split(".").at(-1);need(count(S,local+"\n")===1,"one call");need(d.full_type.includes("(hd : Canonical (orbit 196 k) d L)"),"same target");depDetails.push({endpoint:d.endpoint,source:d.source,args:d.explicit_arguments,minimum_k:d.minimum_time,minimum_L:d.minimum_width});return depDetails.at(-1);});
 const branches=[
 {tuple:[5,0,9],result:"retained",position:0,line:"exact Or.inl ⟨h15, h20, h39⟩"},
 {tuple:[5,0,18],result:"excluded",call:"actual196_ten_five_zero_eighteen_impossible",args:"k d L hk hd hL h0 h15 h20 h318",minimum:4},
 {tuple:[5,9,9],result:"retained",position:1,line:"exact Or.inr (Or.inl ⟨h15, h29, h39⟩)"},
 {tuple:[5,9,18],result:"excluded",call:"actual196_ten_five_nine_eighteen_impossible",args:"k d L hk2 hd hL h0 h15 h29 h318",minimum:2},
 {tuple:[14,0,9],result:"retained",position:2,line:"exact Or.inr (Or.inr (Or.inl ⟨h114, h20, h39⟩))"},
 {tuple:[14,0,18],result:"retained",position:3,line:"exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h114, h20, h318⟩)))"},
 {tuple:[14,9,9],result:"retained",position:4,line:"exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h114, h29, h39⟩)))"},
 {tuple:[14,9,18],result:"excluded",call:"actual196_ten_fourteen_nine_eighteen_impossible",args:"k d L hk1 hd hL h0 h114 h29 h318",minimum:1}
 ];
 for(const b of branches)test("Boolean proof branch "+b.tuple.join("/"),()=>{if(b.result==="retained"){need(count(S,b.line)===1,"exact constructor");need(eq(T.predicate.ordered_triples[b.position],b.tuple),"target disjunct");need(count(b.line,"Or.inr")===b.position,"inr depth");need(count(b.line,"Or.inl")===(b.position===4?0:1),"inl leaf");}else{need(count(S,b.call+"\n              "+b.args)===1,"exact full call");const d=I.dependencies.find(x=>x.endpoint.endsWith("."+b.call));need(d&&d.minimum_time===b.minimum&&d.minimum_width===4,"needed bounds");need(b.args.split(" ").length===d.explicit_arguments,"call arity");}return b;});
 test("Eight disjunction combinations are exhaustive and disjoint",()=>{const all=[];for(const x of [5,14])for(const y of [0,9])for(const z of [9,18])all.push([x,y,z]);need(eq(all,branches.map(b=>b.tuple)),"complete Cartesian choices");need(new Set(branches.map(b=>b.tuple.join(","))).size===8,"unique");need(count(S,"rcases h1 with h15 | h114")===1&&count(S,"rcases h2 with h20 | h29")===2&&count(S,"rcases h3 with h39 | h318")===4,"split tree");need(branches.filter(b=>b.result==="retained").length===5&&branches.filter(b=>b.result==="excluded").length===3,"partition");return{boolean_cases:all,scalar_search:false};});
 test("Age1 and age2 follow hk4 without new caller assumptions",()=>{need(S.includes("have hk1 : 1 ≤ k := by omega")&&S.includes("have hk2 : 2 ≤ k := by omega"),"derived bounds");need(!binders(header).includes("hk1")&&!binders(header).includes("hk2"),"not assumed");need(1<=4&&2<=4,"Nat monotone lower bounds");return{given:4,derived:[1,2]};});
 test("Width5 and fifth-column hypotheses occur only inside result implication",()=>{need(header.indexOf("(5 ≤ L →")>header.indexOf("OuterTenNecessaryPrefixCases"),"result-side");need(!binders(header).includes("hL5")&&!binders(header).includes("h40"),"not inputs");need(S.includes("intro hL5 h15 h20 h39 h40"),"negation introduced");need(header.includes("columnSum d L 4 ≠ 0"),"nonzero");return{caller_minimum_width:4,result_guard:5};});
 test("Conditional fifth-column proof uses exact11 public arguments",()=>{need(count(S,I.fifth_call)===1,"exact call");const d=I.dependencies.find(x=>x.endpoint.endsWith(".actual196_ten_five_zero_nine_zero_impossible"));need(d.minimum_time===2&&d.minimum_width===5&&d.explicit_arguments===11,"dependency guards");need(I.fifth_call.includes("k d L hk2 hd hL5 h0 h15 h20 h39 h40"),"same canonical arguments");return{source:d.source,guarded_prefix:[10,5,0,9,0],time:2,width:5};});
 test("Four direct imports resolve to actual source modules",()=>{const imp=[...S.matchAll(/^import (\S+)/gm)].map(x=>x[1]);need(eq(imp,I.expected_imports)&&eq(imp,A.imports)&&imp.length===4,"directimports");for(const m of imp)need(D[m]&&gitBlob(D[m].text)===D[m].source,"directsource");return imp;});
 test("Exact ten-node actual recursive project closure",()=>{const expected=A.project_dependency_closure,seen=new Set();for(const d of expected){need(D[d.module]&&gitBlob(D[d.module].text)===d.source,"actualsource "+d.module);const imp=[...D[d.module].text.matchAll(/^import (P196\.\S+)/gm)].map(x=>x[1]);need(eq(imp,d.imports),"actualimports "+d.module);}function visit(m){if(seen.has(m))return;seen.add(m);const d=expected.find(x=>x.module===m);need(d,"closed "+m);d.imports.forEach(visit);}A.imports.forEach(visit);need(seen.size===10&&expected.length===10,"count");return expected.map(d=>({module:d.module,source:d.source,imports:d.imports}));});
 test("No existing proof body or scalar census is repeated",()=>{need(!/carry|nextColumns|fin_cases|interval_cases|decide|native_decide/.test(S),"no local scalar proof");need(!S.includes("private theorem")&&!S.includes("private def"),"no private reconstruction");need(A.scope.new_scalar_proof_bodies===0&&A.scope.arithmetic_or_graph_census===0,"scope");return{public_calls:4,new_scalar_proofs:0,new_census:0};});
 test("Resource and ordinary namespace settings",()=>{need(eq(S.split("\n").filter(l=>l.startsWith("set_option ")),["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 2000000"]),"options");need(S.includes("open DecimalDigits FoldedDecimal Lychrel196"),"foundation namespaces");return{autoImplicit:false,Elab_async:false,maxRecDepth:100000,maxHeartbeats:2000000};});
 test("Source-only status and necessary-only result",()=>{need(A.status==="SOURCE_ONLY_NATIVE_PENDING"&&A.native_executions===0&&A.provider_actions===0&&A.ref_actions===0,"source status");need(A.scope.no_occurrence_or_membership_assertion&&A.scope.no_existence_assertion&&A.scope.no_P196_resolution,"limits");need(!/∃|Exists/.test(header+T.predicate.definition),"no occurrence target");return{native_pending:true,necessary_only:true,scope:"Under the explicit supplied eight-case cover; no complete orbit-cover or occurrence claim."};});
 const failures=checks.filter(x=>x.status==="FAIL");return{schema:"p196-actual-outer-ten-composition-independent-mechanical-v1",status:failures.length?"FAIL":"PASS_SOURCE_ONLY_NATIVE_PENDING",checks:checks.length,passed:checks.length-failures.length,failed:failures.length,results:checks,full_arguments:10,retained:T.predicate.ordered_triples,excluded:branches.filter(b=>b.result==="excluded").map(b=>b.tuple),dependent_public_types:depDetails,proof_enumeration:"Only the eight already-stated Boolean alternatives were compared; no carry enumeration, graph census, witness search or accepted proof execution.",actions:{native:0,Python:0,Lean:0,provider:0,refs:0}};
}
