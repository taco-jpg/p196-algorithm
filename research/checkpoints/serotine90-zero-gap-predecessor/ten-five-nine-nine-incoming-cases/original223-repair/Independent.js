"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function independentlyVerify223Incoming(I) {
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,ok,details=null){if(!ok)throw Error(name);checks.push({name,status:"PASS",details});}
 const J=JSON.parse(I.inverse_text),files=Object.fromEntries(J.files.map(f=>[f.name,f]));
 const sf=files["ZeroGapTenFiveNineNineIncomingCases.lean"],old=sf.baseline,S=sf.selected;
 check("complete_inverse_identity",git(I.inverse_text)==="33b3139ac698cfd1b3bdd3c5c0e321b3854e8d49");
 check("exact_source_endpoints",git(old)==="8f156d132be561a302c7b55f4e4432a89765aaf2"&&git(S)==="664565342f2e866ed8baae5ecfdd45bd2e8277a3"&&
   utf8(old).length===15970&&utf8(S).length===16368,{source_added_bytes:398});
 let stages=0,positions=0;const pairs=[];
 for(const f of J.files){
  if(git(f.baseline)!==f.before_git_blob||git(f.selected)!==f.after_git_blob||
    utf8(f.baseline).length!==f.before_utf8_bytes||utf8(f.selected).length!==f.after_utf8_bytes)throw Error("file endpoints");
  let s=f.baseline;
  for(const st of f.stages){
   if(git(s)!==st.before_git_blob)throw Error("stage before");
   const actual=[];for(let a=0;(a=s.indexOf(st.old,a))>=0;a+=st.old.length)actual.push(a);
   if(!same(actual,st.positions)||actual.length!==st.occurrences)throw Error("stage positions");
   for(const pos of [...actual].reverse())s=s.slice(0,pos)+st.new+s.slice(pos+st.old.length);
   if(git(s)!==st.after_git_blob)throw Error("stage after");
   stages++;positions+=actual.length;
  }
  if(s!==f.selected)throw Error("whole forward");
  for(const st of [...f.stages].reverse()){
   for(let i=st.positions.length-1;i>=0;i--){
    const pos=st.positions[i]+i*(st.new.length-st.old.length);
    if(s.slice(pos,pos+st.new.length)!==st.new)throw Error("reverse position");
    s=s.slice(0,pos)+st.old+s.slice(pos+st.new.length);
   }
   if(git(s)!==st.before_git_blob)throw Error("reverse stage");
  }
  if(s!==f.baseline)throw Error("whole inverse");
  pairs.push({file:f.name,before:f.before_git_blob,after:f.after_git_blob,stages:f.stages.length});
 }
 check("all_five_full_inverse_pairs",pairs.length===5&&stages===5&&positions===10,{pairs,stages,positions});
 const sourceStage=sf.stages[0];
 check("only_two_literal_source_blocks",sf.stages.length===1&&sourceStage.occurrences===2&&same(sourceStage.positions,[8520,8795])&&
   sourceStage.old.startsWith("      have hq3 : q 3 = 6 ∨ q 3 = 15 := by omega\n")&&
   sourceStage.new.startsWith("      have hHigh3Cases : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega\n"));
 const declarations=s=>{
  const m=[...s.matchAll(/^(?:private )?(?:def|theorem|abbrev) ([A-Za-z0-9_']+)\b/gm)];
  return m.map((x,k)=>({name:x[1],text:s.slice(x.index,k+1<m.length?m[k+1].index:s.length)}));
 };
 const ds=declarations(old),dt=declarations(S);
 check("declaration_set_unchanged",ds.length===14&&same(ds.map(x=>x.name),dt.map(x=>x.name)),dt.map(x=>x.name));
 const changed=ds.filter((x,k)=>x.text!==dt[k].text).map(x=>x.name);
 check("thirteen_other_declarations_byte_exact",same(changed,["nearest_growing_profile"]),{changed,unchanged:13});
 const p=dt.find(x=>x.name==="nearest_growing_profile").text,bp=ds.find(x=>x.name==="nearest_growing_profile").text;
 check("changed_private_statement_exact",bp.split(" := by")[0]===p.split(" := by")[0]&&p.includes("(hL : 4 ≤ L)"));
 check("all_five_profile_definitions_exact",ds.filter(x=>x.text.startsWith("def ")).length===5&&
   ds.filter(x=>x.text.startsWith("def ")).every(x=>dt.find(y=>y.name===x.name).text===x.text));
 check("prelude_imports_options_exact",old.slice(0,old.indexOf("def NongrowingProfile"))===S.slice(0,S.indexOf("def NongrowingProfile"))&&
   same(S.split("\n").filter(x=>x.startsWith("import ")),[
    "import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes",
    "import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"]));
 const occurrences=(s,x)=>s.split(x).length-1;
 check("actual_low_and_reflected_bounds_retained",["1","2","3","4"].every(k=>p.includes("have hlow"+k+" := carry_bounded q L hq.2.2.1 "+k+" (by omega)"))&&
   p.includes("have hh3 := carry_bounded q L hq.2.2.1 (L-3) (by omega)")&&
   p.includes("obtain ⟨hb3, hh4, ht3⟩ := actual_column_bounds q L 3 hq (by omega)"));
 check("existing_literal_index_normalization_exact",p.includes("change 9 = (q 3 + carry q 3) % 10 +\n    (q 2 + carry q (L-3)) % 10 at he3")&&
   p.includes("rw [ix3] at hh4 ht3")&&p.includes("have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl"));
 check("each_old_branch_splits_the_actual_high_bit",occurrences(p,"have hHigh3Cases : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega")===2&&
   occurrences(p,"rcases hHigh3Cases with hHigh3Zero | hHigh3One")===2);
 check("both_equations_rewritten_in_every_new_branch",occurrences(p,"rw [hHigh3Zero] at he3 ht3")===2&&
   occurrences(p,"rw [hHigh3One] at he3 ht3")===2&&
   occurrences(p,"rw [hq2, hl3] at he3")===2&&occurrences(p,"rw [hl3] at hl4eq")===2);
 check("outputs_keep_actual_carry_equality_witnesses",occurrences(p,"exact Or.inl ⟨hsix, by omega, hHigh3Zero⟩")===2&&
   occurrences(p,"exact Or.inr ⟨hfifteen, by omega, hHigh3One⟩")===2&&
   p.includes("exact ⟨hL, hq0, hq1, hl1, hl2, hh1, hcases, htail⟩"));
 check("public_proof_and_print_byte_exact",ds.find(x=>x.name==="two_incoming_ten_five_nine_nine_cases").text===
   dt.find(x=>x.name==="two_incoming_ten_five_nine_nine_cases").text);
 check("all_fourteen_saved_unchanged_inputs_authenticated",Object.keys(I.unchanged).length===14&&
   Object.values(I.unchanged).every(x=>git(x.body)===x.git_blob));
 const D=JSON.parse(I.unchanged.diagnostic.body),tail=D.build_phase.diagnostic_tail;
 check("saved_actual223_failure_binding",I.unchanged.diagnostic.git_blob==="a3f1b15edb2a01d437a0641b6ecbdb510eec4719"&&
   D.run_id==="51917189506"&&D.source_commit==="9925838a716b3d5154344f5681b5e842a964b348"&&
   D.build_phase.status==="failed"&&D.build_phase.returncode===1);
 check("both_actual_error_locations_match_replaced_leaves",["201:42","208:42"].every(x=>tail.includes("ZeroGapTenFiveNineNineIncomingCases.lean:"+x+": omega could not prove the goal:"))&&
   [200,207].every(k=>old.split("\n")[k].trim()==="have hq3 : q 3 = 6 ∨ q 3 = 15 := by omega"));
 check("repair_targets_reported_symbolic_delayed_quotients",tail.includes("(3 + carry q (L - 3)) / 10")&&
   tail.includes("(12 + carry q (L - 3)) / 10")&&tail.includes("sorryAx"),"The failed source remains failed; no acceptance follows from the repair.");
 check("only_eight_metadata_source_pin_substitutions",J.files.slice(1).every(f=>f.selected===f.baseline.split(I.baseline_source).join(I.selected_source))&&
   J.files.slice(1).reduce((n,f)=>n+f.stages[0].occurrences,0)===8);
 const A=JSON.parse(files["api.json"].selected),thin=JSON.parse(files["thinApi.json"].selected),full=JSON.parse(files["fullApi.json"].selected);
 check("primary_API_selected_identity",files["api.json"].after_git_blob==="afc37ee97aad2862de43c6e015a360b46c8c6969"&&
   A.modules.generic.source_git_blob===I.selected_source&&A.modules.numeric.direct_imports[0].source_git_blob===I.selected_source&&
   A.modules.numeric.source_git_blob==="a721abf6a487bf1b5b31e2ccbb5b186e5252f22d");
 check("all_primary_types_unchanged",same(A.endpoints,JSON.parse(I.unchanged.types.body).endpoints)&&
   I.unchanged.types.git_blob==="eb20cfe9ff99a8e1d5a599f8945d50891f539c7f");
 function arity(h){
  let depth=0,start=0,count=0;
  for(let i=0;i<h.length;i++){if(h[i]==="("){if(depth++===0)start=i+1;}else if(h[i]===")"&&--depth===0){
   const x=h.slice(start,i),k=x.indexOf(":");if(k>=0)count+=x.slice(0,k).trim().split(/\s+/).length;
  }}
  return count;
 }
 const groups=[
  {label:"primary",e:A.endpoints,body:{[A.modules.generic.module]:S,[A.modules.numeric.module]:I.unchanged.numeric.body},
   audit:{[A.modules.generic.module]:I.unchanged.genericAudit.body,[A.modules.numeric.module]:I.unchanged.numericAudit.body},counts:[13,10,10]},
  {label:"thin",e:thin.public_endpoints,body:{[thin.ordered_sources[0].module]:I.unchanged.thinGeneric.body,[thin.ordered_sources[1].module]:I.unchanged.thinNumeric.body},
   audit:{[thin.ordered_sources[0].module]:I.unchanged.thinGenericAudit.body,[thin.ordered_sources[1].module]:I.unchanged.thinNumericAudit.body},counts:[23,10,10]},
  {label:"full_return",e:full.public_endpoints,body:{[full.ordered_sources[0].module]:I.unchanged.fullGeneric.body,[full.ordered_sources[1].module]:I.unchanged.fullNumeric.body},
   audit:{[full.ordered_sources[0].module]:I.unchanged.fullGenericAudit.body,[full.ordered_sources[1].module]:I.unchanged.fullNumericAudit.body},counts:[23,10,10]}
 ];
 for(const g of groups)check(g.label+"_complete_source_and_audit_interfaces",same(g.e.map(e=>arity(e.header)),g.counts)&&g.e.every(e=>{
  const name=e.name||e.endpoint;
  return occurrences(g.body[e.module],e.header+" := by")===1&&
   occurrences(g.audit[e.module],e.header.replace("theorem "+name,"example")+" := by")===1;
 }),g.counts);
 check("separate_clock_metadata_is_not_silently_rebound",files["fullApi.json"].selected.includes("f4de3950ad419966cf4a3fd31883364412727d14")&&
   files["fullApi.json"].baseline.includes("f4de3950ad419966cf4a3fd31883364412727d14")&&J.separate_clock_repair.includes("independent clock repair"));
 const algebra=[];
 for(const [q2,ell,h,x] of [[3,0,0,6],[3,0,1,15],[12,1,0,6],[12,1,1,15]]){
  const lower=h===0?0:9,upper=h===0?9:18;
  const delayed=(q2+h)%10,residue=9-delayed;
  const kmin=Math.ceil((lower+ell-residue)/10),kmax=Math.floor((upper+ell-residue)/10);
  const derived=10*kmin+residue-ell;
  const record={q2,low3:ell,high3:h,coefficient_interval:[lower,upper],
    delayed_digit:delayed,current_remainder:residue,quotient_interval:[kmin,kmax],q3:derived,low4:Math.floor((derived+ell)/10),
    next_reflected_cut_still_free:[0,1]};
  check("forced_algebra_q2_"+q2+"_high3_"+h,kmin===kmax&&derived===x&&
    Math.floor((x+ell)/10)===h&&Math.floor(x/10)===h&&Math.floor((x+1)/10)===h,record);
  algebra.push(record);
 }
 check("ordinary_proof_source_only",!/\b(?:sorry|admit|native_decide|unsafe)\b/.test(S)&&!/^\s*(?:axiom|elab|macro)\s/m.test(S)&&
   I.scope.scalar_census===0&&I.scope.native_actions===0&&I.scope.provider_acquisitions===0&&I.scope.ref_actions===0&&
   I.diagnostic_authority.compilation_of_repaired_source==="PENDING");
 return {schema:"p196-original223-incoming-repair-independent-checks-v1",status:"PASS_SOURCE_ONLY",
  check_count:checks.length,checks,source:I.selected_source,source_change:{files:1,private_proofs:1,blocks:2,added_bytes:398,other_declarations_unchanged:13},
  full_inverse:{files:5,stages,positions},public_arguments:{primary:[13,10,10],thin:[23,10,10],full_return:[23,10,10]},
  algebra_certificate:algebra,native_execution:false,provider_or_archive_acquisition:false,ref_mutation:false,new_scalar_census:0};
}
