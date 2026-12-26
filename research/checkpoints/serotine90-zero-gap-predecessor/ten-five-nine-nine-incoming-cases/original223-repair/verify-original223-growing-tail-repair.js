function verifyOriginal223GrowingTailRepair(I) {
 const H=(function(){  const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);

 return {git,bytes}; })();
 const checks=[];
 function check(name,condition,detail){if(!condition)throw Error(name);checks.push({name,status:"PASS",detail:detail===undefined?null:detail});}
 const occurrences=(s,t)=>s.split(t).length-1;
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const J=JSON.parse(I.inverse_text);
 check("Exact inverse record identity",H.git(I.inverse_text)===I.inverse_git_blob,I.inverse_git_blob);
 check("Exact bounded source-repair scope",I.baseline_source==="8f156d132be561a302c7b55f4e4432a89765aaf2"&&I.selected_source==="664565342f2e866ed8baae5ecfdd45bd2e8277a3"&&J.file_count===5&&J.total_stages===5&&J.total_occurrences===10,{files:5,stages:5,positions:10});
 const files={};
 for(const f of J.files){
  check("Literal endpoints and byte counts: "+f.name,H.git(f.baseline)===f.before_git_blob&&H.git(f.selected)===f.after_git_blob&&H.bytes(f.baseline).length===f.before_utf8_bytes&&H.bytes(f.selected).length===f.after_utf8_bytes);
  let s=f.baseline;
  for(const st of f.stages){
   if(H.git(s)!==st.before_git_blob)throw Error("Stage entry "+f.name);
   const ps=[];for(let p=0;(p=s.indexOf(st.old,p))>=0;p+=st.old.length)ps.push(p);
   if(!same(ps,st.positions)||ps.length!==st.occurrences)throw Error("Literal positions "+f.name);
   for(const p of [...ps].reverse())s=s.slice(0,p)+st.new+s.slice(p+st.old.length);
   if(H.git(s)!==st.after_git_blob)throw Error("Stage exit "+f.name);
  }
  const forward=s===f.selected;
  for(const st of [...f.stages].reverse()){
   const ps=st.positions.map((p,i)=>p+i*(st.new.length-st.old.length));
   for(const p of [...ps].reverse()){
    if(s.slice(p,p+st.new.length)!==st.new)throw Error("Inverse literal "+f.name);
    s=s.slice(0,p)+st.old+s.slice(p+st.new.length);
   }
   if(H.git(s)!==st.before_git_blob)throw Error("Inverse stage "+f.name);
  }
  check("Whole forward and inverse: "+f.name,forward&&s===f.baseline);
  files[f.name]=f;
 }
 for(const [k,v] of Object.entries(I.unchanged))check("Immutable saved input: "+k,H.git(v.body)===v.git_blob,v.git_blob);
 const sf=files["ZeroGapTenFiveNineNineIncomingCases.lean"],old=sf.baseline,source=sf.selected;
 check("Exact failed and repaired source pins",sf.before_git_blob===I.baseline_source&&sf.after_git_blob===I.selected_source);
 check("Only the two observed proof leaves are replaced",sf.stages.length===1&&sf.stages[0].occurrences===2&&sf.stages[0].old==="      have hq3 : q 3 = 6 ∨ q 3 = 15 := by omega\n      rcases hq3 with hsix | hfifteen\n      · exact Or.inl ⟨hsix, by omega, by omega⟩\n      · exact Or.inr ⟨hfifteen, by omega, by omega⟩\n"&&sf.stages[0].new==="      have hHigh3Cases : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega\n      rcases hHigh3Cases with hHigh3Zero | hHigh3One\n      · rw [hHigh3Zero] at he3 ht3\n        have hsix : q 3 = 6 := by omega\n        exact Or.inl ⟨hsix, by omega, hHigh3Zero⟩\n      · rw [hHigh3One] at he3 ht3\n        have hfifteen : q 3 = 15 := by omega\n        exact Or.inr ⟨hfifteen, by omega, hHigh3One⟩\n");
 const declarations=s=>{
  const ms=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev) ([A-Za-z0-9_']+)\b/gm)];
  return ms.map((m,i)=>({name:m[1],text:s.slice(m.index,i+1<ms.length?ms[i+1].index:s.length)}));
 };
 const before=declarations(old),after=declarations(source);
 check("Identical declaration names and order",same(before.map(x=>x.name),after.map(x=>x.name)),before.map(x=>x.name));
 const changed=before.filter((d,i)=>d.text!==after[i].text).map(x=>x.name);
 check("One changed private proof; thirteen other declarations exact",same(changed,["nearest_growing_profile"])&&before.length===14,{changed,unchanged:13});
 const bp=before.find(x=>x.name==="nearest_growing_profile").text,ap=after.find(x=>x.name==="nearest_growing_profile").text;
 check("Private proof statement unchanged",bp.split(" := by")[0]===ap.split(" := by")[0]);
 check("All five public profile definitions byte-exact",before.filter(x=>/^def /.test(x.text)).length===5&&before.filter(x=>/^def /.test(x.text)).every(x=>after.find(y=>y.name===x.name).text===x.text));
 check("Imports, options and prelude unchanged",old.slice(0,old.indexOf("def NongrowingProfile"))===source.slice(0,source.indexOf("def NongrowingProfile")));
 check("Exact two retained accepted imports",same(source.split("\n").filter(x=>x.startsWith("import ")),["import P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes","import P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"]));
 check("Existing bounded low cuts retained",["1","2","3","4"].every(i=>ap.includes("have hlow"+i+" := carry_bounded q L hq.2.2.1 "+i+" (by omega)")));
 check("Actual reflected-cut bound retained",ap.includes("have hh3 := carry_bounded q L hq.2.2.1 (L-3) (by omega)"));
 check("Actual high recurrence and free next cut retained",ap.includes("obtain ⟨hb3, hh4, ht3⟩ := actual_column_bounds q L 3 hq (by omega)")&&ap.includes("rw [ix3] at hh4 ht3")&&ap.includes("have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl"));
 check("Both earlier source/low normalizations preserved",occurrences(ap,"rw [hq2, hl3] at he3")===2&&occurrences(ap,"rw [hl3] at hl4eq")===2);
 check("Both reflected bits split from existing bound",occurrences(ap,"have hHigh3Cases : carry q (L-3) = 0 ∨ carry q (L-3) = 1 := by omega")===2&&occurrences(ap,"rcases hHigh3Cases with hHigh3Zero | hHigh3One")===2);
 check("All four branches rewrite both emission and quotient",occurrences(ap,"rw [hHigh3Zero] at he3 ht3")===2&&occurrences(ap,"rw [hHigh3One] at he3 ht3")===2);
 check("Exact6/15 branches use actual reflected witnesses",occurrences(ap,"exact Or.inl ⟨hsix, by omega, hHigh3Zero⟩")===2&&occurrences(ap,"exact Or.inr ⟨hfifteen, by omega, hHigh3One⟩")===2);
 check("Final original profile constructor remains exact",ap.includes("exact ⟨hL, hq0, hq1, hl1, hl2, hh1, hcases, htail⟩"));
 check("No proof holes, custom axiom, unsafe or native tactic introduced",!/\b(?:sorry|admit|unsafe|native_decide)\b/.test(source)&&!/^\s*(?:axiom|elab|macro)\s/m.test(source));
 check("Original public theorem proof and axiom print remain exact",before.find(x=>x.name==="two_incoming_ten_five_nine_nine_cases").text===after.find(x=>x.name==="two_incoming_ten_five_nine_nine_cases").text);

 const D=JSON.parse(I.unchanged.diagnostic.body);
 check("Actual failed original diagnostic scope",D.status==="ORIGINAL_BUILD_DIAGNOSTIC_TAIL"&&D.run_id===I.diagnostic_authority.original_run&&D.source_commit===I.diagnostic_authority.source_commit&&D.build_phase.status==="failed"&&D.build_phase.returncode===1);
 for(const loc of I.diagnostic_authority.observed_locations)check("Observed original failure "+loc,D.build_phase.diagnostic_tail.includes("ZeroGapTenFiveNineNineIncomingCases.lean:"+loc+": omega could not prove the goal:"));
 const ls=old.split("\n");
 check("Both observed locations map to the replaced literal",ls[200].trim()==="have hq3 : q 3 = 6 ∨ q 3 = 15 := by omega"&&ls[207].trim()==="have hq3 : q 3 = 6 ∨ q 3 = 15 := by omega");
 check("Preserved diagnostic has symbolic delayed quotient atoms",D.build_phase.diagnostic_tail.includes("(3 + carry q (L - 3)) / 10")&&D.build_phase.diagnostic_tail.includes("(12 + carry q (L - 3)) / 10"));

 for(const [name,n] of [["api.json",2],["thinApi.json",1],["fullApi.json",3],["fullTypes.json",2]]){
  const f=files[name];
  check("Only repaired source pins change in "+name,f.stages.length===1&&f.stages[0].old===I.baseline_source&&f.stages[0].new===I.selected_source&&f.stages[0].occurrences===n&&f.selected===f.baseline.split(I.baseline_source).join(I.selected_source));
 }
 const A=JSON.parse(files["api.json"].selected),T=JSON.parse(files["thinApi.json"].selected),F=JSON.parse(files["fullApi.json"].selected);
 check("Primary module source and numeric import select repaired parent",A.modules.generic.source_git_blob===I.selected_source&&A.modules.numeric.direct_imports[0].source_git_blob===I.selected_source&&A.modules.numeric.source_git_blob===I.unchanged.numeric.git_blob);
 check("Primary full types unchanged",same(A.endpoints,JSON.parse(I.unchanged.types.body).endpoints));
 check("Full-return literal endpoints unchanged",same(F.public_endpoints,JSON.parse(files["fullTypes.json"].selected).endpoints));
 const groups=[
  {label:"primary",endpoints:A.endpoints,map:{[A.modules.generic.module]:{body:source,audit:I.unchanged.genericAudit.body},[A.modules.numeric.module]:{body:I.unchanged.numeric.body,audit:I.unchanged.numericAudit.body}},counts:[13,10,10]},
  {label:"thin",endpoints:T.public_endpoints,map:{[T.ordered_sources[0].module]:{body:I.unchanged.thinGeneric.body,audit:I.unchanged.thinGenericAudit.body},[T.ordered_sources[1].module]:{body:I.unchanged.thinNumeric.body,audit:I.unchanged.thinNumericAudit.body}},counts:[23,10,10]},
  {label:"full-return",endpoints:F.public_endpoints,map:{[F.ordered_sources[0].module]:{body:I.unchanged.fullGeneric.body,audit:I.unchanged.fullGenericAudit.body},[F.ordered_sources[1].module]:{body:I.unchanged.fullNumeric.body,audit:I.unchanged.fullNumericAudit.body}},counts:[23,10,10]}
 ];
 function arity(header){
  let depth=0,start=-1,n=0;for(let p=0;p<header.length;p++){
   if(header[p]==="("){if(depth++===0)start=p+1;}
   else if(header[p]===")"){if(--depth===0){const g=header.slice(start,p),c=g.indexOf(":");if(c>=0){const left=g.slice(0,c).trim();if(!/^[A-Za-z0-9_' \n]+$/.test(left))throw Error("Binder names");n+=left.split(/\s+/).length;}}}
  }if(depth!==0)throw Error("Binder parentheses");return n;
 }
 for(const g of groups){
  const counts=[];
  for(const e of g.endpoints){
   const item=g.map[e.module],name=e.name||e.endpoint;
   check("Complete source and imported boundary: "+name,occurrences(item.body,e.header+" := by")===1&&occurrences(item.audit,e.header.replace("theorem "+name,"example")+" := by")===1);
   counts.push(arity(e.header));
  }
  check("Exact full explicit argument counts: "+g.label,same(counts,g.counts),counts);
 }
 check("Unchanged selected source and audit identities in full-return API",F.ordered_sources[0].source_git_blob===I.unchanged.fullGeneric.git_blob&&F.ordered_sources[1].source_git_blob===I.unchanged.fullNumeric.git_blob&&F.full_imported_audit_sources.generic===I.unchanged.fullGenericAudit.body&&F.full_imported_audit_sources.numeric===I.unchanged.fullNumericAudit.body);
 check("Separate clock dependency stays explicitly out of repair",J.separate_clock_repair.includes("independent clock repair")&&files["fullApi.json"].baseline.includes("f4de3950ad419966cf4a3fd31883364412727d14")&&files["fullApi.json"].selected.includes("f4de3950ad419966cf4a3fd31883364412727d14"));

 const algebra=[];
 for(const [q2,low3] of [[3,0],[12,1]])for(const high3 of [0,1]){
  const delayed=(q2+high3)%10,remainder=9-delayed,lo=Math.max(0,10*high3-1),hi=Math.min(18,10*high3+9);
  const quotientMin=Math.ceil((lo+low3-remainder)/10),quotientMax=Math.floor((hi+low3-remainder)/10);
  const q3=remainder-low3+10*quotientMin,low4=Math.floor((q3+low3)/10);
  const r={q2,low3,high3,free_next_reflected_cut_interval:[0,1],q3_interval:[lo,hi],delayed_remainder:delayed,required_current_remainder:remainder,current_quotient_interval:[quotientMin,quotientMax],derived_q3:q3,derived_low4:low4};
  check("Closed arithmetic branch q2="+q2+", H3="+high3,quotientMin===quotientMax&&q3===(high3?15:6)&&low4===high3&&Math.floor(q3/10)===high3&&Math.floor((q3+1)/10)===high3,r);
  algebra.push(r);
 }
 check("Zero new search or census; four forced algebra leaves only",I.scope.scalar_census===0&&algebra.length===4&&I.scope.changed_lean_files===1&&I.scope.changed_private_proofs===1);
 check("Native, provider, ref and public-statement status remain explicit",I.scope.native_actions===0&&I.scope.provider_acquisitions===0&&I.scope.ref_actions===0&&I.scope.public_statement_changes===0&&I.scope.consumer_source_changes===0&&I.scope.audit_changes===0&&I.diagnostic_authority.compilation_of_repaired_source==="PENDING"&&J.status==="SOURCE_ONLY_NATIVE_PENDING");
 return {schema:"p196-original223-growing-tail-repair-author-result-v1",status:"PASS",check_count:checks.length,checks,source:I.selected_source,inverse:I.inverse_git_blob,source_changes:{files:1,private_proofs:1,public_statements:0},inverse_scope:{files:5,stages:5,positions:10},algebra_certificate:algebra,public_argument_counts:{primary:[13,10,10],thin:[23,10,10],full_return:[23,10,10]},native_status:"PENDING",native_actions:0,provider_acquisitions:0,ref_mutations:0,new_scalar_census:0};
}
