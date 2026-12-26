 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);



function review10509(input) {
  const checks = [];
  const eq = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (name, ok, detail=null) => { checks.push({name, pass:Boolean(ok), detail}); };
  const F=input.files, D=input.dependencies;
  const S=F.generic_source.text,N=F.numeric_source.text,A=JSON.parse(F.api.text),J=JSON.parse(F.inverse.text),Q=JSON.parse(F.scalar_data.text);
  const types=JSON.parse(F.full_types.text), endpoints=A.modules.flatMap(m=>m.endpoints);
  const occurrences=(s,x)=>{if(typeof x!=="string"||x.length===0)return [];const p=[];for(let i=s.indexOf(x);i>=0;i=s.indexOf(x,i+x.length))p.push(i);return p;};
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
  const decl=(s,name)=>{const re=new RegExp("^(?:private )?(?:def|theorem) "+name+"(?:\\s|\\()","m"),m=re.exec(s);if(!m)throw Error("declaration "+name);const tail=s.slice(m.index),next=/\n(?:private )?(?:def|theorem) |\n#print |\nend /g.exec(tail);return next?tail.slice(0,next.index):tail;};
  const argNames=header=>{let i=header.indexOf("\n")+1;const names=[];while(i<header.length){while(/\s/.test(header[i]||""))i++;if(header[i]!=="(")break;let depth=1,j=i+1;for(;j<header.length&&depth;j++){if(header[j]==="(")depth++;if(header[j]===")")depth--;}if(depth)throw Error("binder balance");const b=header.slice(i+1,j-1),c=b.indexOf(":");if(c<0)throw Error("binder type");names.push(...b.slice(0,c).trim().split(/\s+/));i=j;}return names;};
  const genericName=A.modules[0].module,numericName=A.modules[1].module;
  check("all ten input artifacts and four donor source texts have exact UTF-8 Git identities",
    [...Object.values(F),...Object.values(D)].every(f=>git(f.text)===f.git_blob&&bytes(f.text).length===f.utf8_bytes),
    {files:10,donor_sources:4});
  check("exact two generic imports and sole numeric import match independently read sources",
    eq(imports(S),["P196.Actual196NongrowthAdjacency.ZeroGapOuterTenIncomingPrefixes","P196.Actual196NongrowthAdjacency.ZeroGapFiveTwoIncomingGrowth"])&&eq(imports(N),[genericName]));
  const depTen=D["f04e9e2f4765d95b7999527cb6730768a964c6d7"].text,depFive=D["25137efc804f29b5b1fdb1571764fd975dac8db3"].text;
  check("both actual imported restrictions have only the accepted Foundation project import",
    [depTen,depFive].every(s=>eq(imports(s),["P196.Foundations.LychrelDigitSums"]))&&A.recursive_old_imports.length===3);
  check("all three exact full types equal both source declaration boundaries and API",
    endpoints.length===3&&types.every((t,i)=>t.type===endpoints[i].full_type&&t.endpoint===endpoints[i].fully_qualified_name&&occurrences(i===0?S:N,t.type+" := by").length===1));
  check("all 43 argument names and their order are exact",
    eq(endpoints.map(e=>e.explicit_arguments),[23,10,10])&&endpoints.every(e=>eq(argNames(e.full_type),e.argument_names)&&argNames(e.full_type).length===e.explicit_arguments));
  check("public generic result preserves all four exact SAME row/width witnesses",
    endpoints[0].result==="FourIncomingReturn v c b a V C B A"&&eq(endpoints[0].argument_names.slice(0,8),["v","c","b","a","V","C","B","A"]));
  check("four admissibility assumptions and all three full finite joins remain explicit",
    ["hv : Admissible V v","hc : Admissible C c","hb : Admissible B b","ha : Admissible A a","hvc : ∀ i, i < C → nextColumns v V i = c i","hcb : ∀ i, i < B → nextColumns c C i = b i","hba : ∀ i, i < A → nextColumns b B i = a i"].every(x=>types[0].type.includes(x)));
  check("only target width four is assumed; no clock, centre, fifth coefficient, or oldest-width premise is added",
    types[0].type.includes("(hW : 4 ≤ nextWidth a A)")&&types[0].type.includes("(h3 : nextColumns a A 3 = 9)")&&!/\(h(?:NG|G|V|A|4)\s*:/.test(types[0].type)&&!types[0].type.includes("carry"));
  check("all three imported examples retain exact full statement and unspecialized argument application",
    endpoints.every((e,i)=>{const audit=i===0?F.generic_audit.text:F.numeric_audit.text;return occurrences(audit,e.full_type.replace(/^theorem \w+/,"example")+" := by").length===1&&audit.includes("exact "+e.fully_qualified_name+" "+e.argument_names.join(" "));}));
  check("audits open both necessary predicate namespaces and print all exact endpoints",
    F.generic_audit.text.includes("open "+genericName)&&F.numeric_audit.text.includes("open "+genericName)&&F.numeric_audit.text.includes("open "+numericName)&&endpoints.every((e,i)=>(i===0?F.generic_audit.text:F.numeric_audit.text).includes("#print axioms "+e.fully_qualified_name)));
  check("exact source and imported print counts remain one plus two",
    eq([S,N,F.generic_audit.text,F.numeric_audit.text].map(s=>[...s.matchAll(/^#print axioms /gm)].length),[1,2,1,2]));
  check("ordinary proof sources retain strict options and contain no admissions or custom elaborator",
    [S,N].every(s=>s.includes("SOURCE_ONLY_NATIVE_PENDING")&&s.includes("set_option autoImplicit false")&&s.includes("set_option Elab.async false")&&s.includes("set_option maxRecDepth 100000")&&s.includes("set_option maxHeartbeats 2000000"))&&!/\b(?:sorry|admit|native_decide|run_tac|unsafe)\b|^(?:axiom|elab|initialize|opaque)\s/m.test(S+"\n"+N));
  const creations=[];
  for(const f of J.creation_files){
    let forward=f.before_source;
    if(git(forward)!==f.before_git_blob)throw Error("creation start "+f.name);
    for(const s of f.stages){
      if(git(forward)!==s.before_git_blob||forward.slice(s.position,s.position+s.old.length)!==s.old)throw Error("creation hunk");
      forward=forward.slice(0,s.position)+s.new+forward.slice(s.position+s.old.length);
      if(git(forward)!==s.after_git_blob)throw Error("creation stage identity");
    }
    let backward=forward;
    for(const s of [...f.stages].reverse()){
      if(backward.slice(s.position,s.position+s.new.length)!==s.new)throw Error("creation inverse slice");
      backward=backward.slice(0,s.position)+s.old+backward.slice(s.position+s.new.length);
      if(git(backward)!==s.before_git_blob)throw Error("creation inverse identity");
    }
    if(forward!==F[f.name].text||forward!==f.after_source||backward!==f.before_source||git(forward)!==f.after_git_blob)throw Error("whole creation "+f.name);
    creations.push({name:f.name,stages:f.stages.length,before_git_blob:f.before_git_blob,after_git_blob:f.after_git_blob,forward:true,inverse:true});
  }
  check("all six complete creation files reproduce and invert exactly",creations.length===6,creations);
  const d=J.numeric_six_stage_derivation,stages=[];
  let current=d.before_source;
  if(current!==D[d.before_git_blob].text)throw Error("numeric donor mismatch");
  for(const s of d.stages){
    if(git(current)!==s.before_git_blob||!eq(occurrences(current,s.old),s.positions))throw Error("numeric recorded positions "+s.label);
    for(const p of [...s.positions].reverse())current=current.slice(0,p)+s.new+current.slice(p+s.old.length);
    if(git(current)!==s.after_git_blob)throw Error("numeric stage identity");
    stages.push({label:s.label,occurrences:s.positions.length,before:s.before_git_blob,after:s.after_git_blob});
  }
  const numericForward=current;
  for(const s of [...d.stages].reverse()){
    if(git(current)!==s.after_git_blob)throw Error("reverse input");
    for(let i=s.positions.length-1;i>=0;i--){const p=s.positions[i]+i*(s.new.length-s.old.length);if(current.slice(p,p+s.new.length)!==s.new)throw Error("reverse span");current=current.slice(0,p)+s.old+current.slice(p+s.new.length);}
    if(git(current)!==s.before_git_blob)throw Error("reverse identity");
  }
  check("six numeric stages and sixteen exact occurrences preserve the complete inherited transport",
    numericForward===N&&current===d.before_source&&d.stages.length===6&&stages.reduce((n,s)=>n+s.occurrences,0)===16,stages);
  check("five actual private donor helpers are byte-exact in their original and new sources",
    J.exact_private_reuse.length===5&&J.exact_private_reuse.every(r=>occurrences(S,r.text).length===1&&occurrences(D[r.source].text,r.text).length===1&&git(r.text)===r.text_git_blob));
  check("complete canonical transport helper is unchanged from the reviewed original numeric source",
    occurrences(N,J.exact_canonical_reuse.text).length===1&&occurrences(D[J.exact_canonical_reuse.source].text,J.exact_canonical_reuse.text).length===1&&git(J.exact_canonical_reuse.text)===J.exact_canonical_reuse.text_git_blob);
  check("all nine complete predicate definitions match the selected public API",
    Object.keys(A.full_support_definitions).length===9&&Object.values(A.full_support_definitions).every(s=>typeof s==="string"&&s.length>0&&occurrences(S+"\n"+N,s).length===1));
  check("actual column bounds use the reflected next cut and the SAME row symmetry",
    decl(S,"actual_column_bounds").includes("(q i + carry q (L-1-i)) / 10 = carry q (L-i)")&&decl(S,"actual_column_bounds").includes("(folded_carry_transition q L i hi hq.2.2.2.1).2.symm"));
  check("growing emission preserves previous-coefficient displacement rather than the nongrowing law",
    decl(S,"growing_successor_emission").includes("(q i + carry q (L-(i+1))) % 10")&&decl(S,"growing_successor_emission").includes("folded_delay_update q L i"));
  check("all three nongrowing classifications normalize reflected subtraction before scalar arithmetic",
    ["first_nongrowing_profile","second_nongrowing_profile","third_nongrowing_profile"].every(name=>{const p=decl(S,name);return [1,2,3].every(i=>p.includes("simp only [ix"+i+"] at hh"+(i+1)+" ht"+i+" he"+i))&&p.includes("have hl4eq : carry q 4 = (q 3 + carry q 3) / 10 := rfl");}));
  check("first fourth coefficient remains the correlated 4/9 disjunction",
    A.full_support_definitions.FirstAlternatives.includes("((q 3 = 4 ∧ carry q 4 = 0) ∨ (q 3 = 9 ∧ carry q 4 = 1))"));
  check("second and third profiles retain every branch until the genuine fourth edge",
    A.full_support_definitions.SecondAlternatives.includes("y = 4 ∧ q 3 = 12")&&A.full_support_definitions.SecondAlternatives.includes("q 3 = 14")&&A.full_support_definitions.ThirdAlternatives.includes("y = 12 ∧ q 3 = 5")&&A.full_support_definitions.ThirdAlternatives.includes("y = 14 ∧ q 3 = 6")&&S.indexOf("obtain ⟨hvG, hvNine, hvReturn⟩")<S.indexOf("have a3 : a 3 = 9"));
  check("first and second all-clock reductions invoke the exact existing growth exclusions",
    decl(S,"first_all_clock_profile").includes("growing_ten_five_zero_impossible q L hq (by omega) hG h0 h1 h2")&&decl(S,"second_all_clock_profile").includes("growing_five_two_impossible q L hq (by omega) hG h0 h1"));
  check("third growing exclusion remains the exact prior 2/11/4 scalar proof",
    J.exact_private_reuse.some(r=>r.name==="growing_two_eleven_four_impossible")&&decl(S,"third_all_clock_profile").includes("growing_two_eleven_four_impossible q L hq (by omega) hG h0 h1 h2"));
  check("positive outer-one nongrowing case is rejected without an extra ancestor hypothesis",
    decl(S,"fourth_all_clock_return").includes("have hpos := hq.2.1")&&decl(S,"fourth_all_clock_return").includes("actual_nongrowing_cell q L 0 hq hq.1 hNG"));
  check("width-three oldest growing boundary uses actual successor symmetry and all four fourth-output alternatives",
    decl(S,"growing_width_three_mirror").includes("columnSum_symmetric (extended q L) (L+1) 0")&&decl(S,"fourth_all_clock_return").includes("have hL3 : L = 3 := by omega")&&decl(S,"fourth_all_clock_return").includes("rcases h3 with hfour | hfive | hsix | hnine <;> omega"));
  check("oldest growing fourth lower bound keeps the delayed coefficient and bounded reflected carry",
    decl(S,"growing_one_five_twelve_return").includes("(q 3 + carry q 3) % 10 + (q 2 + carry q (L-3)) % 10 at ge3")&&decl(S,"growing_one_five_twelve_return").includes("have hLower : 7 ≤ nextColumns q L 3"));
  check("the oldest final reflected cut is not asserted fixed in the public return",
    !A.full_support_definitions.GrowingReturn.includes("L-4")&&A.full_support_definitions.GrowingReturn.includes("4 ≤ L")&&A.full_support_definitions.GrowingReturn.includes("carry q (L-3) = 1"));
  check("full final clock and width conjunction order is exact",
    A.full_support_definitions.FourIncomingReturn.includes("carry a A = 0 ∧ carry b B = 0 ∧ carry c C = 0 ∧ carry v V = 1 ∧\n  B = A ∧ C = B ∧ V+1 = C")&&S.includes("exact ⟨haNG, hbNG, hcNG, hvG, hBAeq, hCBeq, hVCeq,\n    haProfile, hbProfile, hcProfile, hvReturn⟩"));
  check("numeric conclusion preserves eight witnesses, all four canonical states and all full joins",
    A.full_support_definitions.CanonicalFourIncoming.includes("∃ a A b B c C v V")&&["Canonical (orbit n 3) a A","Canonical (orbit n 2) b B","Canonical (orbit n 1) c C","Canonical n v V"].every(x=>A.full_support_definitions.CanonicalFourIncoming.includes(x))&&[...A.full_support_definitions.CanonicalFourIncoming.matchAll(/∀ i, i </g)].length===4);
  check("all four numeric predecessors are constructed from their actual positive states",
    ["canonical_step_pair_predecessor (orbit n 3) d L","canonical_step_pair_predecessor (orbit n 2) a A","canonical_step_pair_predecessor (orbit n 1) b B","canonical_step_pair_predecessor n c C hn hc"].every(x=>N.includes(x))&&[...N.matchAll(/:=\n\s+canonical_step_pair_predecessor /g)].length===4);
  check("numeric public constructor retains the exact 17 facts and all same-target orientations",
    N.includes("haAdm, hbAdm, hcAdm, hvAdm, hAL, hda, hBA, hba, hCB, hcb, hVC, hvc, hreturn⟩")&&N.includes("fun i hi => (hab i hi).symm")&&N.includes("fun i hi => (hbc i hi).symm")&&N.includes("fun i hi => (hcv i hi).symm"));
  check("actual196 age four is an explicit premise and only accepted orbit addition supplies the segment",
    types[2].type.includes("(hk : 4 ≤ k)")&&N.includes("have hage : k-4+4 = k := by omega")&&N.includes("(LychrelCertificates.orbit_add 196 (k-4) 4).symm")&&endpoints[2].result==="CanonicalFourIncoming (orbit 196 (k-4)) d L");
  // Re-evaluate only the ten saved four-cell scalar queries. This is not a full-row graph or census.
  function scalarQuery(query) {
    let rows=[{coefficients:[],low:[0],high:[query.clock]}],positions=0;
    const stages=[];
    for(let i=0;i<query.outputs.length;i++){
      const next=[];
      for(const r of rows)for(let x=i===0?1:0;x<=18;x++)for(let h=0;h<2;h++){
        positions++;
        if(Math.floor((x+h)/10)!==r.high[i])continue;
        let output;
        if(query.clock===1&&i===0)output=1+x%10;
        else output=(x+r.low[i])%10+(query.clock===1?(r.coefficients[i-1]+r.high[i])%10:(x+h)%10);
        if(output!==query.outputs[i])continue;
        next.push({coefficients:r.coefficients.concat([x]),low:r.low.concat([Math.floor((x+r.low[i])/10)]),high:r.high.concat([h])});
      }
      rows=next;stages.push({column:i,output:query.outputs[i],rows});
    }
    return {name:query.name,clock:query.clock,outputs:query.outputs,positions,stages,final:rows};
  }
  const records=Q.queries.map(scalarQuery), by=Object.fromEntries(records.map(r=>[r.name,r]));
  check("all ten saved scalar query definitions stay within four columns and bits",
    records.length===10&&Q.queries.every(q=>q.outputs.length===4&&[0,1].includes(q.clock)));
  check("every scalar stage and every surviving record reproduce exactly",
    eq(records,Q.records),{queries:records.length,positions:records.reduce((n,r)=>n+r.positions,0)});
  check("bounded scalar reproduction covers exactly the recorded 3172 candidate positions",
    records.reduce((n,r)=>n+r.positions,0)===3172);
  check("two first predecessor alternatives both survive their full local four-cell equations",
    eq(by.first_nongrowing_full.final.map(r=>r.coefficients),[[5,2,10,4],[5,2,10,9]]));
  check("second local branch maps are exactly 4 to 12 and 9 to 9/14",
    eq(by.second_nongrowing_after_four.final.map(r=>r.coefficients[3]),[12])&&eq(by.second_nongrowing_after_nine.final.map(r=>r.coefficients[3]),[9,14]));
  check("third local branch maps are exactly 12 to 5, 9 to 4/9, and 14 to 6",
    eq(by.third_nongrowing_after_twelve.final.map(r=>r.coefficients[3]),[5])&&eq(by.third_nongrowing_after_nine.final.map(r=>r.coefficients[3]),[4,9])&&eq(by.third_nongrowing_after_fourteen.final.map(r=>r.coefficients[3]),[6]));
  check("only the oldest growing edge rejects fourth outputs 4,5,6",
    ["fourth_growing_after_four","fourth_growing_after_five","fourth_growing_after_six"].every(n=>by[n].final.length===0)&&by.fourth_growing_after_nine.final.length===16);
  const oldest=by.fourth_growing_after_nine.final;
  check("all sixteen oldest local records keep the exact three coefficient/low/reflected correlations",
    oldest.every(r=>r.coefficients[0]===10&&r.low[1]===1&&[1,2,3].every(i=>r.coefficients[i]===[0,4,8,1][i]+9*r.high[i]&&r.low[i+1]===r.high[i])));
  const prefixGroups={};for(const r of oldest)(prefixGroups[r.coefficients.join(",")]??=[]).push(r.high[4]);
  check("each of eight oldest coefficient prefixes has both possible final reflected cuts",
    Object.keys(prefixGroups).length===8&&Object.values(prefixGroups).every(x=>eq(x,[0,1])));
  const chains=[];
  for(const a of by.first_nongrowing_full.final)
  for(const b of by[a.coefficients[3]===4?"second_nongrowing_after_four":"second_nongrowing_after_nine"].final)
  for(const c of by[{9:"third_nongrowing_after_nine",12:"third_nongrowing_after_twelve",14:"third_nongrowing_after_fourteen"}[b.coefficients[3]]].final)
  for(const v of by[{4:"fourth_growing_after_four",5:"fourth_growing_after_five",6:"fourth_growing_after_six",9:"fourth_growing_after_nine"}[c.coefficients[3]]].final)chains.push({a,b,c,v});
  check("four-edge composition selects fourth coefficients 9/9/9 only after the last edge",
    chains.length===16&&chains.every(c=>[c.a,c.b,c.c].every(r=>r.coefficients[3]===9)));
  const finalProfiles=[];
  for(const [row,name] of [["a","FirstProfile"],["b","SecondProfile"],["c","ThirdProfile"]]){
    const def=A.full_support_definitions[name],r=chains[0][row];
    const coefficients=[...def.slice(0,def.indexOf("carry")).matchAll(/q [0-3] = (\d+)/g)].map(x=>+x[1]);
    const low=[...def.matchAll(/carry q [1-4] = (\d+)/g)].map(x=>+x[1]);
    const high=[...def.matchAll(/carry q \(L-[1-4]\) = (\d+)/g)].map(x=>+x[1]);
    if(!eq(coefficients,r.coefficients)||!eq(low,r.low.slice(1))||!eq(high,r.high.slice(1)))throw Error("final literal profile "+row);
    finalProfiles.push({row,coefficients,low_carry_1_to_4:low,reflected_carry_L_minus_1_to_4:high});
  }
  check("all 36 final literal coefficient and carry fields equal the independently joined records",
    eq(finalProfiles,A.final_profiles),finalProfiles);
  check("proofs and recorded API distinguish local necessity from full canonical existence or actual occurrence",
    A.scope.result.includes("no canonical existence")&&A.scope.real_incoming_edges===4&&Q.no_full_witness_claim===true&&J.no_existing_source_mutation===true);
  if(input.api_correction){
    const prior=JSON.parse(input.api_correction.original_api_text);
    const def=S.match(/def FourIncomingReturn[\s\S]*?(?=\n\nprivate theorem)/)[0];
    const expected=JSON.parse(JSON.stringify(prior));
    expected.full_support_definitions.FourIncomingReturn=def;
    check("the reported API omission is repaired by the single exact source definition with all other API values unchanged",
      prior.full_support_definitions.FourIncomingReturn===""&&eq(expected,A)&&git(input.api_correction.original_api_text)==="f9446fb14b3fd79422bc7e2c4edc34ab7d816f65",
      {initial_defect_git_blob:input.api_correction.initial_defect_git_blob,definition_git_blob:git(def)});
  }

  if(input.repair_evidence){
    const E=input.repair_evidence,R=JSON.parse(E.journal_text), summaries=[];
    if(git(E.journal_text)!==E.journal_git_blob)throw Error("repair journal pin");
    for(const f of R.files){
      let s=f.before_source;
      if(git(s)!==f.before_git_blob||bytes(s).length!==f.before_utf8_bytes)throw Error("repair source before");
      for(const h of f.stages){
        if(git(s)!==h.before_git_blob||s.slice(h.position,h.position+h.old.length)!==h.old)throw Error("repair hunk");
        s=s.slice(0,h.position)+h.new+s.slice(h.position+h.old.length);
        if(git(s)!==h.after_git_blob)throw Error("repair hunk after");
      }
      if(s!==f.after_source||git(s)!==f.after_git_blob||bytes(s).length!==f.after_utf8_bytes)throw Error("repair whole after");
      for(const h of [...f.stages].reverse()){
        if(s.slice(h.position,h.position+h.new.length)!==h.new)throw Error("repair inverse hunk");
        s=s.slice(0,h.position)+h.old+s.slice(h.position+h.new.length);
        if(git(s)!==h.before_git_blob)throw Error("repair inverse identity");
      }
      if(s!==f.before_source)throw Error("repair whole inverse");
      summaries.push({name:f.name,stages:f.stages.length,before:f.before_git_blob,after:f.after_git_blob,forward:true,inverse:true});
    }
    check("all four metadata/guard repair files reproduce and invert byte-exactly",
      summaries.length===4&&summaries.reduce((n,r)=>n+r.stages,0)===4,summaries);
    check("the correction leaves both mathematical sources, full types, both audits and the six-stage numeric derivation unchanged",
      Object.entries(R.unchanged_sources_types_audits).every(([k,p])=>F[k].git_blob===p)&&R.original_numeric_derivation_unchanged&&R.original_private_helper_texts_unchanged&&R.original_scalar_data_unchanged===F.scalar_data.git_blob);
    const vf=R.files.find(f=>f.name==="verifier"),af=R.files.find(f=>f.name==="input");
    if(vf.after_git_blob!=="600303b66bfc105763bf31cf18cac41dc73a7ad1"||af.after_git_blob!=="5e88469414c58e29901a9a8f4faec38d995c5a6d")throw Error("author replay binding");
    const authorVerify=new Function(vf.after_source+"\nreturn verifyTenFiveZeroNineReturn;")();
    const authorResult=authorVerify(JSON.parse(af.after_source));
    let error=null;try{authorVerify(JSON.parse(af.before_source));}catch(e){error=e.message;}
    check("corrected author43 result reproduces exactly and the prior empty API is rejected by the added guard",
      authorResult.check_count===43&&JSON.stringify(authorResult,null,2)+"\n"===E.author_mechanical_text&&git(E.author_mechanical_text)==="85a6c6b60b2111706ea3142fa389780c0a8c54f9"&&error==="all nine support definitions are nonempty named declarations",
      {author_checks:43,old_input_rejected:true,guard:error});
  }
  return {schema:"p196-10509-independent-source-peer-mechanical-v1",status:checks.every(c=>c.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"BLOCKED_SOURCE_OR_METADATA_REVIEW",check_count:checks.length,checks,creation_inverses:creations,numeric_derivation:stages,full_endpoint_types:types,local_scalar_queries:records.map(r=>({name:r.name,positions:r.positions,final_count:r.final.length})),local_scalar_positions:3172,final_profiles:finalProfiles,oldest_local_records:oldest,action_scope:{native:0,Lean:0,Python:0,provider_log_or_archive:0,ref:0,source_changes:0,graph_or_full_row_census:0},qualification:"Complete source/API/inverse review and saved local-scalar reproduction. No elaboration, kernel execution, runtime-fit, full-row existence, or actual196 occurrence conclusion."};
}
