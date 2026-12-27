function reviewB66(input) {
  const {H,source,parent,core,accepted154,accepted161,aliasSource,aliasTarget,stdZip,stdTakeDrop} = input;
  const checks=[];
  const ck=(name,pass)=>checks.push({name,pass:!!pass});
  function mask(s){
    let out="",i=0,depth=0,line=false,str=false;
    while(i<s.length){
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";i++;continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i+=2;continue;}if(c==="-"&&n==="/"){depth--;out+="  ";i+=2;continue;}out+=c==="\n"?"\n":" ";i++;continue;}
      if(str){out+=c;if(c==="\\"){if(i+1<s.length){out+=n;i+=2;continue;}}if(c==='"')str=false;i++;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i+=2;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i+=2;continue;}
      if(c==='"')str=true;out+=c;i++;
    }
    if(depth)throw Error("Unclosed block comment");
    return out;
  }
  const norm=s=>s.replace(/\s+/g,"").trim();
  function declarations(s){
    const m=mask(s), rows=[...m.matchAll(/^(private )?(theorem|lemma|def|abbrev) ([A-Za-z0-9_']+)/gm)];
    return rows.map((r,i)=>{
      const start=r.index,limit=i+1<rows.length?rows[i+1].index:m.length;
      let depth=0,cut=-1;
      for(let j=start;j<limit-1;j++){
        if("([{".includes(m[j]))depth++;
        if(")]}".includes(m[j]))depth--;
        if(m[j]===":"&&m[j+1]==="="&&depth===0){cut=j;break;}
      }
      if(cut<0)throw Error("Missing definition delimiter "+r[3]);
      return {name:r[3],kind:r[2],private:!!r[1],start,header:s.slice(start,cut).trim(),header_masked:m.slice(start,cut).trim(),definition:s.slice(cut+2,limit).trim()};
    });
  }
  const strip=s=>{s=s.trim();while(s[0]==="("){let d=0,last=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){last=i;break;}}if(last!==s.length-1)break;s=s.slice(1,-1).trim();}return s;};
  const conjunction=s=>{s=strip(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}return null;};
  function typeParts(d){const h=d.header_masked;let dep=0;for(let i=0;i<h.length;i++){if("([{".includes(h[i]))dep++;if(")]}".includes(h[i]))dep--;if(h[i]===":"&&dep===0)return{binders:h.slice(h.indexOf(d.name)+d.name.length,i).trim(),result:h.slice(i+1).trim()};}throw Error("No result "+d.name);}
  const ds=declarations(source),ps=declarations(parent),clean=mask(source);
  ck("source exact bytes",H.bytesOf(source).length===16286);
  ck("source exact SHA256",H.sha256(source)==="b66cf60027c80174b47aaedbf432ca141da59c0eabc61009c0927ba9778cb6f7");
  ck("source exact Git",H.gitBlob(source)==="39b8d00811b7b945d1cfe9cf4f1a3132948c7c8f");
  ck("parent exact source",H.sha256(parent)==="5cac3033524270155e41fef16fd35df89936c5f0f1acbad19a7a90032ccf2b06");
  const expectedNames=["fourteen_pad_remainder","one_inlet_four_pad_source_one_target_zero","one_phase46_nine_complete_factor","reverse_middle_zero_phase46_tail","middle_zero_phase46_reverse_carry_zero","middle_ten_eleven_trace_impossible","eleven_one_middle_ten_exclusion","returning_phase43_seven_eight_eleven_one_middle_ten_exclusion","returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_exclusion"];
  ck("exact nine theorem bodies",JSON.stringify(ds.filter(x=>x.kind==="theorem").map(x=>x.name))===JSON.stringify(expectedNames));
  ck("one complete residual definition",ds.filter(x=>x.kind==="def").length===1&&ds.find(x=>x.kind==="def").name==="middleZeroPhase46Tail");
  ck("exact private scalar only",ds.filter(x=>x.private).length===1&&ds.find(x=>x.private).name==="fourteen_pad_remainder");
  ck("no unverified proof commands",!/\b(sorry|admit|native_decide)\b|^\s*(axiom|constant)\s|\bunsafe\b/m.test(clean));
  ck("exact two direct imports",JSON.stringify([...clean.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneMiddleTenEleven","P196.UniformCapLeftTailDynamics.ShiftedPrefixCarryLifts"]));
  for(const option of ["autoImplicit false","Elab.async false","maxRecDepth 10000","maxHeartbeats 4000000"])ck("option "+option,clean.includes("set_option "+option));
  const audit=[...clean.matchAll(/^#print axioms (.+)$/gm)].map(x=>x[1]);
  ck("exact eight unique audit selectors",JSON.stringify(audit)===JSON.stringify(expectedNames.slice(1).map(n=>"UniformCapLeftTailDynamics.PhaseFortyThreeSevenEightElevenOneMiddleTenExclusion."+n)));
  for(const [n,s] of [[154,accepted154],[161,accepted161],[445,aliasTarget]]){
    ck("accepted source exact ordinal"+n,H.sha256(s)===core.pairs[n-1].source_sha256);
    const im=[...mask(s).matchAll(/^import (.+)$/gm)].map(x=>x[1]);
    ck("accepted imports literal ordinal"+n,JSON.stringify(im)===JSON.stringify(core.pairs[n-1].imports));
  }
  ck("accepted154 exact complete public contract",norm(accepted154).includes(norm("theorem source_one_target_zero (P : List Nat) (p : Nat) (hP : ∀ x ∈ P, x ≤ 18) (hone : exitCarry P 0 = 1) (hB : ∀ x ∈ word P p, x ≤ 18) : exitCarry (word P p) 0 = 0 := by")));
  ck("accepted161 exact complete wordOne definition",norm(accepted161).includes(norm("def wordOne (P : List Nat) (p : Nat) : List Nat := List.zipWith (· + ·) (digits P 1 ++ [0]) (p :: (digits P.reverse 0).reverse)")));
  ck("pure alias exact target module and private name",aliasSource.includes('macro "ffba_seven_six_zero_reverse_digits_cons" : term =>\n  pure (Lean.mkIdent (Lean.mkPrivateNameCore\n    \x60P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond\n    \x60UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons))'));
  ck("accepted445 private target exact full contract",norm(aliasTarget).includes(norm("private theorem reverse_digits_cons (a : Nat) (A : List Nat) (c : Nat) : (digits (a::A).reverse c).reverse= (a+exitCarry A.reverse c)%10::(digits A.reverse c).reverse := by")));
  ck("pinned Standard zip full source",H.sha256(stdZip)==="b3b7c8f433da8676300e52f67ce8072e345d6b1c145f847b25e654a589bdd4ba");
  ck("pinned Standard TakeDrop full source",H.sha256(stdTakeDrop)==="efde6978ba539f9ff716caf8e85c23bf25d6e8f376d19d333e904b9eb288ef32");
  ck("complete Standard reverse_zipWith contract",norm(stdTakeDrop).includes(norm("theorem reverse_zipWith (h : l.length = l'.length) : (zipWith f l l').reverse = zipWith f l.reverse l'.reverse := by")));
  ck("complete Standard zipWith_comm contract",norm(stdZip).includes(norm("theorem zipWith_comm {f : α → β → γ} : ∀ {as : List α} {bs : List β}, zipWith f as bs = zipWith (fun b a => f a b) bs as")));
  const wrappers=[
    ["returning_phase43_seven_eight_eleven_one_middle_ten_exclusion","returning_phase43_seven_eight_eleven_one_middle_ten_eleven","Q h hsix hp hk7 h8"],
    ["returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_exclusion","returning_phase12_two_second9_seven_eight_eleven_one_middle_ten_eleven","Q h P hrow12 h9 hk7 h8"]
  ];
  for(const[n,p,args]of wrappers){
    const nd=ds.find(x=>x.name===n),pd=ps.find(x=>x.name===p),nt=typeParts(nd),pt=typeParts(pd),ands=conjunction(nt.result);
    ck("whole caller binders literal "+n,norm(nt.binders)===norm(pt.binders));
    ck("whole parent result literal "+n,ands&&norm(strip(ands[0]))===norm(strip(pt.result)));
    ck("exact appended actual conditional "+n,ands&&norm(ands[1])===norm("((Q 49).tail.tail.headD 0=11 → exitCarry (Q 49).tail.tail.tail.reverse 0=1 → MiddleTargets Q → (Q 45).tail.tail.tail.headD 0≠10)"));
    ck("same complete producer application "+n,source.includes("have hKeep := "+p+" "+args));
    ck("same actual trace projection "+n,nd.definition.includes("middle_ten_eleven_trace_impossible Q (hKeep.2 h11 hone hTargets ho).2"));
  }
  const trace=ps.find(x=>x.name==="MiddleTenElevenTrace"), td=mask(trace.definition);
  const ex=td.indexOf("∃"),comma=td.indexOf(",",ex),stop=td.indexOf("/-");
  const tb=td.slice(comma+1).trim(),fields=[];let rest=tb;
  while(true){const q=conjunction(rest);if(!q){fields.push(strip(rest));break;}fields.push(strip(q[0]));rest=q[1];}
  const wanted=["h45","h46","h47","h48","h49","hP","hC","hJ","hV","hT","hPne","hCne","hJne","hVne","hTne","hPr","hCr","hJr","hUreverse","hPf","hJf","hTf","hCword","hVword","hVlen","hMapOne","hMapEleven","hMapFull46","hMapCut48","hMapFull48"];
  ck("complete parent record field count30",fields.length===30);
  const obtain=clean.match(/obtain ⟨([\s\S]*?)⟩ := hTrace/);
  ck("five witnesses and30 fields in exact parent order",obtain&&norm(obtain[1])===["P","C","J","V","T",...wanted].join(","));
  const requiredFields={hC:"bounded C",hJ:"bounded J",hCr:"exitCarry C.reverse 1=1",hJr:"exitCarry J.reverse 1=1",hMapOne:"11::J=onePhase46Tail (9::C)"};
  for(const[name,expect]of Object.entries(requiredFields))ck("actual record field "+name,norm(fields[wanted.indexOf(name)])===norm(expect));
  const simple=typeParts(ds.find(x=>x.name==="eleven_one_middle_ten_exclusion")),sp=conjunction(simple.result);
  ck("whole raw middle parent retained",sp&&norm(sp[0])==="ElevenOneMiddleActualTraceQ");
  ck("raw conclusion only actual fourth10 exclusion",sp&&norm(sp[1])===norm("(Q 45).tail.tail.tail.headD 0≠10"));
  return {status:checks.every(x=>x.pass)?"PASS_STATIC_NOT_NATIVE":"REVIEWER_CHECK_FAILURE",checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),declarations:ds.map(({name,kind,private:p,header})=>({name,kind,private:p,header})),record_fields:fields};
}