function checkMHighFourPSource433(input,U){
  const observations=[];
  const need=(b,m)=>{if(!b)throw Error(m)};
  const norm=s=>s.replace(/\s+/g,"");
  const bySha=new Map(input.bodies.map(x=>[x.record.computed_git_blob,x]));
  const B=role=>{const x=bySha.get(input.roles[role]);if(!x)throw Error("Missing role "+role);return x.body};
  const J=role=>JSON.parse(B(role));
  const D=Function(B("declaration_parser")+";return parseDH16Declaration;")();
  const A=Function(B("audit_parser")+";return parseZeroSixteenAudits437;")();
  const strip=s=>{
    s=s.trim();
    while(s[0]==="("&&s[s.length-1]===")"){
      let d=0,whole=true;
      for(let i=0;i<s.length;i++){if(s[i]==="(")d++;else if(s[i]===")")d--;if(d===0&&i<s.length-1){whole=false;break;}}
      if(!whole)break;s=s.slice(1,-1).trim();
    }return s;
  };
  const split=(s,token)=>{
    const out=[];let depth=0,last=0;
    for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(depth===0&&s.slice(i,i+token.length)===token){out.push(s.slice(last,i).trim());last=i+token.length;i+=token.length-1;}}
    out.push(s.slice(last).trim());return out;
  };
  const observe=(name,fn)=>{try{fn();observations.push({name,status:"PASS"});}catch(e){observations.push({name,status:"FAIL",error:String(e.message||e)});}};
  const endpoint="m_high_four_generation_p_five_reduction";
  let selected,parent,high,three,top;
  observe("Complete immutable bodies, unchanged first pair 和 exact creation inverse",()=>{
    need(input.bodies.length===input.whole_bodies,"Body count");
    for(const x of input.bodies)U.assertIdentity(U.rawIdentity(U.utf8Encode(x.body,33554432)),x.record,"body");
    const first=J("first_complete");
    need(first.source.body===B("source")&&first.audit.body===B("audit"),"First pair changed");
    const inv=J("creation_inverse"),lookup=new Map(inv.bodies.map(x=>[x.record.computed_git_blob,x.body]));
    need(inv.pairs.length===2&&inv.counts.stages===2&&inv.counts.positions===2,"Creation layout");
    for(const pair of inv.pairs){
      let current=lookup.get(pair.before.computed_git_blob);
      for(const stage of pair.stages){
        const before=current;
        for(const sp of stage.spans){need(current.slice(sp.offset_utf16,sp.offset_utf16+sp.deleted.length)===sp.deleted,"Forward deleted span");current=current.slice(0,sp.offset_utf16)+sp.inserted+current.slice(sp.offset_utf16+sp.deleted.length);}
        need(current===lookup.get(stage.after.computed_git_blob),"Stage after");
        let reverse=current;
        for(const sp of stage.spans.slice().reverse()){need(reverse.slice(sp.offset_utf16,sp.offset_utf16+sp.inserted.length)===sp.inserted,"Reverse inserted span");reverse=reverse.slice(0,sp.offset_utf16)+sp.deleted+reverse.slice(sp.offset_utf16+sp.inserted.length);}
        need(reverse===before,"Inverse reversal");
      }
      need(current===lookup.get(pair.after.computed_git_blob),"Pair after");
    }
  });
  observe("Exact full18 SAME four-generation caller",()=>{
    selected=D(B("source"),endpoint);
    const expected=["n","t","hn","ht","p","a","m","k","P","A","N","M","hp","ha","hm","hk","hM","hWord"];
    need(JSON.stringify(selected.args)===JSON.stringify(expected),"Full18 order");
    need(norm(selected.header)===norm(J("operand_map").header),"Complete header");
    const parts=["(hn : 0 < n)","(ht : 6 ≤ t)","(hp : Canonical (orbit n (t - 3)) p P)","(ha : Canonical (orbit n (t - 2)) a A)","(hm : Canonical (orbit n (t - 1)) m N)","(hk : Canonical (orbit n t) k M)","(hM : 5 ≤ M)"];
    for(const p of parts)need(norm(selected.header).includes(norm(p)),"Missing caller "+p);
    need(!/\b(?:hGuard|hOccurrence|hExtra)\b/.test(selected.header),"Added caller premise");
  });
  observe("Whole M result 和 both complete P results, including two lets",()=>{
    selected=selected||D(B("source"),endpoint);
    parent=D(B("M_source"),"m_high_five_o_grandparents");
    high=D(B("O_high_source"),"numeric_ten_nine_eleven_zero_eight_nine_parents");
    three=D(B("O_three_source"),"o_three_remaining_p_parents");
    top=split(selected.result,"∧");
    need(top.length===4,"Four top result groups");
    need(norm(strip(top[0]))===norm(parent.result),"Whole M parent");
    const arms=split(strip(top[1]),"∨");
    need(arms.length===2,"Two complete P arms");
    const alpha=s=>s.replace(/\bo\b/g,"a").replace(/\bO\b/g,"A");
    need(norm(strip(arms[0]))===norm(alpha(high.result)),"Whole O-high result");
    need(norm(strip(arms[1]))===norm(alpha(three.result)),"Whole O-three result");
    need((three.result.match(/\blet\b/g)||[]).length===2,"Two let bindings");
    need(three.result.includes("backCarry q P 5≤1"),"Free reflected fifth bound");
    need(three.result.includes("(u 4=17 ∧ q 4=7 ∧ carry q 5=0)")&&three.result.includes("(u 4=18 ∧ q 4=8 ∧ carry q 5=0)"),"Free-tail branches");
    need(JSON.stringify([parent.args.length,high.args.length,three.args.length])==="[15,12,12]","Supplier arities");
  });
  observe("Three exact supplier applications 和 boundary clock/width projections",()=>{
    selected=selected||D(B("source"),endpoint);
    const proof=norm(selected.proof),map=J("operand_map");
    for(const call of map.calls){
      need(selected.proof.split(call.endpoint).length-1===1,"Call count "+call.endpoint);
      need(proof.includes(norm(call.endpoint+" "+call.arguments.join(" "))),"Ordered operands "+call.endpoint);
    }
    for(const s of [
      "have hNData := hWhole.2.1.1",
      "have hAFive : 5 ≤ A := Nat.le_trans (by decide : 5 ≤ 8) hAEight",
      "have hClock := older_age_six t ht",
      "have hpPrevious : Canonical (orbit n ((t - 2) - 1)) p P := by rw [hClock.2.2] exact hp",
      "rcases hWhole.2.1.2 with h0 | h1 | h2 | h3 | h4"
    ])need(proof.includes(norm(s)),"Missing transport "+s);
    const clock=D(B("source"),"older_age_six");
    need(JSON.stringify(clock.args)==='["t","ht"]',"One-Nat helper binders");
    need(norm(clock.result)==="1≤t-2∧4≤t-2∧(t-2)-1=t-3","Clock result");
  });
  observe("Exact two/three correlated P alternatives with outgoing phase",()=>{
    selected=selected||D(B("source"),endpoint);top=top||split(selected.result,"∧");
    const row=(v,c)=>"("+v.map((x,i)=>"columnSum p P "+i+" = "+x).join(" ∧ ")+" ∧ carry (columnSum p P) P = "+c+")";
    const expected17=row([5,4,15,9,13],0)+" ∨ "+row([9,10,10,9,7],1);
    const expected18=row([5,4,15,9,14],0)+" ∨ "+row([9,10,10,9,9],1)+" ∨ "+row([9,10,10,9,8],1);
    need(norm(strip(top[2]))===norm("columnSum k M 4 = 17 → "+expected17),"M17 result");
    need(norm(strip(top[3]))===norm("columnSum k M 4 = 18 → "+expected18),"M18 result");
    const p=norm(selected.proof);
    need(p.includes(norm("(hRetainedM.2.2.1 hSeventeen).2.2"))&&p.includes(norm("(hRetainedM.2.2.2 hEighteen).2.2")),"Retained selector source");
    need(p.includes(norm("rcases hPTail with hEight | hNine"))&&p.includes(norm("rcases hPTail with hNine | hSeventeen | hEighteen")),"Complete supplier-tail cases");
    need(p.includes(norm("refine ⟨hRetainedM,Or.inl hRetainedP,?_,?_⟩"))&&p.includes(norm("refine ⟨hRetainedM,Or.inr hRetainedP,?_,?_⟩")),"Whole conjunction construction");
  });
  observe("Full imported audits18/19/19 with complete results 和 exact applications",()=>{
    selected=selected||D(B("source"),endpoint);top=top||split(selected.result,"∧");
    const audits=A(B("audit")),qualified="P196.Direct196Nongrowth.MHighFourGenerationPFiveReduction."+endpoint;
    need(JSON.stringify(audits.map(x=>x.args.length))==="[18,19,19]","Audit arities");
    need(norm(audits[0].header)===norm(selected.header)&&norm(audits[0].result)===norm(selected.result),"Full18 audit");
    const call=qualified+" "+selected.args.join(" ");
    need(norm(audits[0].proof)===norm("by exact "+call),"Full18 application");
    for(let i=1;i<=2;i++){
      const arg=i===1?"hSeventeen":"hEighteen",tail=i===1?17:18;
      need(norm(audits[i].header)===norm(selected.header+" ("+arg+" : columnSum k M 4 = "+tail+")"),"Audit appended selector");
      const implication=split(strip(top[i+1]),"→");need(implication.length===2,"Conditional split");
      need(norm(audits[i].result)===norm(implication[1]),"Full19 result");
      const projection=i===1?".2.2.1 ":".2.2.2 ";
      need(norm(audits[i].proof)===norm("by exact ("+call+")"+projection+arg),"Full19 application");
    }
    need(B("audit").includes("open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization"),"Audit namespace");
    need(B("audit").includes("#print axioms "+qualified),"Audit axiom query");
  });
  observe("Selected O-high public interface is unchanged; closed supplier joins are data",()=>{
    const R1=B("O_high_R1_source"),native=B("O_high_source");
    const publicStart="theorem ten_nine_eleven_zero_eight_nine_nongrowing_profile";
    need(R1.slice(R1.indexOf(publicStart))===native.slice(native.indexOf(publicStart)),"Native public suffix changed");
    const identity=J("O_high_native_identity");
    need(identity.selected.git_blob===input.roles.O_high_source&&identity.public_suffix_literal===true&&identity.audit_literal===true,"Native identity binding");
    const mr=J("M_peer_review"),or=J("O_three_peer_review"),hr=J("O_high_peer_review");
    need(mr.source.computed_git_blob===input.roles.M_source,"M peer source binding");
    need(or.selected.source.computed_git_blob===input.roles.O_three_source&&or.selected.audit.computed_git_blob===input.roles.O_three_audit,"O-three peer binding");
    need(input.roles.O_high_peer_review==="dcfbcc3281c5b4609231842e253eb7237e655e3c","O-high R1 peer binding");
    need(hr!==null,"O-high held review");
  });
  observe("New proof scope, literal history 和 no source/kernel execution claim",()=>{
    selected=selected||D(B("source"),endpoint);
    const privateNames=[...B("source").matchAll(/^private theorem ([A-Za-z0-9_]+)/gm)].map(x=>x[1]);
    need(JSON.stringify(privateNames)==='["older_age_six"]',"Private inventory");
    need(!/\b(?:omega|simp_all|native_decide|decide\s*\+kernel|sorry|admit)\b/.test(selected.proof),"Public solver/proof hole");
    need(!/\b(?:choose|Classical\.choose|funext)\b/.test(selected.proof),"New witness or function equality");
    need(input.histories.source_changes===0&&input.histories.author_comparison_invocations===0,"Input comparison/history baseline");
    const manual=J("manual");
    need(manual.counts.new_helpers===1&&manual.counts.public_solver===0,"Manual scope");
    need(manual.topics.length===15&&manual.helper_assessments.length===1,"Manual topic inventory");
    need(input.source_status==="SOURCE_ONLY_UNCOMPILED"&&input.limits.native===0&&input.limits.provider_replay===0,"Acceptance limits");
  });
  return {schema:"P196.MHighFourGenerationPFiveReduction.AuthorChecks.433.v1",status:observations.every(x=>x.status==="PASS")?"PASS_SOURCE_ONLY":"FAIL_PRESERVED",invocations:1,total:observations.length,passed:observations.filter(x=>x.status==="PASS").length,failed:observations.filter(x=>x.status!=="PASS"),observations,scope:"New composition static source/API contracts only",native:0,provider_replay:0,model_run:0,predecessor_inverse:0,rank_propagation:0};
}
