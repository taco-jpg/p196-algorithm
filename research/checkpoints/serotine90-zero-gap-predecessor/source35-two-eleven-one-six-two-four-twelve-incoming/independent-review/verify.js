"use strict";
function verifyTwoElevenOneSixTwoFourTwelveIndependent(input){
  const U=Function(input.byte_utility.raw+";return P196RawDataBytes;")();
  const checks=[];
  function ck(name,pass,detail=null){checks.push({name,pass:!!pass,detail});if(!pass)throw Error("FAIL: "+name);}
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function idok(s,id){const a=identity(s);return a.bytes===id.bytes&&a.computed_git_blob===id.computed_git_blob&&a.sha256===id.sha256;}
  const rows=new Map(input.sources.map(s=>[s.role,s]));
  const g=rows.get("new_source").raw,aud=rows.get("full10_audit").raw,m=rows.get("accepted_M3_source").raw,f=rows.get("accepted_Foundation_source").raw,donor=rows.get("literal_helper_donor").raw;
  const imports=s=>[...s.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);
  const count=(s,p)=>s.split(p).length-1;
  const norm=s=>s.replace(/\s+/g," ").trim();
  function declaration(s,name){
    const mark="theorem "+name,at=s.indexOf(mark),en=s.indexOf(" := by",at);
    if(at<0||en<0||count(s,mark)!==1)throw Error("declaration "+name);return s.slice(at,en);
  }
  function splitHeader(h){
    let d=0,b=0,start=h.indexOf("\n");
    for(let i=start;i<h.length;i++){if(h[i]==="(")d++;else if(h[i]===")")d--;else if(h[i]==="[")b++;else if(h[i]==="]")b--;else if(h[i]===":"&&!d&&!b)return {caller:h.slice(start,i),result:h.slice(i+1)};}throw Error("header");
  }
  function binderRows(c){
    const r=[];let d=0,start;
    for(let i=0;i<c.length;i++){if(c[i]==="("){if(d===0)start=i+1;d++;}else if(c[i]===")"){d--;if(!d){const v=c.slice(start,i),j=v.indexOf(":");if(j<0)throw Error("binder");for(const name of v.slice(0,j).trim().split(/\s+/))r.push({name,type:v.slice(j+1).trim()});}}}if(d)throw Error("parenthesis");return r;
  }
  function codeOnly(s){
    let d=0,out="",line=false,str=false,esc=false;
    for(let i=0;i<s.length;i++){
      const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(d){if(c==="/"&&n==="-"){d++;i++;out+="  ";}else if(c==="-"&&n==="/"){d--;i++;out+="  ";}else out+=c==="\n"?"\n":" ";continue;}
      if(str){out+=c;if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}
      if(c==='"'){str=true;out+=c;}else if(c==="-"&&n==="-"){line=true;i++;out+="  ";}else if(c==="/"&&n==="-"){d=1;i++;out+="  ";}else out+=c;
    }if(d||str)throw Error("lexical boundary");return out;
  }
  ck("independent source review schema",input.schema==="p196-two-eleven-one-six-two-four-twelve-source-review-input-v1");
  ck("exact byte utility",idok(input.byte_utility.raw,input.byte_utility.identity)&&input.byte_utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  for(const s of input.sources)ck("complete source/audit identity "+s.role,idok(s.raw,s.identity));
  ck("selected new source",rows.get("new_source").identity.computed_git_blob==="7f02c829845d8689d43cb945b260cedc7d312fee");
  ck("selected full10 audit",rows.get("full10_audit").identity.computed_git_blob==="be71d478c99c17e462d083141c6da5f416c3cbfd");
  ck("exact existing M3 source",rows.get("accepted_M3_source").identity.computed_git_blob==="5207a3b59edc247497c92b80195729de356335ed");
  ck("exact accepted Foundation source",rows.get("accepted_Foundation_source").identity.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  ck("three-node two-edge selected import cone",eq(imports(g),["P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenIncomingClock"])&&eq(imports(m),["P196.Foundations.LychrelDigitSums"])&&eq(imports(f),["Std"]));
  const short="two_incoming_two_eleven_one_six_two_four_twelve_profile";
  const full="P196.Actual196NongrowthAdjacency.ZeroGapTwoElevenOneSixTwoFourTwelveIncoming."+short;
  const h=declaration(g,short),parts=splitHeader(h),bs=binderRows(parts.caller),ah="example"+h.slice(("theorem "+short).length);
  ck("full10 independently parsed",bs.length===10&&eq(bs.map(x=>x.name),["v","q","V","Q","hv","hq","hVQ","hvq","hW","hHead"]));
  ck("complete public and imported headers match",count(aud,ah+" := by")===1);
  ck("full explicit audit invocation",aud.includes("exact "+full+"\n    v q V Q hv hq hVQ hvq hW hHead"));
  ck("public and imported axiom requests unchanged",g.includes("#print axioms "+short)&&aud.includes("#print axioms "+full));
  ck("no supplied nongrowth or leading bits",!bs.some(b=>/\b(hNG|hG|alpha|beta|gamma|clock)\b/.test(b.name))&&parts.caller.includes("(hv : Admissible V v) (hq : Admissible Q q)"));
  ck("earlier physical edge and exact width retained",parts.caller.includes("(hVQ : nextWidth v V = Q)")&&parts.caller.includes("(hvq : ∀ i, i < Q → nextColumns v V i = q i)"));
  ck("target seven-cell room remains explicit",parts.caller.includes("(hW : 7 ≤ nextWidth q Q)"));
  ck("exact seven target coefficients",parts.caller.includes("[2,11,1,6,2,4,12]")&&parts.caller.includes("nextColumns q Q 6"));
  ck("full M3 clock result preserved",parts.result.startsWith("\n    TwoElevenIncomingClockProfile v q V Q ∧ 7 ≤ Q ∧"));
  ck("result complete coefficient list",parts.result.includes("[q 0,q 1,q 2,q 3,q 4,q 5,q 6] = [1,5,10,12,10,11,15]"));
  ck("result complete lower cut list",norm(parts.result).includes(norm("[carry q 0,carry q 1,carry q 2,carry q 3,\n      carry q 4,carry q 5,carry q 6,carry q 7] = [0,0,0,1,1,1,1,1]")));
  ck("result complete reflected cut list",norm(parts.result).includes(norm("[carry q Q,carry q (Q-1),carry q (Q-2),carry q (Q-3),\n      carry q (Q-4),carry q (Q-5),carry q (Q-6),carry q (Q-7)] =\n      [0,0,1,1,1,1,1,1]")));
  const mh=declaration(m,"two_incoming_two_eleven_clock"),mb=binderRows(splitHeader(mh).caller);
  ck("M3 complete full11 source interface",mb.length===11&&eq(mb.map(x=>x.name),["v","q","V","Q","hv","hq","hVQ","hvq","hW","h0","h1"]));
  ck("M3 width premise is four",mh.includes("(hW : 4 ≤ nextWidth q Q)")&&mh.includes("(h0 : nextColumns q Q 0 = 2)")&&mh.includes("(h1 : nextColumns q Q 1 = 11)"));
  const profile=["def TwoElevenIncomingClockProfile (v q : Nat → Nat) (V Q : Nat) : Prop :=",
    "  4 ≤ V ∧ 5 ≤ Q ∧ V+1 = Q ∧",
    "  carry v V = 1 ∧ carry q Q = 0 ∧",
    "  q 0 = 1 ∧ q 1 = 5 ∧ carry q 1 = 0 ∧ carry q 2 = 0 ∧",
    "  carry q (Q-1) = 0 ∧ carry q (Q-2) = 1 ∧",
    "  v 0 = 10 ∧ carry v 1 = 1 ∧",
    "  ((v 1 = 4 ∧ carry v 2 = 0 ∧ carry v (V-1) = 0) ∨",
    "   (v 1 = 13 ∧ carry v 2 = 1 ∧ carry v (V-1) = 1))"].join("\n");
  ck("M3 complete profile definition exact",m.includes(profile));
  ck("M3 called exactly once with both real rows",count(g,"have hClock := two_incoming_two_eleven_clock")===1&&g.includes("two_incoming_two_eleven_clock v q V Q hv hq hVQ hvq (by omega) h0 h1"));
  ck("M3 result copied before destructuring",g.includes("have hData := hClock\n  rcases hData with ⟨_, _, _, _, hNG, hq0, hq1, hL1, hL2, hH1, hH2, _, _, _⟩"));
  ck("nongrowth and width seven derived internally",g.includes("have hQ : 7 ≤ Q := by simpa only [nextWidth, hNG, if_true] using hW"));
  ck("lower cut zero literal",g.includes("have hL0 : carry q 0 = 0 := rfl"));
  const helper=g.slice(g.indexOf("private theorem same_nongrowing_cell_balance"),g.indexOf("\ntheorem "+short)).trimEnd();
  const dh=donor.slice(donor.indexOf("private theorem same_nongrowing_cell_balance"),donor.indexOf("\ntheorem five_two")).trimEnd();
  ck("helper literal normalized885a provenance",helper===dh);
  ck("helper retains exact physical laws",helper.includes("folded_carry_transition u U i hi hu.2.2.2.1")&&helper.includes("next_column_no_overflow u U i hi hu.2.2.2.1 hNG")&&helper.includes("rw [hIndex] at hHigh hEmit"));
  ck("Foundation exact quotient and balance laws",f.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10")&&f.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)"));
  ck("Foundation bounds include cut at full width",f.includes("∀ i, i ≤ L → carry q i ≤ 1"));
  const cells=[
    {i:2,target:1,value:10,low:0,high:1,nextLow:1,nextHigh:1},
    {i:3,target:6,value:12,low:1,high:1,nextLow:1,nextHigh:1},
    {i:4,target:2,value:10,low:1,high:1,nextLow:1,nextHigh:1},
    {i:5,target:4,value:11,low:1,high:1,nextLow:1,nextHigh:1},
    {i:6,target:12,value:15,low:1,high:1,nextLow:1,nextHigh:1}
  ];
  for(const c of cells){
    const i=c.i,j=i+1;
    ck("cell"+i+" normalized lower quotient",g.includes("change carry q "+j+" = (q "+i+" + carry q "+i+") / 10 at hLow"+j));
    ck("cell"+i+" normalized reflected quotient",g.includes("change carry q (Q-"+i+") = (q "+i+" + carry q (Q-"+j+")) / 10 at hHigh"+i));
    ck("cell"+i+" normalized physical emission",g.includes("change nextColumns q Q "+i+" + 10 * (carry q "+j+" + carry q (Q-"+i+")) =\n    2 * q "+i+" + carry q "+i+" + carry q (Q-"+j+") at hEmit"+i));
    ck("cell"+i+" admissible coefficient and bounded ports",g.includes("have b"+i+" := hq.2.2.1 "+i+" (by omega)")&&g.includes("carry_bounded q Q hq.2.2.1 "+j+" (by omega)")&&g.includes("carry_bounded q Q hq.2.2.1 (Q-"+j+") (Nat.sub_le Q "+j+")"));
    ck("cell"+i+" actual earlier cuts substituted",g.includes("rw [hL"+i+"] at hLow"+j+" hEmit"+i)&&g.includes("rw [hH"+i+"] at hHigh"+i+" hEmit"+i)&&g.includes("rw [h"+i+"] at hEmit"+i));
    ck("cell"+i+" exact forced conjunction",g.includes("have hCell"+i+" : q "+i+" = "+c.value+" ∧ carry q "+j+" = "+c.nextLow+" ∧\n      carry q (Q-"+j+") = "+c.nextHigh+" := by omega"));
    ck("cell"+i+" displayed fixed balance",Math.floor((c.value+c.low)/10)===c.nextLow&&Math.floor((c.value+c.nextHigh)/10)===c.high&&c.target+10*(c.nextLow+c.high)===2*c.value+c.low+c.nextHigh,{qualification:"One displayed solution identity, not a candidate census or compiler run."});
  }
  ck("all five cells use same row and nongrowth",count(g,"same_nongrowing_cell_balance q Q ")===5&&[2,3,4,5,6].every(i=>g.includes("same_nongrowing_cell_balance q Q "+i+" hq (by omega) hNG")));
  ck("three complete list constructors",g.includes("refine ⟨hClock,hQ,?_,?_,?_⟩")&&g.includes("simp only [hq0,hq1,hq2,hq3,hq4,hq5,hq6]")&&g.includes("simp only [hL0,hL1,hL2,hL3,hL4,hL5,hL6,hL7]")&&g.includes("simp only [hNG,hH1,hH2,hH3,hH4,hH5,hH6,hH7]"));
  ck("all fifteen opaque-index normalization commands",count(g,"  change ")===15);
  ck("new source uses no unchecked proof mechanism",!/\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|sorryAx)\b/.test(codeOnly(g)));
  ck("standard selected source options",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"].every(t=>count(g,t)===1));
  ck("only one new public theorem",[...codeOnly(g).matchAll(/^theorem /gm)].length===1&&[...codeOnly(g).matchAll(/^private theorem /gm)].length===1);
  ck("no canonical replacement or extra actual-time claim",!/\b(Canonical|orbit|choose|numeric196_width_bounds)\b/.test(codeOnly(g)));
  ck("complete SourceEvidence authenticated",idok(input.source_evidence.raw,input.source_evidence.identity)&&input.source_evidence.identity.computed_git_blob==="5290049042746c4f479c2f0f7a9094a8bfbe902b");
  const ev=JSON.parse(input.source_evidence.raw);
  ck("SourceEvidence exact endpoint and source",ev.endpoint===full&&ev.source==="7f02c829845d8689d43cb945b260cedc7d312fee"&&ev.full_audit==="be71d478c99c17e462d083141c6da5f416c3cbfd"&&ev.explicit_arguments===10);
  ck("SourceEvidence complete caller and result",parts.caller.trim()===ev.full_arguments.trim()&&parts.result.trim()===ev.full_result.trim());
  ck("SourceEvidence five recorded local results agree",ev.local_cells.length===5&&ev.local_cells.every((r,i)=>r.column===cells[i].i&&r.output===cells[i].target&&r.incoming_low===cells[i].low&&r.incoming_reflected===cells[i].high&&eq(r.solutions,[{coefficient:cells[i].value,next_low:cells[i].nextLow,next_high:cells[i].nextHigh}])));
  ck("M3 existing source and object descriptor retained without acquisition",ev.dependency.source==="5207a3b59edc247497c92b80195729de356335ed"&&ev.dependency.existing_R95_object.bytes===941624&&ev.dependency.existing_R95_object.git_blob==="87dc779b282f5b7a78249863410da1507b7681fb"&&ev.dependency.current_context_admission==="71548e7da701beb3bd17bc43ed9b44ceedb27fab"&&ev.dependency.dependency_recompilation_requested===false);
  ck("future native authority remains null",Object.values(ev.future).every(x=>x===null)&&ev.local_checks_are_not_Lean_acceptance===true&&ev.global_P196==="UNRESOLVED");
  ck("no new runtime or proof-replay action",Object.values(input.operations).every(x=>x===0));
  return {schema:"p196-two-eleven-one-six-two-four-twelve-independent-checks-v1",status:"PASS_SOURCE_AUDIT_ONLY_NATIVE_PENDING",checks_passed:checks.length,failures:0,scope:{new_sources:1,full_public_endpoints:1,full_explicit_arguments:10,selected_closure_nodes:3,selected_project_edges:2,copied_helper_provenance_sources:1},new_source:rows.get("new_source").identity,full_audit:rows.get("full10_audit").identity,corrections:[],qualification:"Mathematical/source/interface review of the immutable new source, complete audit, SourceEvidence, and exact existing M3/Foundation interfaces. No old theorem proof replay, new enumeration, object read, Lean execution, occurrence, or global exclusion claim.",checks};
}
