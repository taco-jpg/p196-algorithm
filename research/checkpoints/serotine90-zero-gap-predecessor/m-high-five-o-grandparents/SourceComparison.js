function parseDH16Declaration(body,name){
 const re=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m"),m=re.exec(body);if(!m)throw Error("Missing declaration "+name);
 const cut=body.indexOf(":= by",m.index+m[0].length);if(cut<0)throw Error("Missing proof "+name);
 const type=body.slice(m.index+m[0].length,cut).trim();let dep=0,sep=-1;
 for(let j=0;j<type.length;j++){if("([{".includes(type[j]))dep++;if(")]}".includes(type[j]))dep--;if(type[j]===":"&&dep===0){sep=j;break}}
 if(sep<0)throw Error("Missing result "+name);const header=type.slice(0,sep).trim(),result=type.slice(sep+1).trim();const args=[];
 for(let j=0;j<header.length;j++){if(header[j]!=="(")continue;let d=1,k=j+1;for(;k<header.length&&d;k++){if(header[k]==="(")d++;if(header[k]===")")d--;}const g=header.slice(j+1,k-1);args.push(...g.slice(0,g.indexOf(":")).trim().split(/\s+/));j=k-1;}
 let end=body.slice(cut+2).search(/^(?:private (?:theorem|def) |theorem |example\b|#print\b|end\b|\/-)/m);end=end<0?body.length:cut+2+end;
 return{name,type,header,result,args,proof:body.slice(cut+2,end).trim(),declaration:body.slice(m.index,end).trim()};
}
function parseZeroSixteenAudits437(body) {
  const starts=[...body.matchAll(/^example\b/gm)].map(x=>x.index);
  return starts.map((start,index)=>{
    let end=index+1<starts.length?starts[index+1]:body.length;
    const tail=body.slice(start,end),q=tail.search(/^#print\b/m);if(q>=0)end=start+q;
    const block=body.slice(start,end).trim(),cut=block.lastIndexOf(":=");
    if(cut<0)throw Error("Missing direct-term audit delimiter "+index);
    const type=block.slice("example".length,cut).trim();let depth=0,sep=-1;
    for(let j=0;j<type.length;j++){const c=type[j];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;else if(c===":"&&depth===0){sep=j;break;}}
    if(sep<0)throw Error("Missing audit result "+index);
    const header=type.slice(0,sep).trim(),result=type.slice(sep+1).trim(),args=[];
    for(let j=0;j<header.length;j++){if(header[j]!=="(")continue;let d=1,k=j+1;for(;k<header.length&&d;k++){if(header[k]==="(")d++;else if(header[k]===")")d--;}const group=header.slice(j+1,k-1);const colon=group.indexOf(":");if(colon<0)throw Error("Missing binder colon");args.push(...group.slice(0,colon).trim().split(/\s+/));j=k-1;}
    return {index,header,result,args,proof:block.slice(cut+2).trim(),block};
  });
}


function norm(s){return String(s).replace(/\s+/g," ").trim();}
function need(condition,message){if(!condition)throw Error(message);}
function uncomment(s){
 let out="",depth=0,line=false,str=false,esc=false;
 for(let i=0;i<s.length;i++){
  const a=s[i],b=s[i+1];
  if(line){if(a==="\n"){line=false;out+="\n";}continue;}
  if(depth){if(a==="/"&&b==="-"){depth++;i++;}else if(a==="-"&&b==="/"){depth--;i++;}else if(a==="\n")out+="\n";continue;}
  if(str){out+=" ";if(esc)esc=false;else if(a==="\\")esc=true;else if(a==='"')str=false;continue;}
  if(a==="-"&&b==="-"){line=true;i++;out+=" ";continue;}
  if(a==="/"&&b==="-"){depth=1;i++;out+=" ";continue;}
  if(a==='"'){str=true;out+=" ";continue;}
  out+=a;
 }
 need(depth===0&&!str,"unterminated comment/string in selected source");
 return out;
}
function balanced(s){
 const pairs={")":"(","]":"[","}":"{","⟩":"⟨"},stack=[];
 for(const c of uncomment(s)){
  if("([{⟨".includes(c))stack.push(c);
  else if(Object.prototype.hasOwnProperty.call(pairs,c))need(stack.pop()===pairs[c],"mismatched delimiter "+c);
 }
 need(stack.length===0,"unclosed delimiters");
 return true;
}
function allContains(body,parts,label){
 for(const part of parts)need(norm(body).includes(norm(part)),label+": missing "+part);
}
function sameIdentity(U,body,record,label){
 const actual=U.rawIdentity(U.utf8Encode(body,33554432));
 U.assertIdentity(actual,record,label);
 return actual;
}
function countOccurrences(body,part){return body.split(part).length-1;}


function checkMHighFiveO433(input,U) {
  const observations=[];
  const get=role=>{const row=input.pool[input.roles[role]];need(row&&typeof row.body==="string","missing role "+role);return row.body;};
  const source=get("source"),audit=get("audit"),map=JSON.parse(get("operand_map")),manual=JSON.parse(get("manual"));
  const alpha=(s,mapping)=>s.replace(/\b(a|m|N|M)\b/g,x=>Object.prototype.hasOwnProperty.call(mapping,x)?mapping[x]:x);
  const observe=(name,fn)=>{try{fn();observations.push({name,status:"PASS"});}catch(e){observations.push({name,status:"FAIL",error:String(e)});}};
  observe("Frozen whole sources, FirstComplete and exact imports",()=>{
    need(Object.keys(input.pool).length===input.direct_whole_bodies,"direct whole body count");
    for(const [sha,row] of Object.entries(input.pool)){
      sameIdentity(U,row.body,row.record,"direct "+sha);
      need(sha===row.record.computed_git_blob,"pool key identity");
    }
    sameIdentity(U,input.N_author_complete_input.body,input.N_author_complete_input.record,"whole inherited N author input");
    const first=JSON.parse(get("first"));
    need(first.source.body===source&&first.audit.body===audit,"unchanged first pair");
    need(input.roles.source===input.selected.source.computed_git_blob&&input.roles.audit===input.selected.audit.computed_git_blob,"selected identities");
    need(source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.MTwoTwoFourFourHighParents\nimport P196.Direct196Nongrowth.NHighFiveRemainingOParents","two exact supplier imports");
    balanced(source);balanced(audit);
    need(!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(uncomment(source)),"no proof holes or unsupported tactics");
  });
  observe("Whole supplier results retained with only the declared renamings",()=>{
    const d=parseDH16Declaration(source,"m_high_five_o_grandparents");
    const m=parseDH16Declaration(get("M_source"),"m_two_two_four_four_high_parents");
    const n=parseDH16Declaration(get("N_source"),"n_one_one_two_two_high_five_parents");
    const mr=alpha(m.result,{a:"m",m:"k",N:"N",M:"M"});
    const nr=alpha(n.result,{a:"a",m:"m",N:"A",M:"N"});
    need(mr===map.calls[0].retained_result&&nr===map.calls[1].retained_result,"literal complete result copies after simultaneous alpha-renaming");
    need(map.calls[0].original_result===m.result&&map.calls[1].original_result===n.result,"complete originals retained");
    const expected="("+mr+") ∧ ("+nr+") ∧ ("+map.conditional_rows[0].exact_consequent+") ∧ ("+map.conditional_rows[1].exact_consequent+")";
    need(norm(d.result)===norm(expected),"both entire parent results first, then the two implications");
  });
  observe("Full15 caller and complete imported audit",()=>{
    const d=parseDH16Declaration(source,"m_high_five_o_grandparents");
    const audits=parseZeroSixteenAudits437(audit);
    const args="n t hn ht a m k A N M ha hm hk hM hWord";
    need(d.args.join(" ")===args,"exact fifteen inputs");
    need(audits.length===1,"one complete full15 imported audit");
    need(norm(audits[0].header)===norm(d.header)&&norm(audits[0].result)===norm(d.result),"whole full15 audit type");
    need(norm(audits[0].proof)==="m_high_five_o_grandparents "+args,"all ordered audit operands");
    allContains(d.header,["6 ≤ t","Canonical (orbit n (t - 2)) a A","Canonical (orbit n (t - 1)) m N","Canonical (orbit n t) k M","5 ≤ M"],"same supplied witnesses and exact age");
    need(!/\bomega\b/.test(d.proof),"no public solver");
    need(audit.includes("#print axioms P196.Direct196Nongrowth.MHighFiveOGrandparents.m_high_five_o_grandparents"),"complete axioms query");
  });
  observe("Two exact full12 applications, bounded room and pure clocks",()=>{
    const d=parseDH16Declaration(source,"m_high_five_o_grandparents");
    allContains(d.proof,[
      "MTwoTwoFourFourHighParents.m_two_two_four_four_high_parents n t hn htOne m k N M hm hk hM hWord",
      "NHighFiveRemainingOParents.n_one_one_two_two_high_five_parents n (t - 1) hn htFive a m A N haPrevious hm hNFive hNWord",
      "have hRetainedM := hMWhole",
      "Nat.le_trans (by decide : 5 ≤ 9) hN9",
      "have haPrevious : Canonical (orbit n ((t - 1) - 1)) a A := by rw [two_step_clock t] exact ha",
      "refine ⟨hRetainedM,hNWhole,?_,?_⟩"
    ],"exact source/API composition");
    need(countOccurrences(d.proof,"MTwoTwoFourFourHighParents.m_two_two_four_four_high_parents")===1,"one M supplier call");
    need(countOccurrences(d.proof,"NHighFiveRemainingOParents.n_one_one_two_two_high_five_parents")===1,"one N-five supplier call");
    allContains(parseDH16Declaration(source,"age_six_orders").type,["(t : Nat)","6 ≤ t","1 ≤ t ∧ 5 ≤ t-1"],"age6 boundary");
    const clock=parseDH16Declaration(source,"two_step_clock");
    need(clock.args.join(" ")==="t","unconditional one-Nat clock");
    need(norm(clock.result)==="(t-1)-1=t-2","exact two-step subtraction");
    need(manual.helpers.length===2&&manual.helpers.every(x=>x.Nat_values===1),"only two one-Nat helper assessments");
  });
  observe("Exact two/three O selections without new free-bit constraints",()=>{
    const d=parseDH16Declaration(source,"m_high_five_o_grandparents");
    const r17=map.conditional_rows[0],r18=map.conditional_rows[1];
    need(r17.M4===17&&r17.N4===8&&r17.backN5===1&&r17.O_prefixes.length===2,"17-tail correlation");
    need(r18.M4===18&&r18.N4===9&&r18.backN5===0&&r18.O_prefixes.length===3,"18-tail correlation");
    allContains(d.proof,[
      "intro hSeventeen","exact hEight.2","hSeventeen.symm.trans hNine.1",
      "exact Or.inl h0.2","exact Or.inr h1.2",
      "hEight.1.symm.trans h2.1","hEight.1.symm.trans h3.1","hEight.1.symm.trans h4.1",
      "intro hEighteen","hEighteen.symm.trans hEight.1","exact hNine.2",
      "hNine.1.symm.trans h0.1","hNine.1.symm.trans h1.1",
      "exact Or.inl h2.2","exact Or.inr (Or.inl h3.2)","exact Or.inr (Or.inr h4.2)"
    ],"complete pure-disjunction selections");
    need(!r17.exact_consequent.includes("backCarry (columnSum a A)")&&!r18.exact_consequent.includes("backCarry (columnSum a A)"),"no added O reflected-bit constraint");
    need(map.extra_occurrence_hypothesis===false,"no occurrence premise");
  });
  observe("Complete text creation and preserved dependency statuses",()=>{
    const inv=JSON.parse(get("creation_inverse"));
    need(inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.whole_bodies===3,"2/2/2/3 creation");
    need(inv.pairs.length===2&&inv.bodies.length===3,"complete creation shape");
    const bodyMap=Object.fromEntries(inv.bodies.map(x=>[x.record.computed_git_blob,x.body]));
    for(const row of inv.bodies)sameIdentity(U,row.body,row.record,"inverse body");
    for(const pair of inv.pairs){
      let textBody=bodyMap[pair.before.computed_git_blob];
      for(const s of pair.stages){
        need(textBody.slice(s.offset,s.offset+s.deleted.length)===s.deleted,"exact forward span");
        textBody=textBody.slice(0,s.offset)+s.inserted+textBody.slice(s.offset+s.deleted.length);
      }
      need(textBody===bodyMap[pair.after.computed_git_blob],"exact created body");
      for(const s of [...pair.stages].reverse()){
        need(textBody.slice(s.offset,s.offset+s.inserted.length)===s.inserted,"exact reverse span");
        textBody=textBody.slice(0,s.offset)+s.deleted+textBody.slice(s.offset+s.inserted.length);
      }
      need(textBody===bodyMap[pair.before.computed_git_blob],"exact original empty body");
    }
    const nFirst=JSON.parse(get("N_first_checks")),nFocus=JSON.parse(get("N_focused_checks"));
    need(nFirst.groups.filter(x=>x.status==="PASS").length===5&&nFirst.groups.filter(x=>x.status==="FAIL").length===3,"inherited first5/3 status");
    need(nFocus.groups.length===3&&nFocus.groups.every(x=>x.status==="PASS"),"inherited focused3 status");
    need(input.native_qualification.M_high.includes("full audit timed out")&&input.native_qualification.N_first.includes("UNKNOWN"),"M/N native limits preserved");
    need(input.native_qualification.N_five==="Native unrun."&&input.native_qualification.O_cuts==="Native unrun.","unrun dependencies preserved");
    need(input.counts_before_freeze.new_comparison===0&&input.counts_before_freeze.parent_replay===0,"new comparison only");
  });
  const failed=observations.filter(x=>x.status!=="PASS");
  return {schema:"p196-m-high-five-o-source-observations-v1",status:failed.length?"FAIL_SOURCE_OBSERVATIONS":"PASS_SOURCE_ONLY",invocations:1,observations,passed:observations.length-failed.length,failed,manual_topics:manual.topics.length,new_helpers:2,max_Nat_values:1,source_changes:0,parent_replay:0,native:0,model_evaluation:0,inverse_or_rank_evaluation:0};
}
