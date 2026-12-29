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


function reviewGrowingFiveZero433(input,U) {
  const observations=[];
  const author=JSON.parse(input.author_input.body);
  const role=name=>{const row=author.pool[author.role_refs[name]];need(row&&typeof row.body==="string","missing whole author role "+name);return row.body;};
  const source=role("source"),audit=role("audit"),manual=JSON.parse(input.peer_manual.body);
  const observe=(name,fn)=>{try{fn();observations.push({name,status:"PASS"});}catch(e){observations.push({name,status:"FAIL",error:String(e)});}};
  observe("Exact frozen selected bodies and complete direct custody",()=>{
    sameIdentity(U,input.author_input.body,input.author_input.record,"complete author input");
    for(const [sha,row] of Object.entries(author.pool)){
      sameIdentity(U,row.body,row.record,"author pool "+sha);
      need(sha===row.record.computed_git_blob,"pool identity key");
    }
    for(const [name,row] of Object.entries(input.author_final))sameIdentity(U,row.body,row.record,"author final "+name);
    sameIdentity(U,input.peer_manual.body,input.peer_manual.record,"independent manual");
    need(author.role_refs.source===input.selected.source.computed_git_blob,"selected source");
    need(author.role_refs.audit===input.selected.audit.computed_git_blob,"selected audit");
    need(author.whole_body_count===Object.keys(author.pool).length,"author pool count");
    const first=JSON.parse(role("first_complete"));
    need(JSON.stringify(first).includes(input.selected.source.computed_git_blob),"immutable first source binding");
    need(JSON.stringify(first).includes(input.selected.audit.computed_git_blob),"immutable first audit binding");
    balanced(source);balanced(audit);
    need(!/\b(sorry|admit|axiom|native_decide|by_contra)\b/.test(uncomment(source)),"no proof holes or unavailable alternate tactic");
  });
  observe("Full6 and full12 imported contracts",()=>{
    const names=["five_zero_output_nongrowing","canonical_five_zero_predecessor_nongrowing"];
    const expectedArgs=["q L hq hL h0 h1","n t ht m l M L hm hl hL h0 h1"];
    const audits=parseZeroSixteenAudits437(audit);
    need(audits.length===2,"two full imported examples");
    for(let i=0;i<names.length;i++){
      const d=parseDH16Declaration(source,names[i]),a=audits[i];
      need(d.args.join(" ")===expectedArgs[i],"ordered public operands "+names[i]);
      need(norm(a.header)===norm(d.header)&&norm(a.result)===norm(d.result),"full audited type "+names[i]);
      need(norm(a.proof)==="by exact "+names[i]+" "+expectedArgs[i],"full audited application "+names[i]);
      need(!/\bomega\b/.test(d.proof),"public solver absent "+names[i]);
      need(audit.includes("#print axioms Direct196Nongrowth.GrowingFiveZeroExclusion."+names[i]),"full axioms query "+names[i]);
    }
    const raw=parseDH16Declaration(source,names[0]),can=parseDH16Declaration(source,names[1]);
    need(norm(raw.result)==="carry q L = 0","raw excludes growth only");
    allContains(can.result,["3 ≤ L","3 ≤ M","carry (columnSum m M) M = 0","M = L","∀ i, i < L → nextColumns (columnSum m M) M i = columnSum l L i"],"complete canonical result");
    need(!/\bhn\b/.test(can.header),"no added positive-seed hypothesis");
  });
  observe("Raw carry cases and exact zero/reflected API application",()=>{
    const d=parseDH16Declaration(source,"five_zero_output_nongrowing");
    allContains(d.proof,[
      "by_cases hZero : carry q L = 0",
      "carry_bounded q L hq.2.2.1 L (Nat.le_refl L)",
      "next_zero_overflow q L 1 hq.1 hGrow hRoom.2.2 h1",
      "simpa only [Nat.sub_self] using hNextZero.2.2.2",
      "simpa only [backCarry, Nat.sub_zero] using hGrow",
      "back_column_equation q L 0 hq.2.2.2.1 hq.1",
      "next_column_overflow_outer q L hq.1 hGrow",
      "carry_bounded q L hq.2.2.1 1 hRoom.2.1",
      "backCarry_bounded q L 1 hq.2.2.1"
    ],"raw operands and index direction");
    for(const api of manual.api_bindings){
      const provider=api.name==="canonical_columns_agree"?role("prefix_obstruction"):role("foundation");
      need(norm(parseDH16Declaration(provider,api.name).type)===norm(api.complete_type),"exact provider interface "+api.name);
    }
    need(source.startsWith("import P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction\n"),"canonical import");
    need(role("prefix_obstruction").startsWith("import P196.Foundations.LychrelDigitSums\n"),"Foundation transit import");
    need(norm(source).includes("open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization CarryHistory DecimalZeroGap"),"required namespaces open");
  });
  observe("Width2, predecessor room, t1 and SAME complete map",()=>{
    const d=parseDH16Declaration(source,"canonical_five_zero_predecessor_nongrowing");
    allContains(d.proof,[
      "NormalizationBridge.canonical_admissible (orbit n t) l L hl",
      "rcases current_width_split L hL with hTwo | hThree",
      "simpa using (hOutput.2.2.2.1 0 hOutput.1)",
      "rw [h0, h1] at hMirror",
      "change orbit n (t - 1 + 1) = orbit n t",
      "rw [previous_time t ht]",
      "representation_next (orbit n (t - 1)) m (columnSum m M) M hm (fun _ _ => rfl)",
      "DecimalPrefixObstruction.canonical_columns_agree (step (orbit n (t - 1))) d l (nextWidth (columnSum m M) M) L hd hlStep",
      "(hRepresentation i hiNext).symm.trans (hSame i hiNext)",
      "M = L ∨ M + 1 = L",
      "predecessor_room M L hLThree hWidthCases",
      "five_zero_output_nongrowing (columnSum m M) M hInput hMTwo ((hMap 0 hOutput.1).trans h0) ((hMap 1 (two_room L hL).1).trans h1)",
      "simpa only [nextWidth, hZero, if_true] using hWidth",
      "exact ⟨hLThree, hMThree, hZero, hSameWidth, hMap⟩"
    ],"canonical witness/clock/domain joins");
    need(!/\bobtain\s+⟨m\s*,|\bobtain\s+⟨l\s*,/.test(d.proof),"supplied m/l not reselected");
  });
  observe("Universal private inlets and substantive helper review",()=>{
    const helpers=manual.helper_assessments;
    need(helpers.length===6&&helpers.every(x=>x.nat_values<=3),"six bounded helper assessments");
    for(const h of helpers)parseDH16Declaration(source,h.name);
    const scalar=parseDH16Declaration(source,"scalar_five_zero_impossible");
    allContains(scalar.type,["(x c b : Nat)","(_hx : x ≤ 18)","(hc : c ≤ 1)","(hb : b ≤ 1)","5 + 10 * c = x + 1","10 = x + b",": False"],"universal scalar bounds and equations");
    allContains(scalar.proof,["c = 0 ∨ c = 1","rcases hCases with rfl | rfl"],"both bit cases");
    allContains(parseDH16Declaration(source,"predecessor_room").type,["3 ≤ L","M = L ∨ M + 1 = L","2 ≤ M"],"predecessor boundary");
    allContains(parseDH16Declaration(source,"previous_time").type,["1 ≤ t","t - 1 + 1 = t"],"t1 subtraction");
    need(manual.provenance.selected_source_authorship===false&&manual.provenance.selected_source_repairs===false,"selected-source independence disclosure");
  });
  observe("Complete text creation and preserved author first history",()=>{
    const inv=JSON.parse(role("creation_inverse"));
    need(inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.complete_bodies===3,"self-described2/2/2/3");
    need(inv.pairs.length===2&&inv.stages.length===2&&inv.positions.length===2&&inv.complete_bodies.length===3,"complete text shape");
    for(const b of inv.complete_bodies)sameIdentity(U,b.body,b.record,"inverse complete body");
    for(const pair of inv.pairs){
      need(pair.before===null&&pair.forward.operation==="create"&&pair.reverse.operation==="delete_exact_file","exact create/delete operations");
      need(pair.forward.body===pair.reverse.expected_body,"forward/reverse literal agreement");
      sameIdentity(U,pair.forward.body,pair.after,"created selected body");
      need(pair.forward.body===(pair.after.computed_git_blob===input.selected.source.computed_git_blob?source:audit),"selected body retained");
    }
    const checks=JSON.parse(input.author_final.checks.body);
    need(checks.status==="PASS"&&checks.observations===29&&checks.passed===29&&checks.failed===0&&checks.invocation===1&&checks.first_outcome===true,"literal first29 outcome");
    const history=JSON.parse(role("preparation_history"));
    need(history.selected_source_changes===0&&history.native_invocations===0,"unchanged source/no native history");
    const correction=history.events.find(x=>x.event==="prepublication_operand_map_namespace_correction");
    need(correction&&correction.source_changed===false&&correction.audit_changed===false,"metadata-only namespace history");
    need(correction.span.old==="FoldedDecimal.carry_bounded"&&correction.span.new==="DecimalDigits.carry_bounded","exact namespace qualification");
    need(input.invocations_before_freeze.independent_comparison===0&&input.invocations_before_freeze.author_comparison_replay===0,"new comparison only");
  });
  const failed=observations.filter(x=>x.status!=="PASS");
  return {schema:"p196-growing-five-zero-independent-source-observations-v1",status:failed.length?"FAIL_SOURCE_OBSERVATIONS":"PASS_SOURCE_ONLY",invocations:1,observations,passed:observations.length-failed.length,failed,manual_topics:manual.topics.length,helper_assessments:manual.helper_assessments.length,source_changes:0,author_replay:0,native:0,scalar_enumeration:0,inverse_or_rank_evaluation:0};
}
