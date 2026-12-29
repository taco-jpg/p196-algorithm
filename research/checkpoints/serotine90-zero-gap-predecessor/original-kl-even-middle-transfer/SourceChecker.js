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


function checkEvenMiddleTransport433(input,U) {
  const observations=[];
  const bodies=Object.fromEntries(input.direct_bodies.map(x=>[x.role,x]));
  const get=role=>{need(bodies[role],"missing direct role "+role);return bodies[role].body;};
  const source=get("selected_source"),audit=get("selected_audit");
  const observe=(name,fn)=>{try{fn();observations.push({name,status:"PASS"});}catch(e){observations.push({name,status:"FAIL",error:String(e)});}};
  observe("Immutable whole source data and selected imports",()=>{
    need(input.direct_body_count===input.direct_bodies.length,"direct body count");
    need(new Set(input.direct_bodies.map(x=>x.role)).size===input.direct_bodies.length,"unique role names");
    for(const row of input.direct_bodies)sameIdentity(U,row.body,row.identity,row.role);
    need(bodies.selected_source.identity.computed_git_blob===input.selected.source.computed_git_blob,"source selection");
    need(bodies.selected_audit.identity.computed_git_blob===input.selected.audit.computed_git_blob,"audit selection");
    need(source.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Foundations.LychrelDigitSums","exact one Foundation import");
    need(audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import P196.Direct196Nongrowth.EvenMiddleNongrowingTransport","exact imported audit");
    balanced(source);balanced(audit);
    need(!/\b(sorry|admit|axiom|native_decide)\b/.test(uncomment(source)),"no proof hole or new axiom");
  });
  observe("Complete full9 interface and direct imported audit",()=>{
    const decl=parseDH16Declaration(source,"same_even_middle_nongrowing_transfer");
    const audits=parseZeroSixteenAudits437(audit);
    need(decl.args.join(" ")==="q r R j hq hj hWidth hZero hMap","ordered nine public arguments");
    need(audits.length===1,"one complete example");
    need(norm(audits[0].header)===norm(decl.header),"full audit header");
    need(norm(audits[0].result)===norm(decl.result),"full audit result");
    need(audits[0].args.join(" ")===decl.args.join(" "),"full audit arguments");
    need(norm(audits[0].proof)==="same_even_middle_nongrowing_transfer q r R j hq hj hWidth hZero hMap","complete direct application");
    allContains(decl.result,["carry q j=carry q (j-1)","r (j-2)+19*carry q (j-1)=2*q (j-2)+carry q (j-2)"],"both selected consequences");
    need(!/\bomega\b/.test(decl.proof),"public proof has no solver");
    need(audit.includes("#print axioms P196.Direct196Nongrowth.EvenMiddleNongrowingTransport.same_even_middle_nongrowing_transfer"),"fully qualified axioms query");
  });
  observe("Exact bounded helper inlets and Foundation emission joins",()=>{
    const indices=parseDH16Declaration(source,"middle_indices");
    const carry=parseDH16Declaration(source,"repeated_middle_carry");
    const affine=parseDH16Declaration(source,"middle_affine");
    need(indices.args.slice(0,2).join(" ")==="R j","two index values");
    allContains(indices.type,["2 ≤ j","R = 2*j-2","j-2 < R","j ≤ R","R-1-(j-2)=j-1","R-(j-2)=j"],"index domains");
    allContains(carry.type,["(x a b c : Nat)","x ≤ 18","a ≤ 1","b ≤ 1","b = (x+a)/10","c = (x+b)/10","c=b"],"all carry inlets");
    allContains(affine.type,["(v x a c : Nat)","v+10*(c+c)=2*x+a+c","v+19*c=2*x+a"],"exact affine cancellation");
    const decl=parseDH16Declaration(source,"same_even_middle_nongrowing_transfer");
    allContains(decl.proof,[
      "(folded_carry_transition q R (j-2) hi hq.2.2.2.1).1",
      "carry_bounded q R hq.2.2.1 (j-2) (Nat.le_of_lt hi)",
      "carry_bounded q R hq.2.2.1 (j-1) (Nat.le_trans (Nat.sub_le j 1) hjR)",
      "next_column_no_overflow q R (j-2) hi hq.2.2.2.1 hZero",
      "rw [hNext,hReflect,hMirror,hSame,hMap (j-2) hi] at hEmission"
    ],"literal API operand joins");
    const map=JSON.parse(get("operand_map"));
    for(const api of map.foundation_apis)need(norm(parseDH16Declaration(get("foundation"),api.name).type)===norm(api.full_type),"Foundation type "+api.name);
  });
  observe("Actual SAME width/map applicability and qualified original domain",()=>{
    const map=JSON.parse(get("operand_map"));
    const original=parseDH16Declaration(get("original_wrapper_source"),"global_not_nine_three_nongrowing_zero_ten_sixteenth_seventeenth_ancestors");
    need(original.args.length===8,"unchanged original8");
    need(norm(original.header)===norm(map.original_domain.literal_header),"literal original domain");
    allContains(original.result,[
      "Admissible R17 (columnSum seventeenthDigit R17)",
      "carry (columnSum seventeenthDigit R17) R17 = 0",
      "R17 = R16",
      "(∀ a, a < R16 → nextColumns (columnSum seventeenthDigit R17) R17 a = columnSum sixteenthDigit R16 a)",
      "15≤j","R17=2*j-2",
      "columnSum p L j=7 → L=2*j+3 → columnSum twelfthDigit Z 1=16 →"
    ],"actual K premise exports");
    const kl=parseDH16Declaration(get("k_to_l_source"),"k_six_prefixes_nine_l_parents");
    need(kl.args.length===15,"exact K-to-L full15");
    allContains(kl.result,[
      "carry (columnSum l Q) Q = 0","Q = K",
      "(∀ a, a < K → nextColumns (columnSum l Q) Q a = columnSum k K a)"
    ],"actual L premise exports");
    need(map.same_map_bindings.length===2,"two SAME applications");
    need(map.same_map_bindings[0].source_width_equality==="R17=R16","K source/target width join");
    need(map.same_map_bindings[1].source_width_equality==="Q=R17","L source/target width join");
    need(map.original_domain.commonframe_definition==="UNHELD"&&map.open_custody.no_absence_claim===true,"exact original-domain qualification");
    need(map.limits.includes("No fixed central value or bit is proved."),"fixed-value limitation");
  });
  observe("Complete creation/reversal and actual-work history",()=>{
    const inv=JSON.parse(get("creation_inverse"));
    need(inv.counts.pairs===2&&inv.counts.stages===2&&inv.counts.positions===2&&inv.counts.whole_bodies===3,"creation counts");
    need(inv.pairs.length===2&&inv.bodies.length===3,"complete creation shape");
    const byId=Object.fromEntries(inv.bodies.map(x=>[x.identity.computed_git_blob,x]));
    for(const row of inv.bodies)sameIdentity(U,row.body,row.identity,"inverse whole body");
    for(const pair of inv.pairs){
      const before=byId[pair.before.computed_git_blob].body,after=byId[pair.after.computed_git_blob].body;
      let current=before;
      for(const s of pair.stages){
        need(current.slice(s.offset,s.offset+s.deleted.length)===s.deleted,"forward removed span");
        current=current.slice(0,s.offset)+s.inserted+current.slice(s.offset+s.deleted.length);
      }
      need(current===after,"forward exact body");
      for(const s of [...pair.stages].reverse()){
        need(current.slice(s.offset,s.offset+s.inserted.length)===s.inserted,"reverse removed span");
        current=current.slice(0,s.offset)+s.deleted+current.slice(s.offset+s.inserted.length);
      }
      need(current===before,"reverse exact body");
    }
    const manual=JSON.parse(get("manual"));
    need(manual.helpers.length===3&&manual.helpers.every(x=>x.nat_arguments<=4),"bounded complete helper assessments");
    need(manual.topics.every(x=>typeof x.assessment==="string"&&x.assessment.length>0),"nonempty substantive manual topics");
    need(input.history.source_comparison_invocations_before_freeze===0,"first comparison history");
    need(input.history.selected_source_changes===0&&input.history.native_invocations===0,"unchanged uncompiled source");
    need(input.history.preparation.every(x=>x.comparison_invocations===0),"preparation outcomes preserved");
  });
  const failed=observations.filter(x=>x.status!=="PASS");
  return {schema:"p196-even-middle-transport-source-observations-v1",status:failed.length?"FAIL_SOURCE_OBSERVATIONS":"PASS_SOURCE_ONLY",comparison_invocations:1,observations,passed:observations.length-failed.length,failed,manual_topics:JSON.parse(get("manual")).topics.length,native:0,scalar_enumeration:0,ancestor_replay:0};
}
