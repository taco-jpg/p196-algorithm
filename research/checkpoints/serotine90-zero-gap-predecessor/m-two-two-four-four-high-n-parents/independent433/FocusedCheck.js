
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


function focusM2244Custody433(input){
  const author=JSON.parse(input.author_input.body);
  const pool={...author.pool,...input.additional_pool};
  const B=role=>{const x=pool[input.roles[role]];need(x&&typeof x.body==="string","missing whole role "+role);return x.body;};
  const observations=[];
  try{
    need(Object.keys(pool).length+1===input.whole_direct_body_count,
      "22 direct bodies plus complete author-input container");
    for(const role of Object.keys(input.roles))need(pool[input.roles[role]],"role binding "+role);
    const first=JSON.parse(B("first")),idx=JSON.parse(B("author_index"));
    need(first.source.body===B("source")&&first.audit.body===B("audit"),"first selected bodies");
    need(idx.selected.source.computed_git_blob===input.roles.source&&idx.selected.audit.computed_git_blob===input.roles.audit,"author selected pair");
    need(input.selected.source.computed_git_blob===input.roles.source&&input.selected.audit.computed_git_blob===input.roles.audit,"peer selected pair");
    observations.push({name:"custody-count correction and originally unexecuted group1 tail",pass:true,
      detail:{direct_bodies:Object.keys(pool).length,author_input_containers:1,
      whole_bodies:Object.keys(pool).length+1,first_unchanged:true,selected_pair_unchanged:true}});
  }catch(e){observations.push({name:"custody-count correction and originally unexecuted group1 tail",pass:false,error:String(e.message||e)});}
  const failed=observations.filter(x=>!x.pass).length;
  return {schema:"p196-M2244-high-independent433-focused-checks-v1",status:failed?"FAIL":"PASS",
   total:1,passed:1-failed,failed,observations,focused_invocations:1,
   prior_passed_groups_replayed:0,prior_identity_loop_replayed:0,author_replay:0,
   scalar_assignments_executed:0,native:0,inverse_enumeration:0,rank_propagation:0};
}
